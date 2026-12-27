import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1fa3746d89d)) (.fork (leaf 0xe61ac31843) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xc7d8830e)) (leaf 0x1822844f89d))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xbe13c0f80f)) (.fork (leaf 0x14622c41803) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x12f82e)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1e61ec3b873) (leaf 0x14968b514))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xe2dbe24e)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1da394568a5)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1358ba)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1d239454869)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x2782f03e04007a0e81a02c) (leaf 0x124818)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0xda1ac2684b)) (.fork (leaf 0x11318f) (leaf 0x1548f8))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x108e0a264)) (leaf 0x10e1c5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x4e01c)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xee5d53a8)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xb7d68236)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x139842)) (leaf 0x1ae34c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 6 6 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 14 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 22, 62, 94] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 25 3 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(prev h 17 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 2 2 (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x122814)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x15a29416825)) (.fork (leaf 0x15623c45883) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x102dfe3fa)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x2e83d03e0780ea1c832034) (leaf 0x15069928c))) (.fork (.fork (leaf 0xa212422809) (leaf 0xe75c738c)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f63cc6d8d3)) (leaf 0x1b627c4e89b)) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x11862926c)) (leaf 0x1e636c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e638c69873)) (.fork (leaf 0xde1ac3382f) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x10ca17) (leaf 0xdd5b324a)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x2023fc4087f)) (.fork (leaf 0x1aa2744a893) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x10de14266)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x640a813024043084)) (.fork (leaf 0xf61cc3583b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x12d82a)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xc0d7a2f2)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x13b8c6)) (leaf 0x1b634c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 23 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 26, 122] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 15 6 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 29 6 (by decide))⟩,(up h 105 [109, 121, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 12 7 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 26 6 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(prev h 4 6 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1be36c6789f)) (.fork (leaf 0xee19c31847) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0xcbd9031e)) (leaf 0x14227c48821))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x15226444809) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xffdf83ee)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x128820)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1f63cc5d8b3)) (leaf 0x1722644a889)) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x11562326a)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x2023c4778d1)) (.fork (leaf 0xfa1b43584d) (leaf 0x13f677282))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x12589a)) (leaf 0x1da2f4568ab))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0xee1cc2b853)) (.fork (leaf 0x1a224446889) (leaf 0x15687c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x10ae0e41a)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x6a054)) (.fork (leaf 0xfa1ec3585b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xa213425845) (leaf 0xf25dd256)) (leaf 0x1111b9))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xbcd722e2)) (leaf 0x1ba2844e81d)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x13a8c4)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(prev h 7 7 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 22 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 76 [74, 68, 92] (by decide))⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 28 7 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 86 [85, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 25 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(inc h 18 7 (by decide))⟩,(bitC h 27 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(prev h 3 5 (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1d21a433849) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x123816)) (leaf 0x1ca2d452825))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x10e18d) (leaf 0x1528f4))) (.fork (.fork (leaf 0xe615429813) (leaf 0x105e04262)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x110a1f)) (.fork (leaf 0xee1cc33857) (leaf 0x148860))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xeadce252)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x11a804)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x11c63126e)) (leaf 0x1aa3144a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1021c436869) (leaf 0x146685286))) (.fork (.fork (leaf 0x9611421803) (leaf 0xdfdb836e)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1aa2d44a815) (leaf 0x63e))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x110619430)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1322240c809)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xfadee25c)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xee0e41b833) (leaf 0xc4581300)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0x1021842c851) (leaf 0x12be50278)) (leaf 0x3786e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 24 4 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 16 6 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 30 7 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(prev h 13 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(finish h)⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 27 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 21 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 59] (by decide)),(prev h 5 6 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 35 3 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xd219c31827) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xc9d8c240)) (leaf 0x1c22844f899))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xbe15c0f817)) (.fork (leaf 0x18628c41803) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xfedf63ea)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1e61ec39853) (leaf 0x1458da))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xe3dc024e)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x17a2ec5a8b3)) (leaf 0x13225c4a889)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x11462126a)) (leaf 0x1e636c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3dc3f8780ef1d43985706e)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x1418d2))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xd8daa248)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0xb215c2a853)) (.fork (leaf 0x16224447889) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x109e0c416)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x5a034)) (.fork (leaf 0x1021e434839) (leaf 0x14a864))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xf05d9256)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xb9d6c236)) (leaf 0x1ba2744d895)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x12263d272)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(inc h 7 3 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 22 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 14 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 76 [75, 74, 68] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 28 5 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 119 [120, 117, 115, 127, 87, 55] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 11 5 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 25 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 18 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(inc h 2 6 (by decide))⟩,(up h 78 [77, 74, 110] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 32 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1d2394628a5)) (.fork (leaf 0x1d21c434867) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xd1d9c244)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1622b41882d)) (.fork (leaf 0x15a2744688b) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x103e003fe)) (leaf 0x1121bf)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f63cc6d87b)) (.fork (leaf 0xf21dc33857) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1298a2)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0xb1d5c2b6)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x11a62d26e)) (leaf 0x1ba35462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xfe1bc3382f) (leaf 0x145683286))) (.fork (.fork (leaf 0x1021041e831) (leaf 0xdedb624c)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1ba3544e895)) (.fork (leaf 0x1aa2744c895) (leaf 0x2b9))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x134838)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x12620c09803)) (.fork (leaf 0xf61ac2d83b) (leaf 0x14c868))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xf8dea25a)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0xc2d7e23c)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x129e4c276)) (leaf 0x3e86f0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 9 5 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 23 7 (by decide))⟩,(bitC h 30 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(prev h 0 4 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 30 3 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(inc h 13 3 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 20 6 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(inc h 5 3 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 34 6 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x116a2b)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xcdd94242)) (leaf 0x10e1a1))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x13e26c0f81b)) (.fork (leaf 0x13623445883) (leaf 0x150870))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x101dfc260)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x14685c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xe65c5388)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ba36c6a8d3)) (leaf 0x3605c0a01322584a018)) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x116e2626c)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1da1b42682d) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xdc5b124a)) (leaf 0x1da2b45582d))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0xf61cc35863)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x15787e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x10ce12266)) (leaf 0x1b633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x79072)) (.fork (leaf 0xfe1ec3585b) (leaf 0x14b866))) (.fork (.fork (leaf 0xba13425845) (leaf 0xf45e1258)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x11d88a)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x125e44274)) (leaf 0x1ba36c698cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 8 4 (by decide))⟩,(bitC h 15 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 23 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 15 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(inc h 29 3 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 12 5 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 26 4 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(inc h 19 4 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 33 5 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e23a472869)) (.fork (leaf 0xf61b43584b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xd55a3246)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xde19c27847)) (.fork (leaf 0x19e27c4780f) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x107607262)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x5)) (.fork (leaf 0xfe1dc33837) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xecdd2254)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xb5d64234)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x11e635270)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ea3cc728b5)) (.fork (leaf 0xf61d439833) (leaf 0x148689288))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xe0dba372)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x17e2ec4f89b)) (leaf 0x1ae27c4c897)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x11161b434)) (leaf 0x1c234467851)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0xba1340e80d)) (.fork (leaf 0x1021f43a83d) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xfbdf03de)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xc658523e)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x12de54278)) (leaf 0x1c23746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(inc h 10 5 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 24 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 17 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 1 5 (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 31 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 13 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 75 [76, 79, 107] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 27 6 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(prev h 21 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 6 3 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 35 7 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xee1a433863) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x120810)) (leaf 0x14227c4e821))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xba1540e815)) (.fork (leaf 0x14624c41803) (leaf 0x14e86c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xfe5f525e)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ea3545a875)) (.fork (leaf 0x1e61ec39863) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xe35bf24e)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x17a2ec568ab)) (leaf 0x32c3585b09e13025c43016)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x113e2026a)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x13be704de))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xd7da8248)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0xf61ac2d84b)) (.fork (leaf 0x12223c46889) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x10960b414)) (leaf 0x1151c5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x5602c)) (.fork (leaf 0x1021e43a839) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x12b826)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xb8d6a236)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x12163b272)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 22 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(inc h 14 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(low h 75 [76, 79, 67, 91, 107, 11] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 28 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 11 3 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(prev h 25 4 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(inc h 2 4 (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 32 3 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1e6394718a3)) (.fork (leaf 0xe21a433849) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xd0d9a244)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0xde19c17827)) (.fork (leaf 0x1962ac45883) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1035ff3fc)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1fe3ec798bb)) (.fork (leaf 0xf21dc39867) (leaf 0x14785e))) (.fork (.fork (leaf 0xd212422809) (leaf 0xe7dc838e)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xb0d5a2b2)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x13783e)) (leaf 0x1aa34c4a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1e634c59873)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x12681c)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1aa25449815) (leaf 0x2b5))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x10e615266)) (leaf 0x19e32c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1f61ec3985b) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xda17426845) (leaf 0xf7de825a)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x11e80c)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x128e4a276)) (leaf 0x1f636c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 9 3 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 23 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 15 7 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(prev h 0 2 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 26 7 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(inc h 20 4 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 34 4 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1be33c4f85f)) (.fork (leaf 0xce18c23827) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x121892)) (leaf 0x14227448821))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1922a444809) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x130830)) (leaf 0x17a2d45683d)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x112a23)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xe5dc4250)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1be35c678c7)) (leaf 0x1722844c889)) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x13683c)) (leaf 0x1e636c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1ea3cc69873)) (.fork (leaf 0xda1ac2682d) (leaf 0x1428d4))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xdbdb024a)) (leaf 0x1da2b45588d))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x20238440861)) (.fork (leaf 0x1a22c448889) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1338b6)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x72064)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x12c8a8)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xbdd742e6)) (leaf 0x1ba2f44e81d)) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x125643274)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 15 3 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 12 4 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(prev h 3 7 (by decide))⟩,(up h 78 [94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 33 4 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xf61bc3686b) (leaf 0x1408d0))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xd45a1246)) (leaf 0x1161a7))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xba15426845)) (.fork (leaf 0x19e27c4888f) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x106605262)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x2023fc7b8bf)) (.fork (leaf 0xee1cc2b837) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x12a824)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xb4d62234)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1388c0)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1f23d4798b5)) (.fork (leaf 0xf61dc3a873) (leaf 0x144858))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xe05b9370)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x17a2ec4e89b)) (leaf 0x16e2644b893)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x110e1a432)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x19222424809)) (.fork (leaf 0x10c17b) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xfb5ef3dc)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x11f80e)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x12ce52278)) (leaf 0x3e86f0dc1b63486509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 10 3 (by decide))⟩,(bitC h 18 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 24 5 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 1 3 (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 31 1 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(prev h 13 6 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 75 [76, 73, 91] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 27 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 21 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 35 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1be36c6b89f)) (.fork (leaf 0xd219c23827) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xcad8e240)) (leaf 0x1822844f891))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0xee15c1b817)) (.fork (leaf 0x15224444809) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xff5f73ec)) (leaf 0x17a2ec4e83d)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1e61cc31833) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xe45c124e)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x17e2ec5b8b3)) (leaf 0x1722644b889)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x114e2226a)) (leaf 0x1b635469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x114a27)) (.fork (leaf 0xe21b43584d) (leaf 0x13e675282))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xd9dac248)) (leaf 0x1da2c4568ab))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xea1cc2a853)) (.fork (leaf 0x14224446889) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x10a60d418)) (leaf 0x1ae31c61847)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x5d03a)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xf15db256)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xbbd702de)) (leaf 0x1422744a81d)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x12363f272)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(inc h 7 5 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 22 5 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 14 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 76 [75, 68, 92] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 28 6 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 11 7 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 25 6 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 18 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(prev h 3 3 (by decide))⟩,(up h 78 [80, 74, 14] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 32 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xf21a433829) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xd259d338)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xf61cc1d833)) (.fork (leaf 0x15a2744680d) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1318b2)) (leaf 0x2023045f8b9)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1f636c5d87b)) (.fork (leaf 0xfe1dc39867) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xe9dcc252)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xb2d5e2ba)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x11b62f26e)) (leaf 0x1ea3746a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xfe1bc2782f) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xdf5b736c)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1aa2d44e895) (leaf 0x2bd))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x10fe18268)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x18620c21803)) (.fork (leaf 0x1f61ec3583b) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x12e82c)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0xc357f2fc)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0x1021842e859) (leaf 0x13c848)) (leaf 0x3e86f0dc1b63284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 9 6 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 16 4 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(prev h 0 6 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 30 5 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 13 4 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 27 3 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(prev h 5 4 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 35 0 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2023846f8d1)) (.fork (leaf 0x398370680ce18823026) (leaf 0x13f84e))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xced96242)) (leaf 0x1141a1))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1422741081d)) (.fork (leaf 0x19623445883) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1025fd3f8)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0xfa1d439855) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xb212423809) (leaf 0xe6dc638a)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1be36c6b8d3)) (leaf 0x13e2744d88b)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x11762744c)) (leaf 0x1e636c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1f63cc718b3)) (.fork (leaf 0xfe1bc35867) (leaf 0x14267d284))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xdcdb224a)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x2023e440879)) (.fork (leaf 0x16a2644a893) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x10d613266)) (leaf 0x1121cb)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x610a212422843084)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x160eba296))) (.fork (.fork (leaf 0xba1342580d) (leaf 0xf55e3258)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xbfd782ee)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x126e46274)) (leaf 0x1f63746d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(inc h 8 6 (by decide))⟩,(bitC h 15 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 23 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 15 5 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 77 [78, 79, 69] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(prev h 29 4 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 12 6 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 26 5 (by decide))⟩,(bitC h 36 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(inc h 19 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(prev h 4 4 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 33 7 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1f23a472869)) (.fork (leaf 0xf61ac3184b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xd5da4346)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0xa213c2684b)) (.fork (leaf 0x10d18f) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x132834)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x7)) (.fork (leaf 0x1ee1dc33857) (leaf 0x149862))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xeddd4254)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xb6d66234)) (leaf 0x17627c4d81b)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x11f637270)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1f23d4728b5)) (.fork (leaf 0xf61dc39853) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x12789e)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1f636c5d89b)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x111e1c436)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xda1341680d)) (.fork (leaf 0x20220438841) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xfcdf225c)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xc758723e)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x13d8ca)) (leaf 0x1ba36c6a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 10 6 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 17 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 1 7 (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 31 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 27 7 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 21 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 6 5 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ba3544e85d)) (.fork (leaf 0xe61ac31823) (leaf 0x13065927a))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xc8589310)) (leaf 0x1c22844f89d))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xde13c1780f)) (.fork (leaf 0x18622c41803) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x12f8ae)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ea3945a875)) (.fork (leaf 0x1e61dc39853) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xe2dbe37a)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ea3945a8a5)) (leaf 0x16e27c4b817)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x11361f26a)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1e23b4728ad)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x13be70280))) (.fork (.fork (leaf 0x10a13d) (leaf 0x124898)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0xbe16c2784b)) (.fork (leaf 0x11718f) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x10960b264)) (leaf 0x1111c5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x4f01e)) (.fork (leaf 0x1021e43a869) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xeedd63aa)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xb8569236)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x1398c2)) (leaf 0x1ee35c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 6 7 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 14 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 75 [79, 91, 11] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 28 3 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(bitC h 29 0 4 (by decide)),(pinD h 11 1 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 25 4 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 17 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 2 3 (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 107 [99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e6394718c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x122894)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x7e0dc17827)) (.fork (leaf 0x19623c45883) (leaf 0x151872))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1035ff260)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1fe3ec798db)) (.fork (leaf 0x102175) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xb212422809) (leaf 0xe7dc8250)) (leaf 0x17e2e45b837))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ea3cc728e3)) (leaf 0x13e2744d81b)) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x118e2a26c)) (leaf 0x1aa34c62895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1e638c59873)) (.fork (leaf 0x1de1bc35867) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xdd5b3364)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x2b3))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x10de14426)) (leaf 0x1be33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0xf61cc2d83b) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xf75e725a)) (leaf 0x1f62ec598ab))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xc157b2f4)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x128649276)) (leaf 0x1b634c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 23 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 15 7 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 77 [78, 79, 13] (by decide))⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 29 7 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(prev h 12 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 26 6 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 20 3 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(prev h 4 7 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 34 3 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1be35c6789f)) (.fork (leaf 0xee19c31827) (leaf 0x133e604be))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x121812)) (leaf 0x1422744c821))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0xba16c0e81b)) (.fork (leaf 0x19226444809) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1005f93f0)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1288a0)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ea3946a8c5)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x115623444)) (leaf 0x1b635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ee3d479873)) (.fork (leaf 0xfa1b43582d) (leaf 0x142854))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xdb5af24a)) (leaf 0x17a2b45582d))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0xf61cc2d853)) (.fork (leaf 0x16228448889) (leaf 0x1568fc))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x133836)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x6d05a)) (.fork (leaf 0xfa1ec3583b) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xba1442684b) (leaf 0x12c828)) (leaf 0x17a2ec5589b))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xbd5732e4)) (leaf 0x1ba2744a81d)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x124e42274)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 22 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(prev h 28 7 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 12 3 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(prev h 3 6 (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 33 3 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1d21a433829) (leaf 0x140850))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x123896)) (leaf 0x34c3985b0ae15029c43026))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x20230440841)) (.fork (leaf 0x10f18d) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x105e04406)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x2023fc7b8ef)) (.fork (leaf 0xee1cc33837) (leaf 0x1488e0))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xeb5cf252)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xb4561234)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x138840)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1021c434831) (leaf 0x146685508))) (.fork (.fork (leaf 0xa611421803) (leaf 0xe05b924c)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x14227c4e89b)) (leaf 0x13e2644b893)) (.fork (.fork (leaf 0xf21642b855) (leaf 0x110e1a268)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x15222414809)) (.fork (leaf 0x102a03) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xfb5ef25c)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xc4d82302)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x12c651278)) (leaf 0x3e86f0dc1b63486505a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 83 [84, 87, 91, 67, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 24 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 16 7 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 1 2 (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 31 0 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 13 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 75 [76, 73, 79] (by decide))⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 27 5 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 21 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(prev h 5 7 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 35 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xee1a433827) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xca58d240)) (leaf 0x14227c4c821))) (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x13e25c0f817)) (.fork (leaf 0x13224444809) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xff5f725e)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1e61ec39833) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xe3dc037e)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ea3cc5a8b3)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x114621440)) (leaf 0x1b635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x10d1ef)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13de74282))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xd95ab248)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xba16c2a853)) (.fork (leaf 0x1a224447889) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xea15422815) (leaf 0x10a60d264)) (leaf 0x19e31c61847)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x5b036)) (.fork (leaf 0x1021e42c839) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xf0dda256)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xba56d236)) (leaf 0x1ba2844e895)) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x122e3e272)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 7 4 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 22 5 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 14 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 28 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 11 6 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 25 6 (by decide))⟩,(up h 99 [97, 103, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 18 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(inc h 2 7 (by decide))⟩,(up h 78 [80, 74, 110] (by decide))⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 32 6 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xf21a433849) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xd1d9c336)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x7e0ec1b833)) (.fork (leaf 0x15a2744888d) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xb615429813) (leaf 0x131832)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f63cc5d87b)) (.fork (leaf 0xf21dc33837) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xd216424809) (leaf 0xe95cb252)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xb255d2b8)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x11ae2e26e)) (leaf 0x1ba35462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0xde19c2782f) (leaf 0x145683504))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xdf5b724c)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ea3545a895)) (.fork (leaf 0x1aa2d44c895) (leaf 0x2bb))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1348b8)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x14620c11803)) (.fork (leaf 0x1f61ec3585b) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xf95eb25a)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0xc357f23c)) (leaf 0x17e27c4b81f)) (.fork (.fork (leaf 0x1021842f859) (leaf 0x12a64d276)) (leaf 0x3e86e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 9 5 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 24 0 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 16 3 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(prev h 0 5 (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 30 4 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(inc h 13 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 20 7 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(inc h 5 4 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 34 7 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1181df)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xce595242)) (leaf 0x1101a1))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0xf616c1d81b)) (.fork (leaf 0x15623445883) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1025fd260)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x2023e47b8b9)) (.fork (leaf 0xf21d439855) (leaf 0x1468dc))) (.fork (.fork (leaf 0xa212423809) (leaf 0xe6dc6250)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1ea3cc6a8d3)) (leaf 0x13e2744d893)) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x11762726c)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1ee3cc59873)) (.fork (leaf 0xe21bc3582f) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xdc5b1360)) (leaf 0x1da2f45682d))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x2023c440871)) (.fork (leaf 0x13a2644a893) (leaf 0x1578fe))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x10ce12422)) (leaf 0x3943a86d0cc1963084504a)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x2102202402803004)) (.fork (leaf 0xfe1ec3583b) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xf4de2258)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xbf57723a)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x126645274)) (leaf 0x1ba36c6985b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 8 5 (by decide))⟩,(bitC h 15 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 23 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 15 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 29 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(prev h 12 5 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(prev h 26 4 (by decide))⟩,(low h 101 [102, 97, 109, 117, 69, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(inc h 19 5 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 4 3 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 33 6 (by decide))⟩,(up h 109 [110, 105, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1f23a4728a9)) (.fork (leaf 0xf61bc3584b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xd5da4246)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xee19c2b847)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x10760740c)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x85)) (.fork (leaf 0xee19c2b837) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xed5d3254)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xb6565234)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x11ee36270)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1e61ec3a873) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x12781e)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1be36c4f89b)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x111e1c268)) (leaf 0x1e234467851)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x13a2340e80d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xfc5f13e0)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xc6d8623e)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x13d84a)) (leaf 0x1fa3746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 10 6 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 24 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 17 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 1 6 (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 31 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 27 7 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(prev h 21 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 6 4 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xd219c31847) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x120890)) (leaf 0x1822844f899))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x13a2540e815)) (.fork (leaf 0x18624c41803) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xfedf625e)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f23dc798d7)) (.fork (leaf 0xf61cc29833) (leaf 0x14585a))) (.fork (.fork (leaf 0x10c145) (leaf 0xe35bf37c)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1722dc5a8b3)) (leaf 0x117197)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x113e2043e)) (leaf 0x1b6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1da3945686d)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x141852))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xd85a9248)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1a233c2884f)) (.fork (leaf 0x14224447889) (leaf 0x15587a))) (.fork (.fork (leaf 0xb215422815) (leaf 0x109e0c264)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x5702e)) (.fork (leaf 0x1021e434859) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x12b8a6)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xb956b236)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x121e3c272)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 22 4 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(prev h 14 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(bitC h 10 1 5 (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 28 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 11 4 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 25 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 2 5 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 32 4 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1d2394718a5)) (.fork (leaf 0xe21a433829) (leaf 0x13766727e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xd159b244)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0xee19c1b827)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xb615429843) (leaf 0x103e00260)) (leaf 0x37c3f8600bf1742d85703e)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0xf21dc39857) (leaf 0x1478de))) (.fork (.fork (leaf 0xb214424809) (leaf 0x129822)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0xb155b2b4)) (leaf 0x1b62744d893)) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1378be)) (leaf 0x1b235462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xde1ac2782f) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x12689c)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x17a2d44e895)) (.fork (leaf 0x16a2744c895) (leaf 0x2b7))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x10e615428)) (leaf 0x1be33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x11620c05803)) (.fork (leaf 0x1f61ec3983b) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xf85e925a)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x2642c83903a0680cc11012) (leaf 0x11e88c)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0x10aa13) (leaf 0x12964b276)) (leaf 0x1f636c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 9 4 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 23 7 (by decide))⟩,(low h 95 [96, 93, 91, 87, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(prev h 0 3 (by decide))⟩,(up h 77 [78, 73, 109] (by decide))⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 26 7 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 20 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 29, 17, 9, 57, 89] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 34 5 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xcd593242)) (leaf 0x340380600a113c26048020))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0xbe16c0f81b)) (.fork (leaf 0x11e23445883) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1308b0)) (leaf 0x17a2d44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1181f7)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x14d693524))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xe65c5250)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1be36c678cb)) (leaf 0x1b22e44c889)) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x1368bc)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1f63dc798b3)) (.fork (leaf 0x1da1b43584d) (leaf 0x14167b284))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xdbdb035e)) (leaf 0x15a2ac4682d))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xde1ac33863)) (.fork (leaf 0x1a626c49883) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x10c611266)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x73066)) (.fork (leaf 0xfe1ec3986b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xa21342580d) (leaf 0xf3de0258)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x11d80a)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x125643484)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(inc h 8 3 (by decide))⟩,(low h 80 [79, 76, 72, 96, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 15 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 12 4 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 26 3 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(inc h 19 3 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 33 4 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e23a4728a9)) (.fork (leaf 0xf61b435863) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xd4da2246)) (leaf 0x1171a7))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xbe15c27847)) (.fork (leaf 0x19e27c4788b) (leaf 0x153876))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x106e06262)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x2023fc6f8bf)) (.fork (leaf 0xfe1dc33857) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xd613425843) (leaf 0x12a8a4)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xb5563234)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x11de34270)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ea3cc728d5)) (.fork (leaf 0xf61d439853) (leaf 0x1448d8))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xe0dba24c)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ba36c4e89b)) (leaf 0x16e27c4c897)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x11161b268)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1021f43d875) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xfbdf025c)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x11f88e)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x12d653278)) (leaf 0x1c23746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 10 4 (by decide))⟩,(bitC h 18 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 24 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 1 4 (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 31 3 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 13 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 75 [76, 79, 91] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 27 6 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 21 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 35 6 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xee1bc33863) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xcb58f240)) (leaf 0x1c22844f891))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x4207c0e81b)) (.fork (leaf 0x19224444809) (leaf 0x14f86e))) (.fork (.fork (leaf 0xc214426849) (leaf 0xffdf825e)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x14c691520))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xe45c1380)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ee3cc5b8b3)) (leaf 0x1422644a889)) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x114e22442)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x2023c4778e9)) (.fork (leaf 0xe21b43582d) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x12581a)) (leaf 0x15a2ac5282d))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xbe16c2b853)) (.fork (leaf 0x16224446889) (leaf 0x185703604))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x10ae0e264)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x6704e)) (.fork (leaf 0xfa1ec3986b) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xf1ddc256)) (leaf 0x3703e0600b916c2a04c038))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xbc5712e0)) (leaf 0x1422744681d)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x13a844)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 7 6 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 22 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 14 7 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 76 [74, 80, 68] (by decide))⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(prev h 28 6 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 25 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 18 6 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(prev h 3 4 (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1d21e434867) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xd2d9e33a)) (leaf 0x16a2b452825))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1722dc1c837)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x152874))) (.fork (.fork (leaf 0xe615429843) (leaf 0x105603262)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x10ea1b)) (.fork (leaf 0xfe1dc39857) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xea5cd252)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xb355f2bc)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x11be3026e)) (leaf 0x1ba3544a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x108a0f) (leaf 0x145e84506))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xdfdb824c)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1be35c4f897)) (.fork (leaf 0x16a2744a815) (leaf 0x2bf))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x110619268)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x12222408809)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x12e8ac)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0xc3d802fe)) (leaf 0x1be2fc4f81f)) (.fork (.fork (leaf 0x1021842e821) (leaf 0x13c8c8)) (leaf 0x3e86f0dc1b63484d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 9 7 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 24 3 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 16 5 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(prev h 0 7 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 30 6 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 13 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 27 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(prev h 5 5 (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(pinD h 35 1 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2023846e8d1)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xcf597242)) (leaf 0x15629451883))) (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x14227c1081f)) (.fork (leaf 0x13623c45883) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xae15429843) (leaf 0x102dfe260)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1ea1d439855) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xd212423809) (leaf 0xe75c7250)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ee3cc6b8d3)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x117e2826c)) (leaf 0x1e636c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1f63cc69873)) (.fork (leaf 0xde1ac3384f) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xdcdb2362)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x2023f44087d)) (.fork (leaf 0x16a2744a893) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x10d613424)) (leaf 0x1a233c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x2402803004003004)) (.fork (leaf 0xf61cc3585b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xda14426845) (leaf 0xf5de4258)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xc05792f0)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x13b846)) (leaf 0x1f637c6d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 8 7 (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 23 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 15 6 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 29 5 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(prev h 12 6 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(prev h 26 5 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 19 7 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(prev h 4 5 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1d239464869)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xd65a5348)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0xba16c2684b)) (.fork (leaf 0x11018f) (leaf 0x154878))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1328b4)) (leaf 0x388350660c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x87)) (.fork (leaf 0x1ee1dc33837) (leaf 0x1498e2))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xee5d5254)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x11b806)) (leaf 0x1b627c4d81b)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x11fe38270)) (leaf 0x1ee35c69857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1fa3d4728b5)) (.fork (leaf 0xf61dc39833) (leaf 0x14968b288))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xe25bd24e)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x17a2d4568a5)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x13583a)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x12622c41803) (leaf 0x168eca592))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xfcdf23e2)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xc758730c)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x12f65727a)) (leaf 0x1ba36c6a85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(prev h 10 7 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 17 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 31 7 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 14 3 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 21 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 6 5 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 36 3 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3b745224f319dd228a2771cee314313cbe7718a169dcb3b945054ed99dca2822777c9fb1dde3b644f64f2d9dde27a2795c8bf0a753ca645d852e9e4f22e41424f2591720592791c8b9011d3c8645e80569e3f0eec3ff88d29e3b1cf446a4f1b91a61fac4cb87ee9e3321ec2b6869a9e2f230c0518f1587be0492789c3b5074d3c46469879510121fa2787c5bb114e1bea786c3371d553c2e467845f052a0bf2784c60d0c1e2392783ceb50ac61e2c2ac4f058252230a781cbc11d722f0a780c1ad118d3bfe46181251b2e04aa77eceb50f121e844688efb810e020277cc2eb1b3e0bca77bca2114463b562b788c89d9f160c05388ca9da32a9c75b8aa89dbf2b145638edb918e05f446b4ed7956a248455b4ed395a63afc56a4ee18b5e037c4664ef395262a44532891d14cd3bb653d810d14f93bd677a8a8d14f629f47738ef51dd63b745468eed1476292c52e8ef51dba3ba45468eed151e29cc53a8a6514ce29645248ef314713b9e527891914a13bb653e8a7b1462242c5194ef59dea3bb476e8a4d1dd628fc7738a2f1dc6287c7708ed31dae3b6c76f8ed11d9e35bc6b689ae9d9f3b3c4de4ed19da2272a76fcedf13a93b6e76d89e29daf3b5c4f94ed39da6280a770cee114213bb676e8eeb1dd23b8c7728a6114c6293c5288a4b147628f45188a33145628645058eed1db23b544f589ed13ce276c72389d89ddb27ec4fa89f702323bb277acedd1dd63ba453b8a7914ca299c7788a5d149628f4779ca291442241c5114ef194ce2994527891514a13bbe77789d71d662762777ced513b53bb62f488c29dbb290475e8a429dd73ba47738a2c9dd33ba47758edd1db23b544fe89ff13ee27ac4f689e713b639144ec4eeb9dca2832774cee314353b9e7738ee51dc2283a773cee314393b965028ebb140d3b8e5098eb514293b867698edd14013b4e76b8ed313e13b5e76d8ed713c13b6e76f8edb13a53b7e76f8ee11ada35ac4d64ee19d9e26ea76fced113913b767698ed913dd3b4e76b8ed313bd3b5e76d8ed713a13b6e76d8edd1ad635a44d54edd9d9e26e276dced1138d3b667698ed513b93b4e76b8ed3139d3b5e76b8ed91ad2359c4d44ed99d9e26da76bced113893b5676989cd1daa3b5c6b28d6313493b5e76789b29dab3b444e04ed39da63b546b38d65134d3b5676789b49da7270c768c8bd137d3b3e45c89b09d9b00244b0800a9d9700244af800a9d9300244ae800a9d8f00244ad800a9d8b00244aa800a9d870024499800a9d83001447a80069d7f001447980069d7b001447880069d77001447780069d73000447680029d6f000447580029d6b000447480029d67000447380029d6322fc45d88e09d5f22f445c88de9d5b22ec45f88dc9d5722e445e88da9d5322dc0054ea7916a002a752c8b300153a8e44d800a9d4322640054e9f90a2002a74ec84f00153a6e40f800a9d3320740054e978ea6001a74ac751000d3a4e3a780069d231cd40014e8f8e66000a746c73100053a2e39780029d131cb40054e878c8a001a742c643000d3a0e32080069d0318fc0034e7f8c7a001a73ec63b000d39ee31c80069cf3187c0014e778b2e001a73ac595000d39ce2c980069ce316440034e6f8b1e001a736c58d000d39ae2c580069cd316240034e678aae000a732c555000d398e2a980069cc315440034e5f8a9e001a72ec54d000d396e2a580069cb315240034e578a8e001a72ac545000d394e29280029ca3148c0014e4f8a42000a726c51f0005392e28e80029c93146c0014e478a32000a722c5170005390e0038515000939060038513000938fe0038511000938f6003850f000938ee003850d000938e6003850b000938de0018509000138d60018507000138ce0018505000138c60018503000138be0018501000138b600184ff000138ae00484fd001538a627c80089c4f13dc0044e2589960022711c4c90011388626380089c3f13140044e1d8986002270dc4730011386623880089c2f0fc40044e1587de0022709c3ed001138461f580089c1f0fa40044e0d85560012705c2a90009382615380049c0f0a940024e0585460012701c2a10009380614f80049bff0a740024dfd853600126fdc299000937e613d80009bef09e40004df584ee00026f9c275000137c613980009bdf09c40004ded84de00026f5c26b001137a613480089bcf099c0044de584ca00226f1c263001137860c780049bbf06340024ddd831600126edc189000937660c380049baf06140024dd5830600126e9c181000937460bf80049b9f05740004dcd82b600026e5c1590001372605d80049b8f02e40024dc5816e00126e1c0b50009370605980049b7f02c40024dbd815e00126ddc0ad000936e605580049b6f02a40024db580fe00026d9c07d000136c603d80009b5f01e40004dad80ee00026d5c075000136a603980009b4f01c40004da580da00126d1c06b0009368603480049b3f019c0024d9d80ca00126cdc0630009366603080049b2f017c0024d9580ba00126c9c02d0001364601580009b1f00a40004d8d804e00026c5c025000136260028023000d361e0028021000d3616002801f000d360e002801d000d3606002801b000d35fe0028019000d35f60008017000535ee0008015000535e60008013000535de0008011000535d6000800f000535ce000800d0005) (ReplayFast.packedGroup 6 0x2a2c77a8aa49daf2b8457550e195fe2bf48708aed1dae2bba870cf43157e3d2c7a98ee595c22ba27a1cf431dca3b8c54590e11e7229d2772caa11dc62a1453d8a7d153e2a4c48f8a909dc743845388a6f1de2439679a8a54a1c33cd479b8a5a9e6b3cd487090e51dc63b948718eeea1cb3bdc51350e1a18228da871d0e321c2230c4fa853913ed438e46788c713ee01544fa50e193ea41d44fb50df97663b0c5da50dd97da3b045f750db97f62ff486d82bd11a5436e5fd906917f9436686c88c3194e0f9465250d9994a3fcc65350d7a1ae235468288471a0d435e4628d0508b2341a798c8d51a62421c6974ecb9aa23b2c6a950d59ab23b346ad4f399e6e297c79c90c11dd628ea79bcf3721aa3bdc79850d5a18228e277bca211192288c77b8faf1181434e5f088d7052e2f7a868c1f91195433e4698fbb1d5a1d543f450cd919221e4865c62d0d2143264638461218a3e84863c171037206ca862c8c7037a430e0238f9ea18328c47678a32a17f2a4454986150c263ac285ecc2d187e31046198c35184e251c60e50bb918e06b46e981aea1733ac475e8eaea16f236443c867310dd42d614782c304f942ce46987571fa53a4e46787710ed63a4c29a8eb0a1531dcc85450b1919218b446488790e2a1a5a857c5670d3542b634b88c8a15718b434b503591820eec1da90351f3142a63bb8eb0a14f16742948526a14b1e442b08558a14733a42148ceaa143235441889931065427e3d988d0a13b1a3c464509b86360c44757509981363aba84bc8d910ce266c4374f0d86663c3284ac2031195424e24988d8a1230d8c6ff8368a11f0a5420b508d918a11540d0508b8cc22312844c78d0686234a843c883119139ae46185f51cd642162ff8eb0a107234c06e84e907514206226845111c541fe38187010e0e2304462803f01fd41f62ef88c0a0f700fc46250799f023abc01d8106a0ef05e40fc507580a6231a839c0c9019a3aaa838c40308023aaa837c44f08a6238a836c8cf06060c144808ff3118541ae43b9060a0d31d6416588cea0cf3b047128e23055939ae46185f51cd617c2832cf5f05d9418e113822f12621bea830c7b511a1417e41688d4a0bb1fbc469505b8faa1f5c758505991a61fc44be87f2a0af23341288fa2a0ab1084492841aa0a7232c0b9820b03f5414646988a70f3e17043f4504f8cd219b4472504d918e233c7fb84671fd20bf40d68dfd2097374c7574fbb8f3e3eea824c8cd0c921a2c37850479122235c7d688caa08b1394469504391a6169c3cf87eaa05f117c8175041919a1c7434286f4a07f235c22f8444a07b1c24378503b8fa61f447585039924606c281bc59f1156086c37a50358ad22342819c301119d40c658d8b30a05f0a54183502d92ca17ea815c12d118540a61fa902788be10fa812c7bb11a1408e1fa902188c210fa7eec8891fb9407e2ad8fc0a03b089c466501b918e3f544928f9ea033230c128812ea02f192480ac6250c4139be2e485cb0be939a67348e6f0bed404e68c8ec71a3540464958226a01f31d41bb8c76a01b04bc461500b90d62644438500991a60ea44a583a49d9f029476788c2a00f3144630500599623b146594ff59a763fd2801c8d3066a0e92800c3f5091d3ffe4a684949ffb1aec4654ffb93423f4a7fcc8cd0b5a229c37a4ff7919e119c1804fe79fce35127facfe71a853fce40a83e1119d3fc62d085da9fdf166c2ac4fed874e234a7f5c8d30b5a229c3f74fe9918e119c7cf4fe79a7e3b246a04fdf9fbe230a7f2c45f11ad3f8e346868b1d593f8637989910df13f7e2f889730be53f7644788e49fb71a243438eac9f9b3f344604fd9929e0e9a7ebc8cd03b63f0a7eac1b5118d3f4e46985a110221fb27e8ce751cfe3ac27e7c3a511a53f362ec89730bad3f2e1d488d29f931c444644fc7863a0eb27e2c22911993f0e11288cc9f831e7c34485a70ab13efe20e893b083d3ef6469879510121fca7ddc79d1d593ee676484cc9f6f2334128822c9f6b08b44664fb3892223627d8c2b5055e3aaa7d7c08d0ae223427d6c8c702f611847804f89857e3e227d5c0871f0e21ec4684fa99196224435a4fa782f6105a7d2c87b10d13e8e116892d04513e861ba83711d5d3e7e0d788c69f3b1c3c38988e49f37236443789a110d53e662ee88c09f2f0fd47cac4b3091d3e4e402880b11c93e363e48f8c9f231fec3fb88e49f1f0cfc1a08eaa9f1b1f347584f8b8bc223027b7cf691ede3e2615b8eaa9f0f02243484f85919612cc04e81f89f0715c42b688c1020a3e0609981351d5d3dfe442887b09293df625a848e9ef7123c7bcc33d06763aaa7bbc8cb0406249c0ff4f75877223027b9c76d119d3a5646887b51d2a1ee27b8c49f0d213dbe4608f69078a3aac13f82ea9edb234c7898f6b86560c9c7554f6991820f147b3c08701f93c4e46982b91e253d9646083c5011a03f27b1c331065e3aaa7b0c77f0fdd3d7e184830b1d5d3d766b08d709e073c0c5e64f5b9e062f2a7accf0317913d5e7818bc69eab3c0c5e24ed39da62b7a7a9ced315b93d467698ada9e9f3b4c56c4f4d9da62b5a76fcedf15a13d2e76f8ace9e933b7c5664f479dbe2b2a7a2cedf15913b467688ab29e873b445584f419da22aba79fced115593cf67688aaa9e773bd45514f399dba292a79bcedd14913cd676e8a469e67)) (q (ReplayFast.packedGroup 6 0x3d1e86d8c049e933d247a390d317cd3d1e86e8bf49e93436c6014f519ea23d248698be49e9343745f94f51a1b63002781cf031ea244945d84f51a1be2efa7adcf5b1ea244945d74f51a1be2ef27accf591ea244945d64f51a1be2eea7abcf571ea244945d54f51a1be2ee27a7cf4f1ea23d0455e8f489e9f2b8457350c1a1823d3c7a38f3f157543065708ae49e673ccc8608ef71e5e3b6479690e2a49318c446452478a5a0104460524587f6235a921cd0f222a3442920c8250c4e19fc8cd4f1f9936326478f8c99078e326a78fcf1f11a13fce7f983e5118540de87590369ef7236425a8f7aa47f22a4221523d9d6e05d40af523b9d6a15942ac523991a60ce41eb90fca227235c2589112a16b3ae485a52379d6a02fc04e8080a46b21e446a50a59d6a4292853ceb3214d405675b9014a4673ad40508080a4633ad40438323010148be75b817702bd39be73788c2a45b3ad47f74fc19d6a3f02915c2b905660b0478888cea45343ac393522791b221e441188689f2f3e5c46c522586d224ec1b552238b8219e47835221918636846cc812ea43f36e46e38366a43b0db44848366a43723042ed89691f15486646987eb12f61fca90bc8c90d3225ac34b521591b2125c49684909cd339a44614fe19fc22332909cebd0179484624788d8a41f125c46c520d882e235a905c6b91195482634a88c8a40f1a4c46452058d322322901c6b71195480633288c4a3ff0d3c46851fd9d721cda8fdc82f11a947e6764889ca3ef1da446751f5820223028f9c3af11a547c61d688d2a3df0eac46951ed8bb223028f5c6f5119947a637888cca3cf3af42cc51e58f6e23428f1ceb904f9478676788bf0b09477e3dc88d0a3bb3b1441051db8ede233a8ecc76b119d475e3f988d2a3ab1fac46951d38fda234a8e8ceb702bd473e1a688d0a39b0d4446851cb86a623428e4c35711a1471e76283f2a38b0d5446851c39d7e191a8e0ceb5010146fe07d88c0a37b041446051bb81fa23028dcc0ff118146de08188c0a36b3acc01751b38362231a8d8c7f111a546be76082aca35b106446b51ab8842235a8d4c41f11ad469e20e88d6a34b068446251a39d7601ba8d0c1a31189467e0d288c4a33b3b6c45f8632a3373adc310519983fa232a8cbc1ff119546560fd88ca9d873b0c13651938402232a8c8c7e911a5463e17f88cea31b20cc46a518b8cba23128c4c6631189461e32f88c4a30b20d446a518385fa233a8c0c86b11b145fe43788d8a2fb219c46c517b8dee23328bcc691119145de41588d4a2eb21c446c517390da23628b8c86911b145be09388c2a2db0494461516b845623327d1cfa3119945a62fb88c2a2cf3ad42ac51658bf6230a8b1c5f1118545862fc88c2a2bf17cc461515d8df223328acc5f51185439637988cca2b71bbc4664ecd9d9a13ea89ec4250856238a7a0cf41227a2a6c54e8a9315223bcc8ad913d15363bcc5488a93153a18144618a7d150229ac8728a4f1dc229428adc8c10276230c53d8a8114d64394773ca4f14a23b8e2df80d311a544f689e8ee314fa29ec7738ee314f6456c89e915921ca29b45298f3321823bdc7978ed921c63cb44f288fb13cd456e7718a7b227a23045338a6b22b24392773ca6514d63b9c8725159949e031c528503b98ea40ec63b515786d23e848aac37306de07240e588e2a2a7067c462515191a61ff42d68f1aa29f0b0c1648eaaa29b235c25d88d702f6423a8a5c0db01ae3aaa8a4c8c10e0615b47cc5117918e05d47805147a28e111c22288ad128a445a8a3d14111a5451676684db09f5450e09588c2a283111c4a28444a1c7438c4fc4ee39dc62a12798cf311a6944fe7988d32a27b3b8c5434ef79dee2892860d0c1146944ee01e8da505d944e646580a304ae434289bc8c90ad644d646486c10d2944ce619830d186944c65b486c516d544be63a87cf18ed44b687583e50bde049a895ceff1d5d44a61758e0305d9449e7608eaea24b2e9c8758ba4a2472ddc5bc8b6916d62d744978b54a2431ad4465511f91a60e9448983aea23b230407e890f01f5446e3ff82b305d544662dd86eea22f41a43f4511588c6235a889c295084144460bd841ea21f0bcc47c82eea21b372c780510b919612ec04d90d0a0eb41d429c88c2a2130fe4883c46121f144160d988c6a20743ac38e88c7118611ac0288f00a20305dc46350ff863a0eaa87ec3ab127e0e9287dc8d91fba239443a886ca1f3111c4a0843ea1ef1f2c3e388e49f2b3e5446c50f59182041447c8100a1e7232c05190f1897643427d4c8cb0b023ea2877c467089543b64578530a1d743ac876825f118d43b639188c2a1d72334127825511961c9446150e9919a08d480e50e783ca078c7554eef8b0217c279dc38d0f9e2342776c303119d3bc620d88d6a11f11ac8474edd9d66149a775c4470886364479c4ee991921a644c186949deb232443c8f378c4e1a4279ccdcf1bee3aaa768c78b0f0e3ab276fc8c31e0a24240974ed386e60dbc4714ed791a61fb44cc87e8a1c3438476b8ed31dbe3d0c5618ed11e723cdc77a8ee91dd63b745518a91154a293c7788eed14a2293c5498a911442288c07285c711813bb65148a3d1dda29445278a93152228c451981090bca230a776ca4b1472292452f8a731dda2a2279bcf3714b23cec7798a6e9e733cec7798f3914e6) (q (ReplayFast.packedGroup 6 0x3f129bbc4bf11ad4dd675c8eaaa6e708dc11988e2a4073e048dc4fa9912216047d48e7b24054d3e94192cb250a32449438f2f269d4d8635e9360a6e318b4462536f846a231411c90ab11914db67d7856d23754dae5498a91029e054c7575369a3363ab2740ce8121594d8e9b188c2a6cf11a476653658e8e1f129b1c25122d94d8636188e4a6bf31b463f535d810647029adc2c526694d665e7932717a14d5e46682511f854d5602792f2a6a7397472a915e9faf09347eb5351876e3fb272fd1871cbe46229a7d28b198a4d346688ce119e13cee79d8eaea69b496486c8fe724b63d4c7fa8f40a0af415c46652a3a54618d29a5c62d2315415e11a9056a6931b0475851e78d82479a9a3c25311c54d1646991ef12863fb29a1cb4716b94d06230843ea67f157c8b3533da2ca25bc8ac533b918617f42bc9168a67315f48b35337918215b438891ec9f47233411982451f454cd6233843ea667232c25d817b22714cc68bc8e7121594cbe3bd877911c94cb646085fd0ace3e6281ac8d508aa2314316884723193dd67ba83b90bfa40d2995c0cb019e3aaa994c701262a1bea993cf1d050623428cbc455007e0baa8ccd1991246465a992cecf013e458a991c8c522524b848d253219d9e04448b1531f82ae0554471531da2b626148f5531b9d9e028c8b1531987ae03141d85317a046231a98ac64b0c923ab2989c17723a14c4642388c4a61f39b473a9168a61b192480a4e97a31a3a5c82f530b8c56481a984c0d125b94c1e0e181c91f414c160eb923ca60749141fa88d5260321e48b852ff811a4bf676a88c0a5f743ac12591eaa12b232c8c9890d212940e646390391f3d4be615c80cf25b54bde123825911c54bd613f91e2a5e700cc06791b4a5e30a4c8f152ef8e0e1c0c46080cb1ed14bb60f081df1d554bae875824b22b54ba638d86fd23d54b9e0dc81bd1f414b9611a823f23d54b8e1ff83fd1d554b860dc81bd1d5d4b7e06e83d707614b761258235045d415682a88d6a10f421c46a52db806a46d296cc74b11ae11841fc92c6a5af16cc8b352d5859a0b3c75552d39046209475652d18ce62322967c74923f94b363ff83c711a14b2e63f8c81201e31a46298c58a593196c32c917aa37b23048de890523714b1e46b84bb02f24832962c8c1029e4b0e04591f4a583332c66e4ef79982327477b52bf98f2322a95ecc5718d54aee62b8c66a57330dc62550dba1b6308a95bcc0d184543766068c28a1bf437c86e52b596de2e12959cb6f17154ac69268b58a49f2d0c5ac525796862d7a79ecf3d1661492e9258b0c9eab2bcc5864f51a4962c1a7abcaf3160d449686991251871434e86d90d31849436e86d8f571ea23d545eb50dba1b6303a7abd2551eae495c5ce5255a4a649545c35253a4a2494c5b85251a49a49445ad524da49a493c5a2524d9e7a49345994f3d9e8a3cf458e4f45a4963d145844efb9d6a35e47b18efaa4973d349258af4a55f35d46b98eb3009a3ec401752ad9fe6205a955ceb50192021c0ec8080a1730c6c3ba877d062242e27f7c79b0abe3ad4340857d1fdd407e75a8575203d405e75b88250d16405a954c72b0c6d4a9e3958586a54b1cac2a152a390321d12950c84d0a814a7e44a8742a53b2254368529b9162186a94cc8b10a7d4a5e4578740a52b22bc30c529384c205a2798c26101213b2e1f3805aa1af11bc0b34f3589e6128a7a1cf431e6943067a18a812182435c54c4f4d9e863d347658a82a027404c798525da026497292cd25924b94a466738cf6a51f339467b528d99ce33d2945cce519e94a266638cd6a50f331c66a5285992a3b62941cc7319094a066388c84a4ff31cc641527d98e2320a93dcc5118c549e66178c42a4ef30c46215275985e3112939cc31188949c679f8c189e072e44781526f97263c0a936cb6716f549ae5b28b7aa4d32d9c5be526796722d3a932cb3b16a143868708b28a4c743845934f3595023d327a1cf431e6a295a7a1ca5314d93d766a48f5c9e83351c7ae4f4b9a9235327a9cd471a9949869308b109dcb498458750e1a4c243845894f4f9e9e2bda930d2611dca3d4c7a58f411e862b02930cf4f15f5497e7a78af89ebb352c7ae4fe79a7a3f9a798cd2d1e6149766958f30a27f34a489f525b9a4e44fa809cd03202549666809012a1c733fc87150d999fa438a796ccfb1e593b666518ed89e5f32847975005993e401486c8caaa00b401465b51259842434e86d8c0a9e7f2f7479f4f4797b63d1a7a4cbd91e9143765ea8f50a1b73d5486d90dd17a6434c5f150dda1ba2fc286dd0db17fd3c0e5d18f029eb72e847ad4f59973e3d6286fcb9b1ead3d5692b8f5521be2e648928ba8a1bf437c5db5257970649565b6925396ae49465a0924f965e493658c8f3d960a3d169258af09e9b2a5c860524ba1ae492c7a68f4515722a5479e524b95c22b8a86bca7f1d97294c5344f3393ce3cca86ac9e51e653d767ae90d51d96355a86ad0d51abd3d767ae90d71d96355286bd0d51ab9404e8098d1721ae3432809d0131a41438e8718d1521ae342a871d0131a3d3cb67968d1321ae3422796d0131a393b6676c90d9195d3b668028cba9e5f3cbc86c8cac9e5f401465c4ef79dee43646544ef7a00a32d279fcf3f1dee434c5f54ef7a1ba2fe279fd0db180d3d1e7a38f3f21a62fa279fd0dd17ed) (ReplayFast.packedGroup 6 0x43ac7cf549d919219ec46a949d0e021c1ca4d88c4a93b232443c90cd22f22314a49803f23a2374c8d0549b807e51ea77cc345068e4bfc46688d505e63be41758e091d5e525c460803f01d6039c46288c920fe526633d90cca92f2334a4b867b1191525e4669495118a1c24866549582c247440b588c6a927492446a54918b863eeaa43d4871dfe42447574ee3818e3b8c461548f983a30f4a46cc09256d522e25984c122fd4d1646983b7065a4d127e4cfc9219952262da9338a81350240ee88caa90f230c0998099228552168dd8dbf2371520e46c81db1ef94f7618e80d107a64f72a40cb15162e073c0ea8eaea8ff028c1b150858bfa4212a3ec87911a951ee8a98dd723494c4622a9310a8f3230c8ac896d22c151de14082f2a8eb04dc09c88e2a5eb0c7c14992f4a8e738347575471918a23543168847230d51be42382b3088541d602a9075119d51b627684e122e151ae7a18f4d27c629ea7b5c8d31ed64d42a34c2e912820bc28e7c8d1239e25248ff4f4f902216ec8c8534fa59a3fcc1c891d6a1ab37a46f18f9ea69b231c0b881b92365479675f8eb0a08b45ec8ae897d20893f1e4698fc7128a43fa812c8d1204a4792921d24319c64a44a13934c9e3f490c78f90d51882313c61d934e9e673ccc58188c7118a2bbc9c58f4f16162c7a929d24326994a1678f92849def435478f8ef69e5b490c79650059e3e401292fcf3324bd437e9ac90de9e934d647a453fd9e664ff49298b8a9e8f4d647a35271a6b249c2772cf331dc9519e7998f4ea4974ff4799924aa4c33ccc93050d39e664d649fe90d2a1b74ff4799935921b54ac679993fd2561494679993fd24a144969fe8f3326b244946254f51a7fa3ccc7a852559e664ff492a5465a7fa3ccc9298b849e7b3ccc9fe8f3c9e8b3ccc9fe8f449e9b3ccc9fe8f4c9e873ccc9fe8f42a49b3ccc9fe924d16bd499e9319266a4cb498c9325259a4864962809d24320254976921925ca1c7490c87150d9a4864362944d0d525114a1e86a92869e5f3c7c7974ed99e3e325c76c5463a1aa330aa30d0d51989517e2d285a91d59517625c845d07b6096c26c8ecca8b705e48e8545991a616d43cf9190a8af235ca2ac17b2325514e8918b3d168d514636686cb1d61513e1e98fcea89b232433786c11dd1512e462823522a5512614b88d6a88f46dc47b91f4a88b1e3c3c88eaca88711840bb8f00a117230c0629142a40323149008981211542e661990b918694f3e3fe93cea8830dec1c188e2a87f0c2c01d82f0a87b3ebc464543b91b21a14448917ca8731a1446550ff91a60edc87f50fda1fa234aa1bca930c0a2a42773ca4f14a23b9c2d188c0a73b234462a900f273950d646584bb02f64652a19c8d309d23c4aa18c14d02964202a17c8cd0d0a2334820871d130a1bbaa16c4e909da4172a15d2d328023ab2a14c8cd049645aaa13ccf319b6337aa12c8c50a521c448c3542399d2383c6755421a7fa3ccc5818f3ca83f1154a0ec44112ae110aa0dc8cd046a3ed2a0cc4550889505e463824b282b05ec88254138ce619ec46581dd2823092c7da540f919a43948bd85b71fc550364679133187d3f1e46983b71f8d502e7f3925b1fea4fea779c71d0d063bcaa04c6751191501e21988d6a80b234c15c940387723f667ec8fcaa1c33fcc4089182a7f31c04464540191aa21dc39c905ea4c73ccc931940116024ffc9fc90e0a8033b9487053ffa7162bb286accbd248a32fa799cab511aa492455b53fda7fa3ccc92390d4a7fb231486a80431e654fee6a78f5ca7f33d3c93053f78b6a15ec8b35379919a030c1289378a7eb23040668235006646ea9f9c8d7052a4fc622f920ca7df08e49b89178a7db234c0689350a11f423c46b4e0f908220fc7584e139c26383c1b453eb87960ec282bc8cd0186415a9f4cecf0b020d9a9f3cff3101a0db29f2c28d06e248729f1ca9302762a429f0c04b009e230c9efc811119d4f761db83b0a7b70a541e9836ca7b316d42dc8eaca7af00cc8da4e599cb2398c8af5351a6a2234a9ead1691cae458a76aced50ada47129e9c891097a0db29e8c6010c0623929e7c56d20c140964b49024a79b4f144b3930a9cd7230c75885351cd54f2e46185fd0aee45a29e4c031008a46d29e3c461089548b62bd922ca617232435f930aa78b232435f862b21594f0e463804f118e11ac0bd8f00a7831c5c7e24e7fa2f239fc90453bf8522478a9dec3c7100623429ddc03723694ee604a935ca76f182430388e4a76b233411a8fc4a7670f4c88f53b184a2230a9d7d20d23520a346ef8eaea69f313462f8c6d269d4eb62598498a75723341258fc2a75321ec90453a7962a073458b53a596d21b1c5b553a396063d5a9d0c8c90d8215ac860539f91921c3c35e9216a73b31649cdcc6918f54306464920712fe4822779c57b22413d0e7a18ef321814e6643c88c8a72f022c9705371846a4dc4464539598764e4e6088c26a7232c543338b16a14f14dc853538f8e223c629c6cce9108233aa9c5cb1503822c5a9c4cc75070e31da9c3ceb31d553bc646b8ef1127246a29c2c8c50c52199c8c45383999a337a9c0cb3f168d4dfe09a88c2a3bf09447e24e7196d21b245b5505b98ea416c63b4e779cee39c48ef537d83ae07647554f73812e484a8ecc8cf23b226547b9537b8c463ab29bcc8cd046a)))) (q (q (ReplayFast.packedGroup 6 0x24dc1b3511ba732446ca5e932729b6461446254bd890a122ca6488d6a9b7058c8fd54cd8eaa3d3a88dc4850916446c244847b29524b64a6693991d6e137c4698f311f76138446688ad0902536c9cc84df11a63cc4a5484e1119a22b423d848509021224a5e8f271191536e462816311aa47ec46487391d5a488c22a8ecf29b60da4966922b232d4b6646891c9120a4732793c8c7119a19ec98e862f0e023adc4698fbb299e372c8bc90ad0ac61a8475688cb1e4e47543d491fd25b2423c4674f279d1a4612a66d3991d6e137c4698f311f7652a427088cd115a11ec242848b09123fcc8c8905d20d24b34a6694bd232e231488d88c90cf61c0431791790f52461288dd4d323a1533624284810916533426f88d309c223344568eb71e623eec993905d259a46448349399230a231401f845522523abc89d94a323f5533646b816d299a05b48e84f31a93a3cc29ccd39911a95276a4e88c8a07b233498a903ca9bf3b144724f31a952137c46984e1119a22b423d84850902122c24488c90cf653444628f310e062304a6f816102c647ec22a9327007e52f4a50878929b64b3488d919705d2233c834922b1b4a3d3c7578f2711853cc679891e91ca6234c3c494df23aa058ca6a94969e63537c0b1949723f650f499391cc9e4f37f490e54db91a6475478d906929b6233aa5ec8d1078a4722a6ac7a923f553467188e2d29a22332a6fd1d1295e231a7fbc0511fed46168c288d4a95b38b446994a50eae46447a78ff31e3b230ca65c0a306d152a627088cd295219ec46454a989161214a5494c911ad52c646394c3a9863fa646788c70092119c8198da51fd152a6a5494b111a2137c46984e1119a22b4242848129964b343fe88c11e3a234c46688ad263a5374a564f1d918a00fc78e8e0529bd3c764648455118200fc0b088d11afa35e44668eaf1e3a05847578dcb11ae5354a5e4f1da3d64b94a508da51b420ba48df8f1d0ae23c9c7988f22a99723446e588d30f12532aa6fce0928d13cc67988286a9bb372ca6654db82c200fc7af82eea9b31c0c46454ada95a235a97ec7030ada47b2a1ed43d25f9530646284552981535e7078ebb1d5d535623088c6a9a752bc46354d18e024c548f454cf8cf621ec43954aba956231aa66c8d71bb646a423088c6a9973c6c9f988cea30b47ec4c09184a98b4c448c254b79d760e0475754c9a2024742a60c03f22a552b64638461295941961599064a95352a427084df11a652c42428481119a170c75b85c11d5a235496994c111ae05dc46354c191a21ce43c4920d27e65124467875523f945560bb920ca95352a446b50d590f645e2a5cc0471d5d52a623088c6a96352c4a5454b390f221caa58c8c708c2235aa52c8d31e22202477cc757219d52a6a548ef91d6e137c46984e1119a22b426784d708f61214245844520d2529446294b11f420acc46792ff29661c24a5c8f4f1e36454446192cd239e0b6c16890d51b2e3684a4d86852072232a86ad0d522aa231a86ad1a3008e231aa59c8cd11a64bfc75b88c1078a00eca5981351b2e3684461942f2072232aa59d4b3237e52e47a788c3118e52d40238f9f21aa072c76954bda1d652f46cc8f00a5ff16b42e2937f2975531e02888c2a92b231c8d988ff220952c646488cd0cf652c48e88dd7297a4c742dd88c72366441447f88c2a94b234c46494a5119a19ec1b885ad0e0652547fc8fa1118e531c97088c325fe1c740ba88caa94b529446088cd00725304a5088cd0cf653244608039119a372c8d094b7118604d4a6285c529755316466867b298a4c72a64d2ff0b8a4dfca5d54a5a94a3e84a5891d0a96f23342dd94b6a98f3fe4a62d0eb218937962e2937f288d530e028904ca97f0f148cb54bb918200ec1e291b69c571d3490654c183a2074c76952ff919a52f48f5870325fe5282a54c4df11a6138446688ad099e135c2428481091610d422a88c5295247441b994c11c5652eca5f931d0b5a17142dd88c1118651d4a618dd71bca3e846cc8edea987441412488c6a9830dbc1b99080a97f52f498388c6a97b43ac88254bb8cf62322a59c70b0e1246fc01d88c0a96b2334875825728724c72a54c8c91b96115446288d3119a19ec38094b11f421134a5494b5296552e646688651f76192c8f454b7a082232c91e88c6a96b16b446054b3919a19eca5894ad263952c60b588c6a95f05dc46b52ff8072230277ccef908aa4bfc27088cd118a4fe4a4c88d4a95b231c87588d72202510c882920d1b3237fc7575499a9322322a55c0472187095c78054a99da60544a5490c3118e230c91e9041119552a646685c50b7652a2861c8cd263a43ac46381c9218552a64618ed32952011c46354a99dbe092446354a78b76230aa52c1611f414dfe2d685bb26fe2302a4bc8c902c6525a6cecd992209366e46291eb118e43ac0de91a11b964412a4bd179293b21e446a4ef989c2133c26b848509163be421d949d08760d141a392ff09c21214245949709be234c27088cd1b3600f46ce8d95118a1c24a4d86852072232a6cdc4df11a6138446682e91b4a366ca52870d27f24692a52d49b0cf62322a4bcfa1292e2352a4ec345068e4bfc46688c1293a3e8401d82e91b4a366c18b88cd119219ec97f8ed321aa469438090cd11a9528ea4991a0a9431c0438391a4a93f028c8b7549b9ff2) (ReplayFast.packedGroup 6 0x12ec04d8f771b920d9aa44c77f0ac65222a67c789299d541619a9504a08b4114466547188aa51c2a5ac2512969515e46c867b244d3d3e7a788d2a6ef2244465937728ad55d646983d3056247c29e6d3cd11913ea67d488caa7831c0c9e052e9a5d2233296bc6790ac64b5a96dc2bf25b5444646b84b322213bee6b98efaaae7421c250553b809654ea9dfc3fd277d4bd615b83f725e955c63ba909b0efa4792a56cce919d6428ca56516ba2d62332989c3f926253bce77988caa63b4c744664e0b91ae37f47058418a33719dc3118649233555be99388bb0e7d3d5692f8f54aadb15fc7e0556b91a61ff42d0905ca5874b0c460556989da45caab3c8c3012e450aab2c7390f79440e3389102aac703748f7556190f645caaafc89122e555761fb83f91d55556e33d9170a99f229ca6755598c4645e2aabc3f511ad5556464856d2aa71c44866555199223cbaaa7c04f236955364608035236d552e0718eaaaa93189c8cd53ad83b64eb2aa3c6731e4d55168db8911237d541e464950722f1440e2b19102aa870f641d84f6191a61ff47b04ee181aa03647554ee39dc63b8446055419186450c47f902aaa7f4a14943553d98123042a9dc0c127ad54e6a8d951d11c541d683a88c6aa6f1ff482e500d9186450c480900caa6b31eca99d463191a4012a98c7092a3d5336a6688d2aa5f20e4675552d962a413c58b552b827e18144615199a332232a83ec8c11f32258c83e552988c2235aa93c7ab0f5a417a742ce851d6154966c38d8515262a449b5813f118250dc461552399923334671929124b23f9c9fd8ff524b6509ea1390d8aa431c74461551fa1ca26348f4551d98660c6461a551b986a0c546194ef79866251c61a52bfa57e3bdaa8cc8c307be014481555158f1a5452a8bced72a2b0c8446854e1a9c2231aa89c8cd0e321bfc8f5551189ce139446688ad11a5458e461881122c5543e466915b12ea45eaa86c13b0c262302a35d46b0b6229447a18a7d14f650dc0618a651e9951ae4608a671dc62944a35550b918609348a155098b4e157c3389102a88f511c4605507930e4272a82c8d3064223443c69150aa073824757550191962d4c89894ff96ba2dca8d3c8d708c2469c49d949ca9fb2304533946aa81b42f4a0650c7a18e231aa7dc171220953dea7b88d2a9f3234c78889771f7953de8eb897723214f3e43d93cea9eb4f3c4684f739f023dcaa79d20d1c0246a2a78c7930f2e3ab2881c7970afe459a880d10122054efe197827f055e4efa738cd73057e00d473854ef806a0baa89ec137027244f47c0512396f2448c5a98b5ca9db233c1598f0aa2d745ac4888fc29ddb233c7768937206553ae1fb92f09ce33aac83991b49dbb14a476e53a5a74a39c475854ad885e238a879c8d30f124c463fe91d4a733232c25d9076a2370354a54524996d251445b554e9918a08d48d24ef991a63be48c8510d85de24d41764d9b886a3e7aa54c09f2381536605f80c11d553cc646a8f311d6e137c46984e1119a22b4242848129b252a443294911b3552a6240848509c2137c46988cd115a3cc4a6c94a910c64432a54c48909161204242847b09c2137c46988cd115a52a479894d911ae53a42448481090a11ec27084df11a62334a548f3129b2372c75b93f3119e49242dd85c30b82446c4618f231d59492646988cd115a1a146cd54e9919653a492493991d6e234c2dd85c30b82446c4618ead1e46233c159845f20be4c4422254e9a9d243cc46688d31d6e52b4a758257118d53ae4618811219e1a346cd50f3919a3adc46594ad11ae372c87988d31d6e233440890cf0d1a366a879d0f3118544ee894913aa9d3372c9f988cea27744ec75754e7807e4c8aa72cc7f19e232446708f2f1b3b518466854d989161214463931311ad537614a921ca9c3119c7804f319e62137c46984e1119a22b424284810916538433d88c8a9a724d48e554e1a9c2534c8e854e191a65384a6e88cd118216b4a6c91eb21d6372c6ce88d6a9bb53747574d9d918e11846ce9442a9c7235c230920ca9c3231c6e594c9293b235c23091a8a99310c446b4f3189be234c27088cd115a1214240848b1e62218ca6488c10b5a52746e594d923d6231c87588d708c2510c8d4920d220a376c70094db9b323abaa4ed1d12202235aa62c5c30b823ab2715d16d121e45ba7f2c8cd0b865342a64cf3110c6137c46984e1119a22b42428481299244364668d9b0b86170496988d49b37231c6e588cd11ae11848d4920d1bb63804757803b1b364c748758d9d2219366e46688c525c2115446494a11b355326242848b2992235a798c4890902137c46994a909c2233475b8f31292216ec46185c30b823ab4242847b22363c8c4678fe523fa38ac83484452732531446a4fe59fca440446b4f27912221ca715c45f11ad3f96a6a8fe51c555356a24921c9e471d548fe87490e96487288dc8d30b863adc2e08ead0b5a230499392d90e722352798d4a91d6e137c46984e1119a22b423d84850902122c2448f311f76446c4608f23264e53544678f271b965364464867b1ff243ac4638467221a441402880491bae230c757904121a23b3c99f8ead1d1a464414493e69e4712142458f23293a461446a887911915276462949d29b53c8e8e894af118d53564698f1b22a24b348e44f27a3a2440446b54bd86d2)) (q (ReplayFast.packedGroup 6 0xf7476656879b4206dab42c8cb02f64252b41c3f907ee41cab40c8d90f125582a1cc4b1097650e446c567f983a3bdc60f567d91ae34dc25e8d38a4cb59d459b9264ab1f2d8c8914ff79fee233a983d3072b1e3b4a740ce871d0159ee767809922c959e6362820f11954dee294937aacef45e47e89208aceb2caca048b2cace71154220545391962d545b09452ace3234c06883b91fd959be619830d1869594646983b92ca159b601e830b221959ae1eb88c2acd3367467056678eaa1d5c75654ef878a53bab32d2b7256b4ad486f5247a48e010c46252ab81420c8c9555663a362392c8f656619baa378484a565f86d624341b64ee3919a13a4771565d96d2082c5b5565b9182022c1e29446acb3093411a80c309c208bab2bc085223547be46991f1128a47bab2ad4091322233427695e0aca7233427495e0aca3234c1ec964f818a47c2b26cee7118629f49f18f44a7db234c27193ecac97115c22155b1919e0f7c02895b0ac933ab4a7891fcab63233c23382b323053b8e46680dd275553f677388c314f650dc7a24f4d9dce3d34a7e4ee7949e29447738ee31185576e5a48b5d2bb55026a0495b11199591ea318c2aac8b234c1db9643818a47bab20ceab01420d8ab1fc6770cf23ab27a6cf4d1e8650dc53e563daa960f4caf8563b88aa110ab1cd475263e4562953c8cb112246028f0c8d323e6246c8f8515591ae4b8c14a91549cdb39b43538ea323c2224c9538896a38f050c18991c6a3cb0e043ea91e4ac0b230409a9604a8ff12eca3f563786ea026491256359866426c61a5633987e42f46198c352bba30443ba92492c6357045b98b88aae330ccab88c34ac5f560496683971e3558b618f8eaaac573774757562986423d6ab13c36312920d92b12cdc51d5d5876b0e917cac474e74a994f5b9f424f941b480991d5d4f3e9e788d0ab4744d4ad14f59a3fe370c8e455c1ab823d62781d5c124da2d8c7818b7724e22e3493c8f5b200e518c93e8c2b2a7e30fc9458c4f2b52494a86fd5c121bd5886ae08f5aa4df5704937561fab823c0a869d5c121a5436eae090daa24b57048925203918251ec901561d931645d2b0dc8d11d5e3e8414091c4ac334e640eb88caac2f12ecb0ac09b06cd47968f28eaeac270f1446856119ba637448cf5559919215b4aac560f919a092c7e1560d81b6012c8da5397a392472c1409396ac17126c24e95acac13235c14a91131baa4832b03d1d11ef23ecab02c8c1007246f2b01c3250f1a2342b00cff327ce57d4a8155ff87ea1112afece971d0e3ac2793c7951e4d57ee0fb81f51e0157e66d68db121a157de6d68db306c5538e76d94e3118d57d61b68dbd06c557ce25884bd22fd57c61da831d076157be46c887b0f064602a06cc2d28193e9646c87891f49512e462803f289557b62cf87030df54fee62c8c6f250654fc94592591fce4fec7fa925b21b233c46708d9d2aa257ae63f92cb225e31929c0cb77224644c49c055e991b21a14452888f22e5579e43c88c8abcb5324a038eaea8a3514446455e388ae4282af0c8cd285224449d555df962a19ac58b55dd98661df461a55db96ea2cf492754d7a80e535a742ce5f1d0a4622aecc8c90ac61a048bc55d791a6229c7178e2d0b865292aeacec11d61535ea6494d6aba7235c9f8845f2ba337548d5502591a21f2481255cfaaaa23029f8d3f111ad40564129014ab9b235c0bd94e29e0f1a0478355cb8cfe1a0475655c9919e11ac0289182ab8f235c2358fa6ab8b2364acd917cab87231c1258facab832e5cabf8b94a4c349845818b0aab7f3124623959b064a236484488d0ab7b232443c9178a6d34b4c9b4535186524d42addc60b0c223ac2adcc59f118556de2c093d4ab6b37ec6ff91c49c1b383470391c49ecf2304755932b1ecd4006337867b0cfa232c46c84b30652137c8004fa791ae12cc7d355b391820f1401f911c9df7536477d55b18cfa2322ad7c5b30b6e3ab2ad6c1bf0376238aad5c8c910f619cc8604eff91860f5c77f5559919221ec388867f2ab156a662e8cf118da338463f95511b39565e469831d07a6565aad3caef1eaa231458f8b2127162c047ab55a5919a034411a9011919a40447e2559791a60ac4acb531191a60c84a8a931111a13f5e7eb88ccab4739fc75855a18e3a167c8b4559f8b3e1beaacecc7b18fa44bc63292baab370c9419c88d12b331e2446950258e764092acbc3b523e556563d1905eab270344a02559187ee0fe4aa550e399da438aac5c7892b15563e0e281cb1f4156364698795101a4642a76cff329d9562e43b9288a4d31c748ad535b89d24d6a936d26d24d22da45b58b6116aa24bc5a9558991aa21e482f5587919221e49984f3f9fc24394a8888d8a51323648b8898f22e95046a0888cc9e9355f48f45461918629ec7738f42a257230c78683d7212244aa831d06323d14a1694294609db33b64a3052879db24a1a7accf591e913b967728b22a4c349845925461a8c24a229acd46119a540168028c79191d3d1e7a393591e7e306aac2cf47182d518e7a38c14a00b4014a314f2f99263cbaaa5c0e12a95560e77185a31185560677185bf118555feabf88c90e2e08fc460557f918a1c54464557d9dc616f446153afa75e235a826cfe920993dce6c38f72aaf7230409a94d9236d55e61fc88d6a85750ac46a55779196) (q (ReplayFast.packedGroup 6 0x3cbabc3d6051f415e168cf88f723413cce79996b0ab4f569cb5856b5987a5ad2bc1c59f0e3a5d32bc0d0eb22f55dfe7c09540aefb0cd4271971caef73044a905779aed62dcabbbc8c716064e2c8695749ae920db2bbac8d3063a0ed48f85403a806234abb9cda31f020a3490e5771851a3abab7fc2952dfd3fd6549814515213afe5498a911d7e4daa89fd0131e5a3f9c89f8f4b1fea3d72b9fc3df2e7d5dbe46987f7100e475abb6c251045d49a6ad79268a5af15ec96b57039522051cb814f179e2e230abb5d13116a95da604394a8aecf3b04add56edadda230abb2cb6916d65b0e10596c2ac9f0f5cb274e2b8146095c7155763806e0bbabb0cdab2375590e1eb9642a2331c7488c56f583765bd2bafd35919c143f6abe859f2cd643f2795d0751e555c76b8e88d2aebb30cc3bc8c34ad6f30cc61a95dd2d6d5d6e29a9478a91f39248f656d1ada247b282bc8c716064e2c9285461a8c23d3482b8a64ae6f2bbc46288c716064e2cb9b50e9919a41cc8744ef7ad6a3bdca475521984e5ceabacd759018a5482bacd57d01a2456ababd2e12b5a0f2cafa573187ae5cc2baacc7518ee0df41c288e2aea70c74769836caea32e34b10574f99d25794675574d8cde1c0c8f5574ba6b2548aba4d5f52a073694a815747963e5ac2ba2c433217159067869640ae870c24a3b57419992319463692832a7e235462c92cb18d25544664967d1b3a33a4675938d2a4610cca5b9534ae7f0cf4b98573daaa231ec6ce95332a455cd62b19734ae7730ecb5a5739807e53a278bc2571e2d500e15894029d7f3afcadd572f96e65cbab9bcf5720614ece9d988d2a0d30af483488d2ae6b19c49fb5733861246bab98c09f06c55cbe6138b892b823042b96c68324595cae0ba9138ae530f5c8a590fca3871afc8e15727a29652a2b92d03116915c8e4618a7b286e4932b90d031249d5c7e7d09098a3cb31d463b938923c95c761eb80dd21f945962bb9164ae3744fc7fa5665acca4ae2b8cd2b72ae24ae2a40cc13184d47963eb91e4a3c30c748f056bfa49e4ad278fd533182231ec6138c692b7f30ecb5a8c58a4cb2bbca3392612d663d34ad396b1169a563c5c6962128c630ac932926d2c3e49c493c900718ca2314adf8f1f27125afc613948118224934b18569d96925a72b8bcec1217d5a765a9950116ba5a72b8accdf18b23334b89cc692a6942661b6836905124262b88cb892b815c3e7578f5f235d5c368188b4916b951ce1b695f528e55c2e53288c1118629eca1b92b0ae1331b494192cb2a7e5544b83d28b1b3a338467890d928155c1646c95cb1f495c0e0a488e2ae0302548e056ffabea3d7a9cad3952d695bf617988fd05e1495692a90deadf7035c04f916c9fb33f6446956f999d25a8467556f791a60314a0254eb867653aa773cc5b18d256747738c7aadeb08ec8d256f381325502b78c04b01824b6a94cd2990a655bbe3149216a16b42d475552af806a4abab76c0a31c555bae38088c8add315f496b56e7a56e4ae2b72ce2b1185556e46c887b2ab55b8e1069212a197232444090caadc32da4b3c8b6a9bc73f0c6f1901cad8b5b344a796c4adbf14a4a2256dd827a0dec90956db98664cbc61a521b8a5617fc90d56d9866a0ee498c56d781ba400a7bec3351ef95b56b6a88c8a6230cd498856d591025b4e31695069faf16b42d08fd7118546c640891b0ada339747cc56cf919215b477a4f378ada220479b5395983e233c604913327295b369de87fd1fd95b2e8739210ad931ff48f656c79fe60f5c73556c5a77a1ff47e552cf8e724b3a871d28b1b3a438ab61d6791d5d5b069c48eaf2d7f31d41c08c769cd74f2c7354e3d9c7a39aa871cce1199a33c466f90e3281552de63a8c77271252dc82d522d8ac248b28b2ce411c7e42148b2896527955af675e8eb0ad770c74789544fab361e24a2750dba1b64ae2b5cc671245953d639c94f4ad6f1dd47585421848a3f12773d00f18a542d67bc90b4a4b7496c7fa4f038efe2034ab55003a006234a841d08311a54fee9e388d6a1070f5c841567dacfa4feaadfd5bf2cfa3c0aa91d67d2a45490eb3e92429e3f56fcb3e8f1eaceb59d47739420a4a759f492952b9ab7e4ae29fecee72cea4ff293dd5bf24f5401eadf9006a4973b9c92550db9dce59d486d52b19dce59d495852519dce59d49284f519dce3d4292acee72cea4952a32cee72cea519279ecee72cea3cf27a2cee71e893d0e7738f42a06359d4818524dacea3b9c9265267acea499a931d67524c62ce45a84fe7acfa3f9a7fad67d1fe95ad6adf8c4cad6759d459b56b1acea2cd2b57d5bf189d5ab6461871d210a40b68169168ad57167c84285e29d2b3a54b3b56a99fda245c8f9529ba536185a9a4c6bf26915a9e01b960ca0070f5c80156a59186167c409933b1cd55a8e1dc9196a24b55fc80850d3acea56fc77390d3257259fc892540bacfa4974a055309a6fa4c22b50d5e51d7a383ab4fc03f237d5a765ba8b3f249d5a6e7d088d0ad3357948d65683ad065a62ae6c4bb2b995a6611190f908c2231ab4bd30722095a56b3a8ee71ea240c49ff8f3cad2712a425b95acad23493c959d2b32b814fc614a914f02ee4fc2b47c8d910f2556ab46d0751e01580eb018789238957168b989a32b895a2e6f08eae9b2f365c6d0901a9b47371c6d19502ad13) (ReplayFast.packedGroup 6 0x566c3c7879113361a14c1f88d511ae0a54c20926911865aa4b2895991182517c81e52698f12234c3c7868526b649a2c20d015104a57cca71583f88ce5fcc21f583d9122411c12b88caaabf2364342955eb077235c0bd949cb0733aac0278facb06f13a4225583591b221dc8b8935b104a208cc19d45f23d160c60e38eae9c0f381cc185829a1d6092cc1458319bf646b2ab0c8d90cf655828f8d32b23e1600e803940d184e600ac15d78122d960a6384859f1fc1609e159982711860f7c028982912b2119c22288d7052a0b7c1835827b052256446497f309c2609c2dd982b0cde4534465582f9022599c76b582d9d5e3d7c0248306b0574c7438e914d119560a681488d6b04f234c26f8335304e0fd446b582791a60f4c8f982e508ce1122c12c2571f59440e2e091029e83485c8c48e5f1e81608e04c96e4b04337546ef9494b03f3b6c780581d8e024112c0dc8cb04ae602ac0cd3a3302f4ffcba3560991ae12c4b0456ed9186014412b96ecb02b1c648bd581399f24362956c171038e3f52952d2a525595aa623396a905ca112aa97d52f19d14c3e9ea930f1c1d437e25788e29dcf316c6648ee718d254cc6409551250e437ac08c8d709624fcac07d46f20bd603605094bcb017232c259817b21a1515646584b328a96026380963f23d1601e5a394ffa9fe5c42877c45521dd601617391baa7473d549d196b0b0075cecb9e4eef8e3a3bba782c8c321763c128aac8d709624552701cdfb1c060c1ac00c68525a63c9abffc30701323d7ab76c8c307be5bb289fcc651dce4b2ca998f2f227d5ff6024830b1dd95fee02792f8aff30f4c1d857f78cf61c04bf857f58f12566c9d957bb967a2d1cbdd88c8afe722b427588d2aacf230c0999566afe347a44bc917a9e93088c7a457ef8e064e962d691e8af7b5ef44645275983a233c93c9275186630d4aee8c2b0eea518c9d297ed96e65882bf5c6c1215d5fa67a18f4d14fa5e0c53357ada8c65eb294cd2991e555f9ea0390b8afcb38ec31597b49cd7230c38e8e6aafc70ecc1e591eeafc323644539680ac9b2304533964cafbf30fcb575707999249f4a9f88d518225034613973d2d665cec6368c33186a577463f831b2aa25be4b835709a56a44c4464548d9826503461396af291a5c22beec8c925625f72a46d48d2d695f7689892b4ae735ce4462548f9332523c768559989c213a4acc88d8adb30ae4b6c505b9c72416ab9eccc92d6631b4940953f2e7954065a39500afb7233c60f91332a415f662d592d2afaf0f5c06291eeafab0f5c062831d23dd5f4e46c92d32b155afe5a996bf11955f469699288af9f027c9124f5d8aee3ff27f3cfe71eb940ae04c902aaf9b1ff48d857cba87a041ab81d70315255dae959976b27f95f263818ee8ab5354fcad456d7adae234ab93c2cd2e4e4b52be3cc7b1e5d5db6061976caf8b3b9c7975543818a550abe1d585185548de0f09236af8325c47fe52a5a54a206aa65c4b5299546c62d091b0ae57232c25a81df2e555efe3379349242d5ef62b687032a0d5eee92b9778a6174f14985957f287a44727cbc1df1f2d5ee60f08f96af47230c05f97a2af6f51ec75756a385725a8abdac66f26921a6a7a0ce831f193d4e7a98f40af67528c8bc4f27914e21dc79357b1aa025c42addca932b762a4279bc8c90cee1c0c79b576d846a5db2bd7cf431ead5eb661597ab987e5acabd4c3292f4f0ed4b544f2d866a3cb2bd2d349240d4b06549931f152157b633795ec9e5b12c4908571bae765ad4aee92b724924ad2b5fc8c9167a44c4b5f5013999e337c67990d920263f9c7ae971b1e5a33bc66492c0aee35dc490e57a3813e40aab84d0332e115e866378c7ea4f7028caa04f8583c2232c12b8f849e8f33a4a6b8ceaae7b3164b9e4e71a6b2548a9cbc8d1078a4e5a8aacd791aea45528b2d16511853bee6bc8d7b1df5564e46984e92b2535de6bb8d751ce149be9378f46ac3f587c7a35271a4de49c27a5d61f24e13f9e7f38f4a9ea73f9c7a956afad5e49ea819d6af18bd5aceb578c5c9dcb3b94b595261a4c25acab10cb8f2c415ac659096b0a75312f446b4faf919247049188faf27522342b03d60711b158f6158963cac032034b0050fd8b5a0cd487e578baf162362b94d72911a549a693488cca6a34d44469574dae9a2332b7dd6fb1185446688c88cca437486c46056bbad76234a967c781259d3f5eac08fd6acb3076cb2c55cdab9a235aae2d5c511b1531e40488cf1fe62034a639032ab435684461579fa48a13b422354ed902253b2ac5d58b11b137962d68de511813dce6c28f72af3b41a43ad579baafe0902bccd40903cd5e0ebc188ccaefb5df446957358f165cd2b5cc55f2d714abe06092ae9e073c0c46956a9ad52234a9f0cd8f1fe636449f090089f7f3efc46b5443a886231a790d0751e413c96a498f249dcf3b9c9ce50df9b3a548abc6d78d21bd5d9e5498a912ece4daa782cf811e095a9e15d96a6a8cb519486f573d98fe31a4b9e579784ae230abcacb7f2e215e4e33786faa32743446dd9192ac87234c19a9642ab832dcc9595779aef2576aad4d28b187e494cb5795a8a7fb4ff4ae052fda5fa2302bc8c5a70b563ab2bc7d03124ad5e3659e9464af17572caf7513f9b3a33346708cdf19e233b486c913eae1f3e84b87578984360884868539ba736))))) (q (q (q (ReplayFast.packedGroup 6 0x1e24644878318ca1e3c4cd86852dea52b4a46985711924db4972985330a14db68a994930d5223249b69600b0af2dfcb5f585587f20fdc99558538c4e56bac28d57f215a1aa4b5f56f5adea2312c27c8d3077247bac26d8492b321e2446984eb118a4e2c577946716062c2cba397bb2e6e5fa4464584b91ae0a4c1fb95ccb09356643c488d309d61e3c3c89315308e230cbfb88c8a8ff0a4ca3f58478f12234cacd80c507723a0ac22ccf128174364a05509789d6137c84b584391b2229c3c49170aa33231c88294f325c13ea6465871d1f515d6623083f5228160b622d8442a6ef408446b518987ee4082bb5d2512ed55bce46181332de5383e5aa9464af0b5e1446257a381e603d48a950b59d564b54b065831918629f49f18f50a8174974a05925b2fe63d4a9d3cb15162e231c9d39830a2db3b3c2f5916c9ba337446eb9494a5a35024b0792d111955b7eb6f88d29ba7374c6ee9194b01f06f402490389e0b2334aa5937d2c1d58064648879240d392e466824d26fa3f0a741c78911a60f5c8f757f59e36475c3aa94c4a7670acc9d9582785664ecabc9c5bb2f25565604f914eaca312cc7d95823a62a5fda918c3df1e1560ae46c8877305543c6465817b21e160ae9699170a01b230c7c08eaf012640329b1d36330554e9638493a4b03f43acc0f53b3a766235446487010c5a220491888c33046236433d95d92aaa2304b28924510464c54233959508ae1112acac8d51192608c46c867b2aaa230438094990ad6220431695d92462230c02893b308ce565496988d720423d24c1390eb2fea397c8c38e831d62392c7238ec12c023c12c13c6fb22f6170c9ad88d2aca3235444088d90cf6380c8b8959b2ca15656aca9170b04748c446180511192608c33788cb04ae3eb446b5823b046235446488810c5a1c0423390cb0ac64c5439c9827248a2564c075827b04e48c4464870111aa432c2b688c108ce10fc26b84cf11865bc446b88c300a2119c1ef91132c12455485a913d2f45608ec1183f511ad608ec11923111862354464862d0e02383ca04866f2312119ca0c5189a312232c12b805108ce235c8888fa728aa05ecc05828b1b76378475781cd036d383e46a88c9110218b438084672662383c23394189c1f397c7418eb10e7645dc46488812662397c7079112afeb43ac222819d1b35608e2338457088948c646a88c9110218b438093b324625764c1197f50c96192498a944528ad5fd6c1188c911aa1c0491894990ada23049d997f72fea556c92288c92766608c91888d50e0252642b688c12fee5fd4a2b955b104a56bcbc9914d11955fd6acc97f4b047232438088d5110218b491895d908ce608c325864926ee50aac11c8c924624eccbfb84e1266a0fd446b537788ae51bc4ac8444a463236491883f511ad5e4e38e9792a46348c446985bb11b223249d99377229a232a9bbc71d0cde4ddc98e523191b2119c26f843f07ea235a9bbc4e1266945d646c917122ea50249bb559f8e3a1a14acf557587724cacaba5325a64a48c2c1ad00724f960fec1f931cb083137c469877f22a140c6b3a90312e063b24a9656019fe60f6476b4df1a88653627f4c25d1d9941b661f973cb00b56b4882523ba5c206dab6fd32b1fd94ece9d988d3114e2364b6f83f511ad5cb62b190ca9e2f4e44aef8eb0a8071c0431691889bf315ac34d5347848a4d1ab6fd7f30566119c21f583fa1d63c0288bc257222d4ece9d9983f11b22644460955511a94ece9d996df1bf260fc46c88a72fe6235c1fc9402a89f4c5474256df858a5fcc233843ea76760fc46c89912766235446c955511814ecebf9983f11b2229c16293b2b07f60fc1fa88d6b07f0b14bf98467087d3a0e464862923123a0c90b57d38c525efa934c56d2195609e159982724d24914be9983f11860f7c0289269248a609c46c88c90e0219ec70196df2ab6425c46a87910f1e513c31693152b323d2490b917b1e2e1a8446557d391a6380c464583fa4d24914c1388c91c06234c1e9982711b2232433d870124d24914b6f955b0f221e3cc1f944e9c07236433d88a71f495b7ec1388d924d2491499397f31192119c46a862d28de5622a27c8c92b365fd4a2791f3118255f49de95592dbe4cdac1fd3152b325fc2b54c4e90885500e9959402a4d34534934515fa2c225e48af5269a4d2119cb54843f088a19243258985307e609c46b82951c06234c46c9445119616ec820821b0446085c46a88d30b76235c14a88d90d0a119c43b97d322e63ad4b96857b24764ea49f995d302ee60147f9881121c241b47f4804f1be25802c02c8d320ba4b34c024e03918601441ef82df060d37c66f88eaaa4d30f4c233844511ae0a5493488c300a20b7c1835269ad524d6c325982711b21924a2288cb307e50bc2d988d52fa3236443b97d0ad535aa446592691c0560ce38498329c07119c46183df00a2380cc13983f3082230c028846707be380cc13983f306a2352c20c8d5118601441ef88d71e16454446088d3052a2364342846710ee6104ac5917310464ea4a6295d3296a608cc1658359186119c1ef88d7052a2364342887722e64ea4ae9983511823e04bac9519013260b2c1ac70930695aa646596a9304e2364c1f935b2fee2322b54d82711b21a1438e88d31e1e1c044645269a4d2232aacfc7092b3d49a6c1388d90f12) (ReplayFast.packedGroup 6 0x4e5a788c1b91e21385e23382b328314f3e4688789279d6196c3288cf0566619446788c708ce2564a0c4f1182de44129aec09326b93c8e43c92d310e5618e04c809f30c540ae46181332055370e46081330f1256042e094c5288e4b4c39c8dc31e4537be33d870121993bee04f8efa9bb7230433d94931bb63e0483f94471f7b50f4ade576f89c2233426f88d30b86170496985bb11861e2424484811d6e3cc4a628dc90e723c8ac32d865118e2564c2d88d6b0cb544426f88d330ca1e2427088cd20d23d3c461976f087610e48a888c1118e19ec6be84890902122c26784d71f7a37bcac094d91dae3c4478d8f311fe6203c3fd8099309e00fc1b4911d28d2385c1c18dc9047656b48cc88e3292a3b1c6e5936111aa42c4bc24defaa22137c46998650f12138446690691e9e230c463848b1bde3ef4a8884df11a661943c484e1119a41a47a788c3087610e48a888c1118e1224240848b11ae37447f98ed720a2170c01f946911aa6004a818115022642ecbb95503a5a6230401f887b0f1219ec8dc944720fe50f4a518ef50372064475693130e723e2479193b92a0537467de951109be234cc32878909c223348348f4f118610ec21c9151118221ec463848909022564b798dd12bae551c88192d311a9374646b88c1118e233433d9575292a05c46e88039218a43ac6f294a123d537be99988d69bcb230401c8de5287a37baabac8d7037206f4aba92e09f7b544426f88d330ca1e2427088cd20d23d3c21d91511182231c244848112b24b34b17934f1f7a3c6cb7991a1037206f4c2f92e0a343231cb7988c3292a468446188d3118e4dfc01c804705a6468a8d0cdd102e2235a6e8c8c71d5e617e46b9575851a55d26f7d4a311a9619e04f8efab0cb231c27088cd0cf635f4244847b0902122c26f88d32a222344c329069087210ecc338def0b5a1c0c8f590eb30be233433d870311a616b48f590eb20d253e446392cd1e363f4c82191d30f3a230c7f9903d218a523475792e11ba20b748d0585fa3fe3d648e48f3125c2617c6c88eab1b4e61a4466867b0e0616b48f590eb11a2432446b586991865e0cc0588d69bdf11ec244986511a2230496c83751e6223446f780871f1137be1e291feb0cf2344c3388d111a653e41b891c911ae4b349f28deeb0cf23041b892d8b0cb2564463985b11ad5da6a6c953b2ed23aaac31cf311d556186875871d2192230aa51c67b294245e486694a2b0bf233433d87032935617646686fd0e3247aa6f7cfd31185603e4638467301d35f66be8def12b2231c46b985b88c250626bec4891afa35ec7c4895925e2235ac2cd3311d023ac2c28c8c9110257649695651aca2236288bc8c708ce014488b5853aafe1c0438195b311893dceb3c8f72a31f24f48c7536d9182022c1df814d237d615e46083c52909613e6e18db706d1371e6e38db906d13ec67558fb12a9d6016c0288c6a9a72344a6991cc9d0723446e494d31d05606692f88c716062c2cc0c584d968e514c5b19380ad3f230411a969ea91b36146bf80991f420da2b69c8c90e225b4a6cac8c10ada1ff47cc4e839b9237048e6550faafe502410a91e8ab070c7c149921ca23f0dd404c813324253f3e7e7911f2b062302bcbc4e12ad15a76c1388c6b05f60bc469573187a60a54afa4d9faafe425e46288c1007e521499157bd918602649128dc722dd612646b8461309230749d988c50f12234c4a297bd283155d6a399054af7b612460e97bd0f12234c46088d72b360fe41fb9574af7b612460e93b3118a235c3c182950f12234c1e98461128a5664275959b13361a14bde9245086e425caf993d32bea367c4628461269a5cc402895b89b3f367c704830700a2230cbc188c8af7b235c23094189b3f23149708eaf00920c1c6cf94a32f796126acc878911a613ac3c787910d0a6124460969d3092230446a8f3711ae336c230984911821e2446984eb2b32251426f8d2309a21364bcb878f11aa543c4cd944528be3acca0c843707f20fdc75597311d0606f46ca94a32f795a7646293152ab260cab98c461218e43acba688c89d071a144cd92452be63a0c461978311913a0e1fb83f908c21e2446987832b360f5c8a58e83013e5cc49128e13212210547579495070656b2a87d5990f12234c275878f0f221a1498a98332a1e405c41286ab212d5e5e23088d50d0a1e443c788c114ca5e5cc0f969d262a5232bcbc6850f221e3c4608a652a1e4c54b4e548da02a60cab4ed69d14fa5e0c464569d9e9a497c930938b16062c2cba38b4d2e6e2d245b1912324c649b45bf975124de1e2464488d32b361e0cb4e948d2f2e230cc1296beaf2f5e0c464569d9e9a5cdc577938b24be2c0c58597472e225d5cb4e94372f2e3eb2babcf4d24be2c2cba38b49249a5de4464548d88c2332467c8c652b0a30ac939948d19d233ac21794c92832102420284072eae46cac24c8d708c21e24469894530922314c26985528316136c24984d2e6e3d0cc238a7ab09b612446288d708c21e244698945309a4914a0c584d8f12234c46b9849118a11844a294190f12234c275868511ae425cacd8cf909be348c66d959916fe6134b88984915de519c93088c527162c0c5859747169a2d245b191232ea25614615926324da49bc939984f07ae230c1c797e31992235426c84d1086e00fc38e88c516fe)) (q (ReplayFast.packedGroup 6 0x2334bc2943d27f2526446a5785af0a2304a66983f1186575c46284e1119a544426f9045091211ec24084cf09ae549c33d88c8aa4f233c46688c7304e534c46a870908ce234c2dd942f11964c7497d9527246a3fac7f9880d2e3e05bcb4b5527919e0acc46384672ff95e16a6688cf118e119c4ac95d7118a13844669827091211ec1e282b323fe4c9cbc288c89fc705bc8828ddd2129533646394cd08c2235aa66c4e1119a60fc46195d7118a544426f88d3208a53347a787571fc62354a93943d27f24332a93c4e1119a60fc461951109be234c2dd90451e9e3c6c9669069091211ec4ac844508ae549c8ff93272b122322c1fd83f1182575c462848b09c22334a59885310b63bec6be9503223e3cc489f4d7da87a4fe48bc5503891660fc46094b31df6216c42983c52bae2314244847b09c2233426f88d309ae2564a8888c90e0242b4b3c86c51e62232c7c4820b0422081ca8195d922460d646be8eb923c64c546ff8da523d135f646083c529b23aac6be8da32a99448e460827f050253647578f81297535f67c488c1078a5364755954d006a04e47c0908105020bd289fc8d725ea3aacb7888c6a967235482284e1119a5444464867b2965540e46083c523fe09fca814da5a5fe3abac1fc4e1119a60fc33d88c8b07f138446684df2a22575c4628709091211ecb4e983f09be234c27095d7118a23343848ff921d65444b4e9045091211eca61923511a960fe46a983f287a4332c1fc37529a5366e46388d719b64bd423093e525163aac222804b1b3660fc6648da5260e30cca6e973b183a5b9c89f523590021fe496688c9219a48d4a1e8873215a47fc7538ea31d124c9c472884320bd530e46388d30b5a3fac78d91d51fe6233c83494c2aa0748dc8e591ff1d56381475780312af5481687588c9267e157c76792050d3e434281ed03d11815e16ac484570889435686a88c8ad3b2334c00969d119d5dce6f788c8a98f231c2338ff3298e0bdc82682e11eb1411646384e1119a575c46284df11a61e743cf931510aa21944308481091654444648fe50e025fdc7dd90451186188c8cd90ad1db61a7489c504b91865364755804b1dbd575eaeb88c89b4b3694825556b8f1255aac32c8c708c24f948628d8cabaf115446b95d730ca122424084e1119a137c46997730b5a16ec46088c3118e1184bc28135026636347029502af0b122c27088cd09be234cbb985bb118e16b446095812f0a233c6be848908f61204a8891232de63bf446985bb118616b4460958126ba17042e187892de23aac75b966711aa4d3c6e14efd91a20dd404583c52395448e27088cd09be234cbb985ad14ce3d3492f92610b7629f446188c127c6492c463938b2e8e2d34581969516922d8c891926324da2dfcba8926f11ae575c24593332b023194bc28c1d119e6194993867b1afa12242408c87099e135ca888f311dfa138446684df11a65dcc2dd88c3118e16b4b7888c09dfb618c755954130ce52a477e83d111a2314c59e97bb287a21ec92b971120c2302493a958518224b3466d803f20fe401ca068c2723723ebc89b8e7f2d6608ec36296b718da52b4b9d928325963164aa88c691db24a2c6f296bf256e4ae495d92bf11aa06e4a5152bf90f6233433d8e7f296e31eca99935919c24afc67c90129b1b231c9708eaf02e252526f2c17b04ae0812793c8c128f63c9abb9d7731186235caeb9785119e619499384e1119a19ec6be848908f6120424584df11a6544446384612666379446397731186235caeb9785119e35f4244847b0902122c27088cd09be234ca8887031182363438188c12afe231c23088d30266372c3c48f1b259a00fc83f91bf29b2613c0bb811b023e3c026c6cf3129b2363427088cd11ae5dcc46198650902137c46984cf09ae2564966870311821c04abf803f20fe51ec8284d8d9e361e24468986727ca5da475592e11b1a52826f2d1eb21d6431c8628de5259a4f3c26f88d3259a231c46b846109c2233433d951123d643ac86391e92bae122c46193332f0a233c6be848908f61204c3087890ffa00fcb7898631f56231c230931302ee525ca4a943d032244727d5d4d91d56521c75a94a91fe63eac73c8ef8b0c3231c23090eb218a431c46893e530c2468475753cf91824f3cc0093e530c23d6c75791cb1fe650f404288d51dd256f477a869f29263f049899387219d37964698f1b0f1223447ad95ff1fe637928d0c08b2395379683491d2aee7235cbc288cf30ca1384466848908f6122c26f88d312b2544446384612ee61e2446888c708c2233433d82811b9647ac82090eb11965a14c05817b1b764b848824dcb8e06372c460577391a620448a3583d8c5a5622b08d6111f413c9e7c091bcaa0737ec90e580191a61e248a84e839b823a0aaebd785119e619427088cd1afa120424584df11a62564a8895d7118e600446195030b5a56042e08f269bb723040dc92e11f02551e04594469e4f23044638795119a5bc446b84611e4e235c46083c50502235443c92d32a8e3bec4658eab2222376ca2d4f2791a2235446388d708c21e5433d8f2325a63c9cc1e88cb11fe05ecc0580972a31540e46988090f2a4644834985b11ad600646985bb2b1a41a4c2d88d6a0a33e0489e8dfb225210ec8d54dd1812e4342bc2c8c712b2385a6e5c8d108aa00fca508ec7a5ce) (q (ReplayFast.packedGroup 6 0x3fde33d887922fd3c9e46088c5007e3c9a8ffc27f23fd530e46488792799410e16288cea26b44d4464556d918e09448624d9b8336065c8dd52218266044c08b8115021e488289ac5672269407e126937d1f85443622a910ca06344146cc8f009de7234c2dd915b90223b5a872d0e51312456aa4dc3752395557eaaf88d8a46b021c88d5205919e11ac028918f2b915ce646284552e714bc646a862d10f23a5a7f5c8cd114e19ec7f29808a877236445387952abf557c4d1943aaaa74714a1e95531191580688483f71d555a7633d930d90f24602c21c87730856006c0088d2a6af3b849ab54eb880643e29d2c8c90cf6232431687012b0d3c8e0439236b003229cc005499a87a5262acbc8a72fe6565aaecc8c307be45ba8c6c62d10f24632710c98f0d5242b29aec8cf07a63c2a708d7f31199478e4699069056646c446754cf98de4a0ca9f928b24b23f9c92d90d92edf33c46708d9d2aa244e68078c7eae5b5cb44644ef991a20c7c13f91c4b007498c5aa8b4d2bb649b4a2996212e2249c4a318c1124f2600aa93c84711a9618e22b8440a9c73fcc1eb91d2aba357449064def88c20fd4aeb90f8b04f0fd446b5221a1763e7c9108eaea7ef1a249fb5049a812076c7cd4dfd9bfa51dabc2c8c302720f448a155d7abae23142709511119a137c4699785118616ec464867b263a43ac4639049285e232c240895911ae11840bd9044a9b7231c46b846102f63eb488894f3220a3784a6d50459f5a44146cc93aea093575c46284e12a22233426f88d32f0a230c2dd942f0902122c464867b263a231c87590491b76602c46b50499196026c8cc5785af0a231abbcd77911913746bab9710af0b5e14468951109be575c46284e11ba2234c82484df11a64114aeb88c509c22334bc288d1304e233c6f795111ba250f4a71980111825bc4244848130c6549c7988eb71df2158c4644f319fe620241b455278912122c755986329b247026e8d4e309be1384466978511a2122424088d30b8617046e895271bde50f4a8884df09c22334bc288d12bae2314c1388cf3002234c4608f310266538cb7884890916026489c92132ede2352a93d21d1122234ca9394cf11913cc62708dd109be37bca88978511a22564aeb88c5091212042458f31119a1a144699581287a609c467980111825bc48f1943d2de244e28f1d4a91d563e248f15139ab0252a4755829311ad374626f88d309c223346f7943d2a225e1446895d7118a609c467980111825bc424484810916232c91b8dd11d563ae4a6288d5202e3b6c89c4dd19196095c240848b1e6205d46e84defabae231427088cd2ee62352a71c4e1119a575c46294e3287a23246f788d4a9c7544426f84e1119a5e1446895d7118a609c46798011182122424588d329c6384482495d7118a1384a8894e309be2334bc288d1304e233cc0088c12de24d7498e904511a612042458eab1e6237246de919911921c047f2887b1c42524c85695d90d423c8c46a4e21a626235a824ceb9119a232433d87011fca4124756856321962352708c0bf29514d7627088cd0cf62322a71c4e1119a538c33d88c8a9c7137c469848b09125e1446889592bae231427088cd304e233cac094a92a22600446096f10902133c26b94e3119a16ecac088c12de204cc9ae8dbd21ea550470888d71c424e9475554e39e623aac7c494e329d6235a8f1d4e323c54e969d294e39d7237b4a6288d529c620949864e2191ae11840bb949d292a388470d8de911c54e967558f8929d55e1627088cd09be234cbc293a50b86170496988d4a74b4e94798969d2de2580475a8eab25ea235ab00d7852c025e1443195d7118a138426f88d32a223f944645601a5a623529d2d78510c6575c46284e109be234ca8893a511aa4b4c7f288c8a74b5a7404583c52de2575c46284e12a225e14431931d296a4114244847b0916233426f8eb5274a609c4678f1b0f5e459c767837506b2235413f8eab11ae4c4cc0594930d3e58029d2c48908f60dd4a69569dabae2314a8894b5208a122423d848109c2233426f88d312b22304b4e93a51fd623049d2951109c2575c462978510c62334384931d208a120424588d725e205dc989949324094bc6bc288c109be234c96692f111aa235c2308cc904fe0a0440087f9274a5444270847b0912575c462895910c65a7491a8aed28ce49845328f4d27462d34466870916063d5c62a931d296a2164604848116fe133c26b8f891d5657fc025844d05be6094a4d90bb303e232c5a98ef30e3e2d8453e90312702576cba8971128c63044a0696b3203e0dd48e5943d2931407e462969d18aa2dfc576946724c2498c7a693a3169a49b47a58c3311962d4c5b093812ea2518c93b9007119a3bcc53e88d3203e3e2467c8b03296a321c9d38eaf1d763fd4a1192b12e124374b9d8c5918de4a0ca9f8d9b2ada50f498394d29fd73fac8218f1b29863fcc83488cf1fee523423380512306111416f94c6a5e3544426f84e108f61224aeb88c52f0a2564431969d246a23344698709099e135c7ac91c91e623e2446b846125e24c1c755804b29354e96a8884df09c2575c462978510c6233446993a50c964b4c46a5235919a218c46993a50c963ad496988d4aa4f4b4c46a583f98fa54cabc2d7852bae231446a862d1191533646996671e9d5e16aeb88c509c2) (ReplayFast.packedGroup 6 0x59141288325275a235c37386dd11b20fd40f181e5119255249f68edb02e25e1c82593e50f7e1f04890504b9d5e3e0488f967920965f04ac153ed91ae1184a7993ecabcf55f4bb496baac8b0c94bb48e67275a232c46b86ed275212c446c964511ae12c446c93a91cce4eb446586ed0b864b4c85b88c8ac8b234c1eb9645118216a496990b711915da673388d70dce55f437486ed042e13a4270821b0442234c46c85bb0b8616b43ca94912b36230c96988c1246a5da4af395f2aed33adc46088c311ae11849f297691d6e4fb476d924111915da6bb483f70526560cae89786a7db230c46b84611be63aac825804b026648ea77fc8d50dda3bfc27484e111a623642e085c325a65a3c4644eff91aa235c37386d52afa3bfc46c83f527da16ec2d688c311820944bb688c903c6079419084b1241e5524a8588d708c216ec461825109623f5c24d849d07ea16b446088c9046a5a5c9d688cb0dce1b54abe86ed269e0f44b059051089e41bca3a8ec31f9e511aa85d50b02720efc82594471d7250f46ff94c4aa17235c23085bb118609442588fd7093612742d688c12eda078c0f288c9046a4eb446586e72afa1b74b059051089e41bca3a8ec32286412c3628ecf1be63b6c7fe4fcf8d8a5b5a7ebc3e32289552681188d89bdf11547c493c6adaf50f477453ed91ae236446993ed1182167c46196d71e5a23629f6c8d911a60ca446b8f2d27d93bfe77f8def11ad522e35290ac9dff235477f88d50dda17042e192d32d1e232277fc6ed1dfe23042d485a525a65a3c4644eff8dda234cabe8fc707ae230c2db85b325a65a3c46453ada75a076c11088d703b2075c37686e90daa1b9c1258eff11a64b54230845508853bfe46c85c10b863bfc2d688c10b76230c2e185c11192236446b88d525a621e4b478f9b2416522ca48959b27ca552431380a330961ac48568fd720953bfe4688789305623527ebd0531f014eb646a88d7275a13a44698fd70dce1ba437688c90b8223642e192d30b76230c43c968f1f365244aa486b126654eb69d68fd711b2092c46b84610dce1b54abe86ed25ba2324460859f0b5a16a42d288c311a6235443c92d322fe522c0518eff07ae4ccc7e7950b0d525894774943d2e4d4eb646a8fd711b2566c37693ad09d2234c2e085c325a65a3c46453ad91b255f437692dd11922304b4785a90b4a4b4a7ebc8d70dce1b54abe84e107ea12cc96e88c91182167c7eb88c311a64eb4194834111a215b47bf9179292648f496a8f8ea75b235cabe84e125ba23042cf88c31fae234ca2e824b045e08c423083f522224eb470e975901463852bacd06f2eb161b622d846511c5385646988c3079a47bc70a950a9f1f3e3c02593baa89b23242b3944c9e5b0fd427082cd059e439c796586b91b21e24c155785af0a238ac34d0691b4f115401f9128ab93233c1ef82952b914dfe37586e5241543be9d990ef1189494e77e90b8aedf316463792832a7e4a2cbb79252a33336e48cc583db07a2352c2fd73b2e361dd46195387aa663f068078c7aa34323349be95e09f6b56043738fb4a2433b6c0bd91209f57230c25a80a304ae42448b78dc71d5d6186a959212a79f231498a9186a0a311841fa84469b9719ec38192faa0274ecc462514987f210fa74ac8d1118216b43fe87030ada3a548a454a38b3e16ecbf188c0a57f0ae4b1d534da0ea4d32aa3c8c11f02551c75752b989b24ae2a0ac8c708c25052b35d57d0b3e59ac8f752b987aa3b329ebc04f27ad437e25390dead7f4f247554e7f91b25114aad535d8aba15cc8b35043a0864d72b4dcd851afe566c3c4969b29795ca64698f0d2e513ebe99382eaa0c3390471f93e32b76230a6e1d4d91dc25fbc460501daafe1c0c80e521187ae57c2772cee5162a4984a338aef15da24a458b549991b2233446988a709e15d5e46b84bd11253ca69238f28ac4b075cb1254db896a536abb5d76b119160e6c1c88c6a6174f3498553fd9e7a4ff2910c10b2441407e80f88cc9e7b3cf4bab4dd19e7a3742bfad7f511a560cec1988ccafcb390cbf257bfaf7e23229fcd3f9293146368c688d4a91b1e54acd8789291a2342c12d825118d3c4678888c6a46348c446757f7afee2332777ceef11855f8ebf188d2afdf5fbc46650ef856643babfed7fd119d46c68d888d2af735ee446c4f979f2e2362796cf2d11b157b638e95eca22b4454424545b87fe077ca2d4fff91b23ffc908520b91b245fc4cf9170a1cb4394466500ba0162362791c3311e45447e045911ea7ef1e7c9fb57c191965f04905516da1d645b28afd15f1185547ea8f88cca6ab0b1c9aa4f49afe63d22bf8d7f111995ba63c296e89e773cec63a57a991a6137c15c97a89b07360c6bf93a69dfb36246c293a6ade743ac38e90d09b471e7c99f4df39be637dc906527ba4f6230a6d2c8cd26fa4eaa6ffc6271ee1529e12b94a725f5589646b83f902f2516c10294f31bb2589289fc8c10266020ca234eff9186028c77f4e95ada23a52835d32704fe41ac4685027a2e2235c9229026a04345c446b9245204147fe8ff88d0aa07232431695cb0e2256f277dc9a322f952ce9ea8eb0ac574414818962aad2f41a4b3954c7919a602698a9808ab4b233427495a4a30737046db91949b7b37246de9194a81f092c8758257281e230a79dcc7727123cea742d2f11d09)))) (q (q (ReplayFast.packedGroup 6 0x57743ba924916e65c4466d9706a0db233cbed913320d93b0eba98c871f9e43bc69188d11192233445385bb118e3ce43cf879d304630245bf8b3d16063b945a588c527162bbca338b0b2e8e6134ba89463168e59cc67c84550f2a403c632959b24ce49b47a58c551d862314a0492fb03e6372cabf836911820dd41e294e69d873b0c4678c1d102230ac9399633200e61c496683c523a6230453287572f063d345aa97372bb6600ac38cc65201e30245bf8b3d24ce2c0c7728b4b24da3d2c46388c527162bbca338b0b2e8e6134ba894631d8630746159273200e2d1cb3988cf119258cc67c98712f062d54c3988c71b4e235ca0a92e71b3e4b82c39ca651e9a5cdcbdd9802b0e3302459e926716063b945a5926d1e96231c462938b15de519c5859747309a5d44a318c2b24e6401c5338f4d2e6e5eecb888cdb2e0d61be46388c527162c0c577946716165d1c46497bb16e65cdc5b496e11e8607ac0f781ed14f63c04b15812321213856468900f18aa302425d81f119b22da45b997112e0d51de22a88c708ce0bec17c903928ee4b9c970809b29795d661ef8a7ab0bf5cf4c2f8dfdacfe5ceac01d24f2e223044613985fae7a617cc014d9f81364892ba9c8c91f9e618c4689409119a229c2dd88c71e721e7c3ce9823118a11543ca959b072a13641d1839b09a2235c25d975325f6372c6cf5753918e118422a9415218e06fc0dd91572ea6026c6fe92e09d87115446384672cda3c44b8f4f39a1de2324a0488cd114e16ec46398631e72231498e942f0e0243ac46a88792d1e18b48b98ec3248a235c85693a9086a05eca0a94f3293a40c46ef8eaf2cf2026c8ca4f8fa606235a79cd0ef118e232446688a711aa5a3c7bfd2452f33616c46b5863b0c6231aa23c2b3288e233a86bc8c508aa2324a0488cd2a1e5fbc46083c5007e530484b947b1b9a3c946d890d703d25e62c31c8c9119a229c8779863248a3dfcc318cf91192502446688a721de348c7e78c5511a22cf49338b7f1812235c66d930308c205ecacd87950f3e1e7463298230976403c4628aef16064e2c95f963b28ce3b945858c87057e0acc79c8b4b2e8e3074050926d309a2d1c9f68f4b2ea259cca318c2b24e6401cb83971116e62da4b7081eb2c553dfe46782b308ce58ec46a88c52d1e5fdcb93c79f0f3a4c52b12cc271bff5cecc2fd85f1869618e87c846111ad59ce59e88c916ba495c5aa93fbafd25cda75dd6e11d75608ec1188cca1df077c0f08f8909164c5c46b4fcf9192233445387891f9e233ca2390ef0916123446393fb119a229c2dd8789119e511ca04848b091a2324466967330c6235446297730c5a5344324856328554feebfb88c508aa4fea877c789119a229ca0488c9119a235caad9245118e1184a0c88c511aa5dccbfb922721dd511e83482b91e9d43be2b193149f9f1e2446488cd114e3f3c466848b091a43bc4634fcfaab6491446b845f0566233446393b328322312761d171248a235c2308444a0df33849469844b0130a0417855dbb032233446495db30125cda7ebcb031dca60645a6958f28a62d24a1797369d3f3d0c7a68a7b2de229928fbd1f71d3e476aa85c395259a5fd2822c8c711ae05ec230809b208940fe922903ea41f231c0259824aba3138426f9511119a4c742dd88d2ab07231c9739548af833fcc40891eeae3b0314abe9190afe3230c4098eeea227235c22f83f522254eee15f93baa097412c46687892b262304bf8971d118655543c495931182234c15c88d70f1e566cae5859d0a524cdcb6695912682231ab8ed04b119a5fc43c4959b2e39412e82597f111ae1e24469940530aa231c23090f8a09719ecaaa88c0afe31e24469878f0f2213acacc88cd0cf61c0498a97f11186412cc2388c0a097233433d87010c5a21e42b686909d7744c492488cb1d76597475751c38c52470aa58d4b1119d5e1e06680352a9d5526463910512063f52c0ec66f30395bae46694092dd65fc2b22c8c30b02203438e85bb22d136e66dc8dc523295af69c896bd274d54064648b3d2a01592675687492c91596e46081332cb540ee81d8ebb1e7538a646983d72ee9379e6f38e1f1c52238a9f6c28d06e20d9ab02d62b02e23aba844d08911b1579e969968ead23232c5a991312d214eb6258832127c95da61909170b06f23643c7982aa1134b4c43c920aa007021404991c09ccf011c76f4eff8dce1bb446a8eff11a2399c27484e111a617042e1986a9ccf399c77f88d111aa235c23086e70dda400c844983711a5400e46c887722e2491487c4f2d859e54ea844c8d707ea16ec2d688c311825db40f181e51bdd60de46b83f508c2115415c98369ccf3bfc46895991cce422479688c12006230c2dd967191a60ae4b3850039e5a230477f88d11cce235c1fa95992eda078c0f28dee9e5b399c77f88d12b32235446b957d0b3e16b42d488c311a63cdca228f2d2005399e77f88d111aa23643c78e671e6e517a733ceff11a2236446087892b253bfe46a8eff1cce230c2dd957d2ed25aeaa45c8c910f2189ca4592409ccf399c9d688cb0dce1b5437486ed2bce170cb0292d329224fb4af3960529221e542d688c12c8a094419288d70dce1b5442a88c90c4e6194aa490aca7db232443c8627248242dc35290acaa9359e488f5605aafa579c2d688c1046a5814bb4976d0b76) (ReplayFast.packedGroup 6 0x44447d38e01301549ce93992772cfe30aab14c4b12c5161fec3f8a7b1e86569cb9b97baa7d30c841b893e8b0ff61fc46b4f579e9a3d5a6e7c27f297d61fe464987f1b9e2314c2d88c6b0ff61fc46581df03c23e22c3fd87f1c0a61fc7a68a6528c20f5c1dc80c5066a0ae41d84e05aa2224b4bf45461b0fe3d345338f4314fa2314469987b118e5184381871d1c0a620622a9050afcb1c0c2b688812fc961fead397372f7561f607b8ede9c0b5024a88892d23d535ce2d6974caa7711542225215a42a234282acf81227a0a3482a55018266026409850c3918e05ec8614dcf9b9e540479997bb2e6e3d0c53d8f4d14ca2314463953b1ae63e22a80c4011e665402bcad7831195540687395012f2937ee6fd8e0506d954069769500ad232c2cba356df87725b7abddc8c9167a5eecb88969103b62dfac3dcf431e9a29f42d08a669efb137c7be587985724c62a77c2bf29dd4d8638f9360b0ef12ec46b55c5a752566c24195c4a75f40c49d79104b0eb230c89e9540ad935b244604ff1918242147f857d7afae234a6cfc4e9283d455646b846b22a937f686e8dfcaaef442c20a95769e172d845bb521591b212c41909214ae3720dc41d88e49bfb37f4b8d506d91b2076c83650f391a6229c8795439a0d2408ac31c8d3114e6004c3190f2abef235c6d388c708c2088c87c4da791ae369c06c80d52ab9369e46b88c32c0a369c408959111a536ee6dd8dc906d1369eb028da730de2354469924511ae57dc9d4943909623e6c46c8879119157de7f988d7119e0a54afb88cf07f255748a78d8f1e15369eac888d6ab53103c2098f00acbf0f3c1b7965ead7b577cb5e5603918a06f401e908c9bef55c4b9d4e3d9c7238f2a9bc0c920e63e2413f9196b00741c4b4b57798ada178ab0ac8d11f425854b0d5605843e0864b0288d7118e5de446590f11b5a61ceaae8d8f1f595de646b96052ef2235cb02959130e55de646180d901aa5572c39cc0930e55c8e2af93f6b0e761bc46b968314ca3d3492f926130322d34c3997371692563c57788c11606231c462938b2c0a0fe41fb8ee12e465de4b1094632afa1c749e5821912ae431c1fa8d2319f2498c93692713006234c453953711a2403c62a8c8719b6319466488d50446507ca739069288e37dc4678c1d24ea474c6d48e3d1856401c9de942324fa580cad45873b006235cb4188c111a6229c34296052b3e19243258fbb26062322c01c8d72c0a0fd446c587191a60f1446892cd0f124172be4c8c90cf65f2271ece3b1c7958ce04d969aa9cf119c159963aabbb3d7c1835477856658ea8e3c3d1238d54de46987892a6d42f697394bca8cb3b3c04d95a1119555aeab588d2a2b3230c8ac91611d9e5bca7ffd4392be55816b0288c6a9072364a4189511ffd5d660b781b92a91617ea499152ae7b1e2c916540d8e122324b1f862d0abe45e2b02c22321f2118446b586f918e61bc111960511ad467e46988a72b19581623090f8b017232c0bd903128aa602c6dd96049bbb00f40de91a49bb337646ee919eabb7117caed5029858a40a2aedc2c5087d394e381944ca1af231c02888c702ee11ac780506d91b212cc7ff4ec3919219ec8564f398382199c462580986126022c37d86f11915c1e8e9899d23a961bec37867b11b20fd446b546f88ce51bac37d86f1f1e0fd446b4f8f91b2229c3ca8f8eaed72cf4bb5586f91a6564446b533da67a230a6c9d5ed11954256b1590949bef37dc6c98eaa9d2b2324468878910f63a52924d65d224e492270ac8d11f42534ab8bd52527225c5c9d35475829e022c8df4dd59bbe3754aa456c787a65b1c46752b3acea2cf49278f4d27465eec46492b327fa5b849248ec1274d39c6aa895331db239c289ed13d084e10b4a3a5753abe63d6ab36c455056659b2a4dc8d10116526aa74ceaf25c200e4a744ec79d8e4692c31d0692b914f3e31693ce9fd71e743cf88cd262a3faab01cc33186a0b4418d8fa12c0543beaeb9050a37721e446a507b918255fc380907b23753f3e46688a716fe30242dd88c9167a499c7e788d118aa43bc69198632ea60acc91582b9288e10ec4678c1d18ca321cacd879f0f3a33e48079823118e2c0c4628aef1dca4e2ca338b4b161649b4ba38f4b309a2d1cba8967328c630ac93990071c2a61bcb888cdb2e0d5d4eba984bb11ad5d4eba98c8711923f3c87788d1119a229c4638f390f3e1e74c118c0916fe2cf45818ee5169623149c58aef28ce2c2cba3984d2ea2518c5a396730f2a566c933926d1e963154761906d1fe65d4c6438fcf21de348c46888c9119a229c2dd88c71e721e7c3ce982321ae30245bf8b3d16063b945a588c527162bbca338b0b2e8e6134ba8946319f21e548078c6524ce49b47a58c55259a0f148e988c114ca394ca1b97831e9a2d54b9b95db249e5c44608940d185a49cc803973d2fb6617c61390dd183a5d64a32506da0da231c462938b16062bbca338b0b2e8e115446497bb16e65cdc5b496e12cba3d0c7a681eb03da29ec5328123007e44ec7ea506dae2230446169273200e30245bf8b031dca2d2c46388c527162bbca338b0b2e8e6134ba8946319f2403c6328d23119a229c616906d18122dfc5818ee51696231c462938b15de519c5859747309a5d44a318cf9201e319446688a71a4642f4b9e9477183a309cb9d8c33186a)) (q (ReplayFast.packedGroup 6 0x5d44b0f50a1a142587a9c0d3812ea163065a69452b04f609c93898c115de519c9308b3d16963cccc265827b1822bbca33926124c649b459e8b4ab18363045818ee4b18363049318b3d169649b47a5927117022dfcc269827314e609c5bf8e9f1701629ec53946b11b241e4c65959f16064c6432588d90d0a2c5c9c895df0c9a3f2298cd7471616519c5768d9f11ad632e53e8f433031629e4658b5516c22ddc46388c9314e4924ba398cb057213a41dc8b031616519c57693192611629e53d8f4330313f2646488d51f924e942af98a6a8d7138cb6c8a7b1e86606274fd8191e8629ec74f88a72b253a7e46c97f32db1632e01a82bb2c1941e65338f4d3031609ec1388d317022dfc464907931965fcc37598cd11b2076c4638b0330323a7c7a1946b14fa29ec96e8aed28ce2c2cba3924916ee2d845aa91b10eae429ac13ca671e9a60628d8cb812fe62dfc46c81db23623adcc138f7aa363234c46c81db2362234479190712905632ec6688d903b6234c4638b0330323d0c53e8a7b3196192432584e11d3e5964576946716165d1c9248b7716c22d548d888d11e4641c4a4158cb9e8629ecc6698cb16aa2d845bb92492e8e2c2ca33965915d941e683c8b811192234c45398cd16fe29f453d85bb1022030cc388b0330323d34c3d8a6716aa2d845bb965d2dc24924ba38b0b28ce2bb411a98691702234c4538fd30ba65dcc46a50799e866062c34d86920f24fe446a53a39e86497ac65cf431e9a29f4af68a66a6330ccc98c58cf969a2d24ac7587b91a619bc3808f431e9a61ec53e8a670e3a3c3c40886490c963eecb5c90cea3635cd43fe8ed12cce46c2c60d8c116fe3d2cc6798cab17b29f47a19818b19f2c0c77258c1b182519c93098cf317a6304a33926124c62cf45a5926d24e261349d188c704a24352c67ca7b1e864e8cc638b4d24e22cf4c2658cd91962d4c8988f0ab18b04cc957c08b020d4926b708d832bbe492286ac8cf2b4e0acc86a58bdb182519c930926317023d2c9368b3d1695630646782b3118e2bbc46798c12766234457698bd24be49849578e1730326312c65d26324da2cf45a558c9a4c2631e9318b4d24d963169318b4d24da49c4a299381317e4aac5a95381969a2d849c058c3918629f49f1924ab18362f492f926124c62e047a5926d167a2d2ac5fd55d11ad62f67a18a7b0186231c12890d5919e3d0c53d88c700a20f7c86a904ca55f4abc92f926124c660645a6926d24e22cf4c2652af9e864abc53d50bf96a6232c931926b24da44c459f8b4aa47312ec46b503d918602646e3916ea88b382c70382e8b067235caeb98330f12234c15c98b9118d60ceaeb87893066511446295592b262302c19c8c510ca217c3c488d30f221e3cc1988c3207a48e2c19d823119140f646680c52afa40f2a22c8c510ca1e24a2295931182555446a54458f125114462886510be1e443c788cd262a60cc46094052afa53444645709a4a25c22893cc1d184e3bda707c8c72a8e376c12b804720355c26b848e0e9f27234c7c88f9320b13fd6a928ff5224e42fa87fc8d307ae43fa87ec5ad21fa234a766c4651d99567695e959cb0f30edcc3c58bba1d6092c98e5277918e092c0ed9276b1731184b1d4ffd91b21e0c448900aaaaf4914aab958a9cfb39f47438ffc9f8f234c1e98fc6b16f31949ce57b7918a0a0422a97b6a30f010401f9186b16b45ec4be915cad975b2c46c4fc198aa234495e8fc0a6274c4c46b58b3a48a43e2b6ac8c90ad65b52c58cce919d620fca6496bd118a62be9c588c69def5f6c77b973ab15b4ea42589180aa83230c04c8dc72a8162ae46395ad29295456a8a959b11b147feac085ad1f855aae381856d2d554ade84995d707ea1262b5ad73b2d6a59fc95b55438772550ab09d61323fd62a6463805108d6430ac53ceb10c5a21e49698e96ab8f235c14895c6a03b23643cd955e9f633aac01b8fb0a45b1a249164ef5a87a021c6d58ef5119240744605243812a0d9aa91ccc9199a548cbf99242b14b0e2c1c495acb1470ae426f844ab1435124ae6589f9b1236146c084611b1954c646685ad2a616046aab9810b13b23042d692fca92323347f5919b2921626e46b955d27e562664488fdb22f94f7627493dca4ef231c46588d708c249dac4bcf5309da3f9a6cfc2b91b3d54365498a912a4a5434ab84fa3919a3e8c122917109de3f129a5c45708aa23544628711269551467219450afb3169cbec589591b223243398e2123015386463805129c142ae4648711215539ee73d919cb12723643c19560a0df36748374dc99b9237048e25077919612cc83b589184b63b32c47ceab229e00ccaa75377a48a4ddac46c8cd09d24de2835d06b11a9622e01f845507720ae489458899e661c4446450d59e9a29947a1950114f53fee4698ffb23614286c269750abfb57f4850537b89d256648a856cd8dba1b7c36b856d0e06236443d90210f1e1e443c4959b2ce25b3497e937b21a95d66bac88c6ad9323042d696c8b10f4ea47ad5885919221fc9e24fb39196235c1fa9276a127424c4ac8fb2b107539c4ac8e169f2b4bb47ca51e38572478aa30c81128b14d763cf935c9c0b1184aae82930845569ead388d6af775d644634ddd9bba23127f1c8c71fc6232a79acf3500b15cdeac888d2ab4f0acc22f8da7044610fa93bc8c711ae) (q (ReplayFast.packedGroup 6 0x41d487597ef11a216b4c918df911aa485483a90eb20360a04970827f0e06510c7d69471324a232c9dd871d1d56230c042911b215a42ac110950f29264f1c16d9152b24f0f44b055925ac0a3b84c925701a7765c0475559258bda230aa3ed47d1d85648e46392e7203537e638191cd1daa421c904516da2da012c4634e7791a239dc6fc5921919219bc3629216a91f232446695811dae031446087fd0ada5fbc79b8703291e1fd2c2fc8c911023ba4860985f240d647e92792b518125b9c92990d2b23b0cd4aeb91f2aacb1e3c43b9564b237208c46a5919a7462c0c585591794f6230453288c7322a50dc9c598d12e4a2c0c7a8591591822994a1b924ab2275b9cb2e96e12c69599675d9664a9cb5394a05506f96ba635ac6eccdb24e66374636900f20dd6446636906fa4fe31fca9f955120dd643e25684a511c56436ba794ceb2174e74738567396fe231c462938b1e665c94b3998d6b2130cb4a8a88d2a39b472496c91cd118250f49de870323d9579eaf388d8a33337148cc5907a0d24b341c991d4b20b633459f984caed73044bb557798e065de2729ce531191640ea1e85d321e9415682a88d6a42b421c44088792429640637186e1232163fe791972b1d5563f601f83c9047a041ac7dc8a731955dfe46183d72efd63e646388cb241e606ac7bcf572e424ad460e88cf2dce54348694d759aea4bb491e58f5a56a4924bc658f398264372c78d35711855676ace8fc0b1df316c60496e6b1db05dcb16c3232c5963aebf984df232163a62228959088556de38e95b6aa534914a9490f8b1cf11acc6a51df919a030c8ef5301a6022362995c8d326565012771c4df1dc56396674883d19d5628e22a98a2ad6f5adc89988ceb1c75f7cb3f96aea99f336ca6798dcb1c35af4b9056b3af565accb3fd67f184d637e92792b4a33f234c2dd919eaaf35e1c75555cfaea2591ab58d04521e13666a0b8d992b854a5eab792971095583631688d49dc74b548114e67918604d47335289a51245c4a049332a6b70f7c19a831d06660ce446c88d1058a119c464935b1196028c77188c52c1a4afc33d97f32d61583623388cd09d251da771c257058a01449d988cd1dc60374274937d28123f1409888d52c1a03bcae7535b91920c74468833511b219cc9ad833511b223243398467058a0ce4b5884eb257d4d6e46293b3119a4d6c46a95792aaa3c34bc388c0ad63235c981985a9e9b3d34b588b031ead637662988d119b659f2c6dc6c51dd1635e59e98d711916366a2491dab1af58c4b88913116aa5c82adad4a12f65383670695b52359617eabf985eb1ab231c02882512175634e4618a7b286e3d42c68d74727fe3d0a86ac3d305625dd2bb9d72127fe493aa4fc8c304ae527a8f8d1f111a5375eb9c8dd729814276abf937121393f4e467914f2b9156c646782952b6161a6970837906fe56b2c0dc8cb25da606ac3dc46129d55966463930729295386463825129c15cfe25882952e7d404e70b9012a0ef077c83b5403a8062312a41cef528a55d2e6648c5511a25eacb73927f1f8254fc63791392a665544ba5506d91b21384836559faaa23f04acf4f7b9eae5c82c48c3e33121429e7689150a3635b9c77352dd89be544476b56299fe62024b144f1580a23c527e4cfc9118d4c269838fc9a20a3e7c0b880471f414c6646988090f2e4642acfcd9d2a66548ab69c8c90ada2204b6958cb919a16ec820507988c248eaa35cb5d2fd93a7e9d484b32d39428633d95d72fe64222bb0cc092f565acc85c8c271dfa597460894ffae4a53fa6d8cdb12ec13d0e7a196b116065ebac57cf552e4a62bc5765267a4ce4282c53d2571dea49b4c6698a6b19f495c77a926d28a6629a925d3a324955ace62096b2a067310481956af98825aba939cc3f20655616ac29272ad2b56146165463a8c649cabb5d463185958865ba9620ae232dd4b884ee59dca2d2a702cee51699498e7729262a4c349845a54ef5a4c22d3292bd26124c559d6b3a9256a49f59d49274f55acea2d227a6cf4d1ea9497e7a6925e9e873d0c7aa4da99b523bd26bdcd7b1c09602ec0588c69e7b3cf4bb55557914e555ac4cd89911b13e567ca88d8a81b38b4a0658c792a6408ac0ed81d1199522e4c7948aaa175fcca855649acce5922b35c5ad2cd53f5e7eb88cca7034e044665269a4d2232293bd27711954f7616293dca6f75fcc9bd55438562550a7becf7d11b135ce6b988cca6bb16d49ae5461a8c2234ac3cc31d30f1519604c9464b087610c46c56338f2a58ca83dc70320f53fde7fb88d8b0e30ee4c3858379c6a60da7dad4091f695bae0ed96eaaf0f0ad4bc354a3aafa528ab4ed69d11b148d61919234ad371e54b4d4e6da75239b2aa2d545118140b681688c2ac3b587446c522d8f2248b2c4fd89f118d424e84988d8ae0f5c1c46954519c765142c0ccb7f1e9a497c9309819318e587cba89695319d4fee06896051022234ab6cc4df2db14f7e60498269faf229c5bf8b031dca3d34c0c98c72c3e5d44c6796950b763f5a9c0c5a929a15fa6922934111ad4f3e4628701279d3f5e5818ee53032631c5bf8fd7314d5a5658188c7118629f49f19694a17f2dfc5818ee511962d4c85f97e92c3e60649c055a7ac0a569c9ef58c196063b9479998c716fe587cba898c127f6633a715c3d71c55428693690a0b14f) (ReplayFast.packedGroup 6 0x52c2879c4b130c93f467e890f308aa3dfc6fd88d69eff41a47bf8e02a1e743cc7e893112fe6229c46c988111ad4c46a8a87fd0b5a4c448ea8e03073e0ae49bb50f3a0ea43cc38e88cb21d63eb446b50f3a1e616b47e887fd1cae15b4875870320ea61f4b648e451e5614f48768f290e0649a446a50f3a1e65fcc45388d93102235a879d0eb20ea43cc38e88cb1f5a235a72bce571caa5de2879c8c308aa1c0c7e8856d21be1ff4875907521e641a4175909107ae5a9cb7d87e13006236483588d7288642d2848c8c31fa216b484890f308aa37ec46b509191b2618c46b580389be600ab72c0992dca42448b74dfba0d21184aff50f3a1e6235a848d52b1b2943ce7e887fd118616b4a71845521d641d423090f32d4e5becc5f9140a1e71ff446185ad29c643ccb8388d9118643ac83a901b09625ef40dc92e121220a346fd809f2e924724b7e50df807e491cb6451c9a8863e227e8c8d11fa20c8446c88a721d641d4aec5205919e0a5490255d991ae0c8446c990906464c0ca218f8930b53f464688fd1076a5764bf988a708aa236482888d6abb33f4446883c5078624d41de95d925ce06e40de93bd0b5a1c0c8e488d921be3944b4b84d709c2582cbf78e15239a195ca1e8e551f323ca42f39298ad2f1c0c2d68fd1277a576446883bd0786472486f88d92d2e0fd446b50df837606fc46c90df11a24b9c0dc81bd21d641d4b8391d31e3a3fcc2f688cb06da40f49708e011d9a135cad6960b11aa3ee470a4ecd837606fc46c90df11a24b9c0dc81bd1d9a2354ad6960b1c2a3ee67dc943d31b547267e888d12bb24b9c9de85ad21d641d48e488cb0e3a230cb4988d720d21184ad88f011e3650643ca95a91ee15a4e8e488cb0e3a230c7e888d107860ef4aec93bd0b5a5c1ca71969311ad3dc620a921c9dab41a4c5c5693837206f4b498f5aa39343ac83a8fad11ad5eb66e18765186a3074bd64f1dae0e474c7f985ed1e3961f6074987cad9721f48554dc38ebe1d848e955d9a1d641d480d88d69b7f36fcaec4fd19fa25fcc45388d93102235ac91c8cb013659e4bcccdb924253f464688fd104fe5e64c9188d711b2395472290eb20ea510c7d684b107ea232c38e88c31e5614f48768f290cae54c46e184e127765b2a7e8c8d11fa24b9cbcc88d911aa648c72a8e450e0641d48e48ed5210e127424d8f712412189c46b8455037206f487584611f5a232c38e934911863b046c690cf29e251c29cbc8cb096a460abccc8d721d641d446a887932463914bcc92951caa3eb4465871d0d423cac29e90ed21563ca2bccd79911ad3be6993983caf33575cc404fd1a1d641d480d88d6b247648c2d687031fa250f4bcc8e4f1df24e5c84391792926193c8968e749df343ac83a901b11ad5e667e8943d2f32236446885ad0e065fbc77c92e7272e421c1a5917929262354aa98db7225a3e2a6dbd43d21d641d46db4ef9a1d641d480d88d69fa35e6446c992311a246ec7e881bd03724b9cb0d8ef911aa649472792950d42232c87590751f5a235ac92d7ef11ae43ac83a94431f5a649446597010d420884a948ff69fa343ac83a901b11ad4a5646c8ff722e61e7c9694e75a87a3a248f68f8b0ff2395c2f38e75252a3f426c9c8cf052a0f7c9025799af32648c46890751b2606f40dc92e7272e512cb02943d2c3659e4c3088d7037206f422a90eb1f5a51c4465899d2c8a5194c4096dd09ae582ab02ce4f11a2421c97381b9037a115474485ad0e063dc4a49864f2c0a5e8aa25c8d12f3223546c9939725ce06e40de85ad21d61c0c83a97ef30de4eeca25943d2c363be487397012886235aa25d08708aa43ac83a944b1cae179cb3b8edf1d8254ac97057a391a2586cb3c97a29b2743ac83a901b11ad5e66c918e8911a216b43819799272e421c6c98e4f2f2a50f47b894930c9e5812bcacd930db62344bcc9397093612740dc81bd21d641d4b0d979511ad581689691ed1f161fe472b85e71cea59dc94acf2b1d8214f497092951b7e185a896c0f929815e567d69795219d5e8ec3087031ee23e2ca49864f223e5e8c46192130bda51926c9c8d12f324e5c84388d508aa16b4875870320ea5fbc6c9943d1b6e512a6c9c8d12f324e5c24d849d037206f487590752c36235c7d68d93219d36de72b85e72cee230c76092e11b6e36fc89696051dbd512e7b88f8b292618b4a2558618bce618404c88c2a72f234497399231d1216b4875870320ea472c8e49397287a0a048f68f8b25c21fe472b85e71cea54ac6db88c3225a3b7c30b96050c3a5fbc9508e4f1e555e6687590752036235ab08cddd2c21648ec9185ad2f321c0c4688da725ce06f40dc88d52dae421c22a992320ea42b43138df91c9e53c4a3888d69bf31c0c4688da725ce16b46fc88d505025b5c84390ad29260d2c970827f324641d4bf7986f2776439c9899700af3323647c7922b2f3151c62d690eb08c23eb41fa88cb0e3a230cad89629228d369e87590752036235a90ad12731b9433e46197bd07c60f44ad65923a0ea16b4c918e4f11ae2344875870320363eb497388cb1bf21c7414088c311aa4b84b6b95b12c6e421c7f983d707c60f44b0588d91cf33ba4856855f1cf2433ac91d07521d65fbc46b901b0b5a2344c918df904fe0a0497092152b52369ca21846127763c04755841524855b5eb6b91caa42b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4ad46fe4ea7a20e235a715ce2b118536fe15c97a6a0130f4c16290089db741d476d91b2a09b5e3cc6b4eed9e463e2285dd6b518b162de58598d0af5b5a9cb9451b5a36a5ca2837cb5520dd3f567aa93ff2e493b467a68b5511965c5c728543994f63d0c461943729fa491e9d19483248e4e2c4628aed1eaa50e2857d349215d5e6646a88810e7246128e1d1c325694e5e25a88d10642026c1ba93971d065e62954d2a9112d640633b88d30cf2599cc80533fa48e44c4bf65247ae4a491ab72d07521d63f4433788cb1f5a235a728cb5d24913ac64658e892d861b3a857d0af1d6139deb9d9032a5fb55f4c3791e89caf4ad4ba558339822494a9e2cb3d168e5ec46088c270e065134b9d93c510fa5b6ab32d0b92cc9491e5aa8b5d23865882924d6312492635a7bfcb551efe232a7e5d7252f61494e6049252ad9b3044b7d576196aa232c60496472ec25acc9c898d718215c5eb9297171ea9494e929962527225c82929cc09184e5894b9d92532e41510e4658fad11ad43f64688c332a3658d4168960b1eb141beb92906eb23b5c94bc757759b7a3abab65c8e526c25b2a841d0dd2d6945be5ae972122dd568e76095a2a2df3154c6b8c112df65894bb7559f99925ebc60e88cf18aa234459e978f31ae3044b7d927f2a7e63dcb90962518b231bc89c959eaa57230c04c952b22dd3f467e8871d119643ac83a8fad11ad5beeb4a96b29eff2cf49a18f7e9fa33f44469907521d6230c1eb96fb0572420c46296a72efa235abd3d7a711a55df6aae985aa1073f4446190831fa2230cbbe97751fa2230c875870320ea4e04c8e90fd23d2235443c94431c6a5032a21c8d305724c5475c983711a238a48a5944311ad420e38188d92f52234446a856d21955df646982b92efa420c27480dd076a5b3446857759fa2234c15c88c32fe62354bba87030ada432abbac8d12f4f0c74bd351b591a60ae41eb96f101b646d4bba8fcb248e23449de9336a9cb4a2ca7250fd91a60ae446183d72afa1694bba88d111aa412caf3591d91a60ae41eb87032f52575cc8e96d911a243f49de88d50ada60cc43d8e5725fa47a43168e770d361954a9495fca8732d545ae88cb2fda588492491c3967a5c827e8cfd10e3a232c87590751f5a235a7bfd8d7249258c27e8cfd11efe23648e184e12872235a7e8d1c31fa23dfc46c97f32872235abb7c8d118aa5dba7e8cb7f1186470c58192631fa22bb453e8f431c0a49b47bf8d2511b233e47289069118a16b487590752fde192466496e50eca1d7c99f8c09183a30d43f08ed129e21f647a58c8711a231547ea8c6524f2403cac790072ea249f4bd6953f18da31fcaa88d9d2a4654ccc5b973b184e3044bd8982511ad4cfe7e888c5238616b446a86490e0641d4b33855f267e42ec34f8ee8a177230c465982511ad5b9646185ad0e06233cb72846707be234485d8eed2ffa63a482683211f420b7c17080991b7e47127bfcf7f21d641d438e88cb1f5a235a7bfcf7f1186470c72890691fa22314875907511ae609423095c92036232cc0f87630e321c7c75386db21f63eec92088d4a1f711842d688a720d223149819341088a50b422b90fb11aa19b4a014ea79d4e23527bfd1c32bae50e446b50fb90021fe487d51c3a1d641d48e1871d11963eb446b51c3a3863dfc4688fd1118a41d446a88d9114e16b475388790c5a230c875870311ae57dcc1292f508c2510c80d8edf11963c04c0f90bb1b4250ec80b8fa11ffe0884c43951531da61b4759916d267e579ac43c8d9310e3eec7598fbd1d55621ec36988722e53ffe23088d910f2229ca9490f92d1e3ffc20a951524393a9e46c88790c5a229c2d690eb0e0653447f592952bce3a9c823855f267e39b6736869a9f7b3ef488d586d9fe60f5ca7b51c3a1d641d48e1871d11963eb446b577b86420fd497a8f94a34707348d1544d8e062cf4a268b472d6e5ec4bbd51c3a3865fcc88388d6a38733242d68b0324c63f445768a7d1e86381493688c319f23dfc468900f18aa231487590751812470ca71986d09be575c2708c872e0e474c6928b7f29a23194a658ea91e963f5472d98cd2f6230d4ba895851822401cb4a96b324fa31b4a9f8c7f2aa23674a919533316e5cecbed9205184d61b688388d6a5bf0ae41da92de9e73302453e88c315da2314b9d8dff186630d4a8692b106221dd4b5e52058ece30727eacb3d168d470e7e888c511aa33242d68b0315da29f47a18e0511863dfc83a88010ff2470c27097ef29a219247ea9205160638142708b7f2bae349426f8c8709ae133c3fc88010b5a3fcc1ef98eb119e3074a788f3911ad481646b84e116fe575c69284df190e135c26788d1064243ac83a84b1240a406c983986d20ea20243b38c1d1e7161b6c7594f11e72537460e4fd59186232cc1288d6a387441c46b4f3998ca1c7c38c8c091606498c9368f4b19f22344190900f18aa43ac258982508c2406cc668f01303e42ec9839751243a518cb238cdb081a401c674927d2a7e4a2ca058cf119c23674aa88c7f18da5eac85c971b1e72470aa65d49f09ae133c461832129960dcc1b793071f3e3f54c36816f02823eaa6e1cc0914fa3d0c46196b32f563044a868f552f61441e1fa91069cb7396c6e18e99254a3caa7bfcfd1118a15b438190cb11a952c615b92ecadcb233c46183df2dca) (ReplayFast.packedGroup 6 0x30446138c651c9a40cc63691b123cb332446a92f31c725be48f2587fa0de61fcbd7933314f5390e93e9290ac9f0ee4b274edf918629f476f556387ae558a71dc7011c76390cbe953d199d233aca97938d1e8e508c41f883d27a20dd429a96c72cf648928f2d1e529c96116023901aa52354fc60e8c5519b631947ff8c1118da309c63f8e712aa24e746ce973b19c24bcc71c92912df261126e5caef18aa299c7ab900f183a3194b1895851ffe401c636927d18fe39c49ce8e4d256a2cf4b9054bd81360dd4a5e55b984ae56e46e5564fac9e234a824d0491d4651f29dbc60528f236e2afdc1231eb55236b2d811b29195ece9be9332a253231489497b2a9af535c8fd517180964df27e4d2e723d643ac7e45769b2125da276fd50d24a9470e5338f4d1eae5c94bd888c1119644c45a988c314fa4f8c8e197dd224d365e46180471b2e3b7a96bc79125ad485660992149c9b304c6138ef6b02b1bf4c0a58dd863a0f5c7ad5521ab825482ad1d5a31d5d548660e8c6524ea591c8038c112a426372763c8d1118a00fc763516f918a46940df88c12dea4c8c84b809b28820e641b44fd7ae766372959d2b31e79361e6be961aa8a32daca288b689b1336246c396349c7338e471d96b6a367390472196b6a5e735fc6c09634a567577c959587791ae23648b99303275253ca910d07511823ef4910987725e623148d988d708c24fb28d9c8d90e0219ec45394a71f5a235ac12c8d9114e0ae4c1252f3a9ce235c460987725e64f1a7ffcc092d994bce83a9221118261dc71588cf0a6e3ef446c88a7057216ecc128fbb1d6e235c46098771f7a236445398250f1223441db907525e6488433d84611f5a40e487592e523123ffca0e582591b221e433d9020b0ef234c7de88d90cf648844539877118a1c04a5390751f5a235ac3bd4e711ae3ef44678dbb18aa3074c3b8b552716234c46c867b2442229c6918a6724be230483a817b08c260942dd85351606570c7d691b316162dfc7eb98bb037a605c57796f929063d5cba8972520de56148038cdb19f24e2c6438cc9167a30248b75825a0ea6094461587791a63ef446c867b2442229cc3b887920ea50ec46b8e4d229a11ac9228e0322e22344a8a95fa9c9b48847de88d911a6229c46b867b10f241d44678c1d08c2393438e85bb0a6a14dc9a692951606570cc12888f0d66632c53d902d0e0a4edc9fd4e4d91ae41d4c1288c2a4433ef446088cb2442393476d926511ae231483a846b20860b149d9843f11a24ba4c2a9008a4cb235c7de8edb119e488472688cb1182118497493eda1f26154a0252e991b2231429b870110f219ec45397930c923eeca239020a7e34b4c7fe53c788aa0ae4a029855278d3b6e72688d708c24afa726c8cb24421c747de88d910f219ec46988a711ae3934a738eda9c9b231438097931c9a192494a8fbb2752408498195e720d23ad47a793f1119d3b6e7de88cb11b2235c910871d0cf6233c60e85350a6e2c0c76d922111963ef44698dbb11a2236433d88a7118216ec38e92e511ae2304c5c910930ea56ca76dca7b08c24d3476d93fb99f2299c92f8b0b302e236443c867b11a6229c94a888f11124ea46dd8c5511a223042dd871d25ca336c46b943b190e44c4691803f2a5262e48848f8922e20afcb168eb51ed21e7466493fb1b5a4ca45bf92e931964fb45778c090e0a4dacb6d8f5524c961d60438f88a4434884c3a88c111864d6caa15875919661d47de88d3118a1c0446c88d7287621e433d88c120ea36ec9b188d0b0eb539c91058c391b219ec80e9088a443230491088c331860314a02520da41a0d74c3a58c3a4423ef446c867b3186234418e88c307ae230406283b705720ec2c61d5293085488691098c31f7a232c4698dbb11a237bc46158c39f7a236446b8dbb11a2230446198c3118a4fe4b78910925ea58b475594d9295148867de88cb11b2234c46b943b1b76234446088790cf641d4462870126c7118446c88a7118654a4b78910925ea45c4af9962d1d5653643ce879f27ca027c98a936324424064bc08ede9bdf3ef446c88a711ae1184a1d88790cf6230401f83c52a525bc488492f52be637bcb1694d91b5644fc9f2957b1b19630e7de88d911a6229c6dd88d1201e31546438a6724be2304c6198171dea633446193e314fa4e2cbb6924116fe6064bd897512b0a401c67c8c1d14ce497c46098c3302e3bd4c668b7f2ea25f0c9c58c55119e230c9f18a7d119644c46918c0918225b3459e88d719b6621cbb751c3a386304a6ddc8d911a619eca949842b02f605c7a655d5abaa4e9a76dcedb1195613ec278dbb242539a67349206a25344a49704defb17e37ba76dd6f9284606f476d8f5ca76f33a4675952f284620f49db576f9992315495a962518b25dbcba58ce919d64e34ba24f5d8d823d7272dc8cf11ae5cfc8aa8fd2a8eb51d4460530ba29a2d4aa65c8811866532c169930a9d5320fc75d54cba172361488dcc332ae20b542b586c130bd411e34f869aa1c35c945818f50a31f233c7f9918f21c156deadb88c29f7b441c46b516d88c261b61fa98a2a17b3f545ae504fa09e500aafdd0392bf642f2c43cb532e422c0c7a84fff83323d9a726ce4f1c9a1beab37d66f2e75368646985c1263157de92f974716062c2a920d72516063d4287dc2cf25e548ee8c9923a9bfb)) (q (ReplayFast.packedGroup 6 0x5a1e46584bb02f6095c05190ab27ca50d4b6180472d0e527a6dfcdbf11a547b6c8a88d3063a23048f683b52cd547b6532925f2d4e2c0c58598171dea23048f68aed14fa3d5cb8b958f24ae49b45bf975124de4c5c33d88c3322a234c18e83d711ae58dc80788d50c5a21e46648c890e06319498e8cf923de157c34d86c10d461a7c7a397b1214a3154bd48d2319b664428f7d3170cf6230446196a7296a4e04c8a88d3063a0f5c46b963711aa21e423094c725a63ae4af983b523de035c06d914b317e05dc9d751edad4e230498b867b11866454469831d11ae235438191ed076a59aa8f6c8c12702234c18e83d72c6e21e423094b523d23f24c328657244a57cc92292d32282157c0ce91ed20364ef408c91eead4f235c230991511a62314b5397f3257d5a9e46288d5322a234c46b931711825a9cc8a88d311820c748da83b52cd55a9e46896a70b521694969916d1e6e39fab53d31711aa21e4c8a88d311860f5c46b867b11821c0c8f5989f21d60ae4b53985b2efa49141fc8337013e035caf99541225546d6461991511a60c741eb88d72c6e231498b88d510f2118433d88c10e0647ac87598652be6491422a9140a8bb0c741eb846102f65174051965924495ca6b94804b236938a68f590eb11a60ae4714811d2885394692f8b0b302e3d447ea8e50b01f0c741e9980f2f765c7a98bd91511a6236426f88d705724c5ac8ac8c1322a19ec46b88a72b6a16b47f593030e063fe4875846123763a54ada9915114e19ec7f288c10b5a3fac3818ff911aa21e4af391730d5a368a8ddc8cb097605ec9d78dbd2306648c8dd90ab11a93a56c8a88d72bae441ac8ad9152fe6235c88388d8b22b235c46c83f51a4a56d446085ad14ca497c5bf8c65322a235c74a88d91182396ca8288d707ea12c4ada84610b5a299492f92570e062dfcbf791eb1fca2c0c32490eb19f22c2cc0b8ef524da441c26b84cf09be321c85388d118aa4bd4c7c91312f0629f4b0485ad0e0647ac46b8e5b2fde19247f2910709be429c46892f531f21c7cc2e96e521d654141fa84b108c2444cc4f985b218a3f2487990692c525354a7191f70ff22004b6588d4ac132bb47ab97172b1e5d44937960911aa3324bb1900f11ae23642588d2508c2336c6328d83008e40c4b208f9f32224c1c674840d24395d8ebb188d711b223449d6900f18aa321c6928a6518ca3abca928c0928c6401c93e929130d258c2c8ac8c314f650dcbc1991516063d444658b55302e45347ea98cf248e233c5ae92492b0a41dca0486770cf23df4c178c8711a23154604900f200e2354664927d19f24a4283bc8d707ea232c8a688cf096211840bd94f330961c0cbf78fe5294e19247d6980b208a41dc9d792ed03c23b8c6c890a7262e11e49cb4e95a81219bc99957639b0a05c49d75869967a59d2b04c8d707ea1184b04805107be61a2adac8d708c2230438188c508aa56d4453867b1ff243ac8639763118a2304ada88d708c219ec3818ff921d6431c86296c118ca2dfc532925f24ae2bbc7a68ef524da30247a5938b16063d5cb92958f2ea2518c2d68e9530c63154803927d114e321cc5498a31a46235467c8cc92ce64a42bb1c8c32f06232c25d817b1f9e5bcc818910b0142411475783f92aba381c7058f892ec53a5646288c12b6a19ec3818ff921d6235c23090c5218e229c22a83d71d2a0ae446a88792aae234418e9753248a4502aabd557088962a646b88c5118256d4230867b0e063fe487590c7114e16b414a82b300a20f7cc54830711963d7c820952b2f7a3654aec88d0b147235c22a90eeab6b235c46c95b52fe6441aadac8c1118a2364ada88cf11ae0fd423098a3190e34945bf8a6524be495c5778f4d1dea49b46048f4b271616b463297d3281219dc33c866f266650e446194fd28c660bc83788d118aa403c803927d11aa332467c9290afa7236446088c511ae0fd423085ad0e0647ac87597d311b2235ca3988d5118a23042d6870311ae118446c84551bf62dfc532925f24ae2bbc7a68ef524da30247a5938b16063d5cb92958f2ea2518cbf795b5119e54141fa98a309625e0cc2e8cc9211623443fe8d950ada627476b90df29c65b447248f29100e55d46e385331d7a4a6abe9c8c32f06232c7d9984b25da0afca9d508b91ae11848f590eb218e4314b608c1d2c8e233c64388d91a4a4e2c5bf96412c52304476b98e32cfe33e4948509f8e76427aadac8d707ea385aa39c8cb309663e274ac8cb0976637474a511391ae0fd4258846122260a548a6960911965e0c6b988c321d60f7c72d90c52a0a51ca86fc8c51102437cada50998b5a531c98a87571db963e646580a331f1590659e904ca1e70c84b1b90f2b0d30acc25896ff205d41c6755907102c248f2aead3912bbe5752965cc6525955526bdd9549037a61a29aac3d326aa5902c34d86921315dc6b9d9622a5974b2c9398c6cacff3194940927d18da403c62996cca4e749ccb3f90329c4b3894104820d2ee1590ea9798e511c96446ac28fff200e6442715c8d911a60cd44618e2b04ae028c1eb96430096422ca3f80ed1f2a48dc971587f918a4e2c577987ea3cb3ffc6328c6d2502336c46b8cc92a7e5d048f2973aacfb332460e8c6518223ffc6138c6d2cfa4a04b9d953f23c9418666488d518ca54948308f472ae23f5a8d8ccc92a7e) (q (ReplayFast.packedGroup 6 0x307485f9585200e49f4a9f88d52b62234c8988b531a4a33e4a919533273a393495a920714ce16b4a89974d0e3e3024a26988527895cfe258973f29ba5964755521591aa2dfc46c986d1196574453e93a32a222c0c58598d11dea6334ba8866f09be42fc643913116a6235c3808d25262e4ecc60e8cdb242a314c59e92691c765b545a38a672d6e5ec490392791ffe4ad48038c13224e33e4ba05215b0da4ecc60e88d511b2137ca8888cb0c5a332498b95d111862dfc53e93a316062c2cc688ef5319a5d4433790bf190e44c45a987011a4a319459e92691c765b54c908b4714ce5adc88f97b1240e49e47a397c3256a33e4bef9214acb311840bb9658ae5b485cb9686a3262a62d2c7fc8cb2de263fa849c8d925da3aac8498175210e081436290aca63b4c742b190472445481e46193e314fa60c4bb955d18cde5742c70d8e12569574638e95d0b0db236446b846107ea43e446c88d708c22314c3692071dce115498b803f2dea321c9ef83f515de519c6928b7f18ca135c267984f11a23154807832125ea2cf49308cc92c1633e4c41985b183a0afcb9592ed14f659447a1849b309a54e4ba89279200e49f4a9f8c092c8e5eac6368c7f2aa23674a919533273a5cec6138c11160661fab05c8c508aa414498b97832c15613e90388d9118a235c22a846130da41441fa984ea40f235c773817b11b20fd425893171186095c05196f1240e236446b83f508c243e446b88c311b2231423093172de23b9c051825702f612c426b84cf28fe236426784d7262e231446b84b107ea230cb7895b11dce028c12b817b08aa1184c3688d320a200fcb7a866f11aa616c15b92ed040a1b14c2f943d0ada387c19e951508ee41c4b039493324255fca50911d037e0f0416982d92c5e238c7c1828d20cd387eb7888d9056e4bb426784d708aa00fc1fa9651246e387c7c48d7529266484abf94a1223a0f04ad6547fa666606ca1a848728fe35ec1e88e233155481e468832125ea3c8c976981b1d560814b28866f1aea1b148439493215a481ca1e98529dcf236446288d708aa118482883f5262e232c773978323d2582c26b90f8ac17231422a846130da234c82885bb2d0e23441908ec7210e00fca3d8ddd1f420f14a609493234a1c7433784b12c16231401f8455234a51ec6ee846130da234c82884b11bf656c47a78ef32a2a234476399271eb5582eb05936d25c2586c760828d27d250f49f393d52f4947a6230986d08aa41441fa984fb106616c46790691de5510667490a3295a5d3c89e83d101325104c274ee796fe2bbca338a7d1e863bd4462938b11b2235c230986d119619bc22a90512d4e5c94ac79751262e4f7cbd8958522622d4c1fa88c3167a5c8495a8c132d2a638c66488d52b6200fc6438d2518ca33e4c41985b183a449c96592732aa231b46ce92811dce54fca919533273a532c60496e6a0a35fcc82856a794fa2c0cbd7576799d233ac9c684332ecd43fe46980c521fd3bb683a8fac9fd30f8c7f4572bae563bb2b43c66f0e3a4b9298bd3170cf62304381968711a215b4b5390cd11a96456b2595fcad4f299492f925715de3d3477a926d118a4e2cb438c5311a22304b53859f11ae118498b867b322a3224469870316fe302415c949f22da3d2c8f590411a462c0c87588cb290633e495f953b1eae5d4426c84d1260641bca31959b1822401c8f4817b09760f4cb989548a3d3307461391e4ad0f2304b53859f11ae118498b867b322a234c381831d2d0e47a4bf998291d6a157c46a88790c5a1a6c15c92f5076a565cbd38f1323e6233c7f983d52c964424a9484431d564bc4c1e918d08a2363c9938e87210a39ac83e88cb0f5640e49839552b05347a4bf996a7262e5a1c460991511a60c7446b82b9076a5e9c78991f330522dfc532925f2d4e4c5c460968716062c2cc0b8ef5322a234c46b846123d2527c5768f57286e0ae4bf997a714f63f54ac7975111aa18b418e83b523e63fccacb88cf1992495c9368c091e9622844528cf9201e167c644870318ca1c749e58fe1220e4f44324864b3166592c69192f12856336cb638c5532224e446e85829919605ec25d88d50c5a21e4acb88cf2fe6167c230867b0e0643e4b2584432a5240d497898291fe61b6471e9858b05360a4afc9872a3d34c5cb4388c123d238d446a8879281947a646b8461322a234c98b867b2d0e2304b53859f263a43ac3819041119612ec95c8b7f14ca497c5818b0b302e520cba89415319e47a467c831d201e3224632982318120ae41da991b28c647b432c819b033a3ebcc1e51ed95da3d5c46a8cc923da412c7478c55307a38a480384572c9629ec93e90ef09a23b44691930727b64a42c07d18332465f22b43ca6515de3d34462938b322a234c18e900f11825a9ca1b88d708c24c5c644925f16fe3194b4388cb16aa520cc6784bb02f65d44604916d28c6348ca4f95b91606431c780903125724414c078f572bf63e840dd88cf183a33e495f906f14f65c2cb2384d118225e34c71962524fa49cc6368ee72dce58d4a9c809b1b72460cb71549fafe64afab43c8c5322a234c46096a711ae1184bc197f3257d5a9e98b867b11821c0c46a96a72d0e49a446851ed8cf64e04af395d7220d5a1eb53931711aa21e4c8a88d311860f5c46b84610cf6230418e9687322a230c8f697f31b7d) (ReplayFast.packedGroup 6 0x3e04a5d8e6721d635ca85fcc8711865fcc90a955b11a2575c6648cf919b62dfc53e93a316062c2cc688ef5319a5d4485f8d23201e315446b8c651b02361477e989f2e9e2bb4c8896a71f9545ee3ce9491262a1aac8bd4df1af7218b490a8879262e556c46887011196447c3628ec2a96b4bd4461804725fe52d46f88e66aac34f94c7694f29cff1f8c7f5555baf721c0446b84611196485498b955b1cfe63ec9f688d29cff556c90a9317118639fc45396f69cff485433d88d7262e230cc2393032ab6118487c591ba75212c4bf0555baf72232c90a97f32bae556c96b942f2fee608c2db8649323639faaadd2152bae5fcc43d97b911ae1184465867b262e230cb7898472606556cab093a911aa489c412931d11a60ae426c84d107ae0314b278f0d02ee48347df531d8c5a1c047f2986b298a4c72bdcc8d7242a4c5c46297b9238e229ca8951c7af722bbca3388c52716235c23088cb22622d4c98b8b7f27be471cbc18f331dea6334ba88fd7242a471c98b88d7118a5ee4a8984612a753f5e46891071a4633e495f94e7190e3f5c5ae8b031b95471e462931708aa00fcb7a93df2f72336c57794672716235c23092150cf62dfc63288c314fa5bc47a196a71dea5c94c6697b12ea2471c691902311a2315480792f511aa21e4a9495f32ed23fa49f28cf9257e43e48848c8719925804a6c9911010e33a46759441280e3e04c7e5023a62e230cb7b8461242a19ec3c4930321f1471ebdc910711ad51061e290a3295a510476991c6af732bbca3388c511ae11844659215262e2dfc63297f32bae348cbdc8f331dea629cc66975108aa00fc81188d3190e16ecb438ddd28f65b04a9d8c5519f24a4c4628455262e00fcbdc88cb2fe6485481188d33196528446b84612bae19eca9d88d125ce16ecb43947b29820a5470b924507f24c0c46a8ff72b363b1c9e98e2707ba5264792529391aa3f5cbd89585200e49f46648c0925215266a4c929309e954ee33d8789288e4c0ca9d5023918a4c5c22a803f2dea2dfc57794672fe6485433d97b91e663bd4c669751314e232cbc1871d2bae348c66d88d718ca0ae41dc84d909a2408c4688c55201e4bd418e8cf930b62354664924530aa0fe443c8ff72be63b1459e8b472f625f041dc803f21aa5fec2dd96871ecd5f0646799112f8232242dd98cb07365a1ca50907f28f63d9c8ab90fb20ea4c82762c67b2a5e52b476294a3208261743828fdca0470ae4bf988c511ae232c90a867b30b661249814fd7967a2d1abdcc8c511ae4c5c46196f12f72235c46193172de22dfc577946714fa3d0c77a98cd2ea2629c90a95d71a465fcc462938b0cf63194b5397252f6256147eb88d118aa403c803927d11aa332443c8cf920464c5cb78803f08aa5fcc23092150cf60ae41cd839f22825df4981809f25de1f8c7e49224a047321c8118455052a0acc1ef903f1f2e5df2811cc0925215ee646982b92c9e0cdcbbe4f97abe6027cb134f239ce2449c9ce4fd796fe2bbca338a7d1e863bd4c669751314e23149c597f3242a19ecb5397252f62561446b88c32b621154aeb8d2308c2232c98b8c6510f6611cb408fa52bd24c0c44488d51992555c913882519f2385c8a09069298a30746438c0930ba4754b238c110ff63e44c718c272db654bc7eb5513a78e234abead7d511a5485646c88d7242a544c46883211e463e5cbdc8f8920453c8e79188d92a262344190921511ae2cf48078c5507ea1184c3687011a4a4c5c5bf8c652a22137c26b84cf2ba2234c6438b550b762c0c7728c0927be4bd4b0698ff14f64e8c58598d1309a5d44a31900724fa3324a9f8fe3281219dc33c9651210e126ca6d90eb048e3cfca9c931519f2533419082950566597c84054cd919e3074a6696471d1e3a44bd5905f18da193432c8c7f162e2bb4aa897af1b3a3dfcb9098e92a45536e0bd83f5096251548c994da9fc74c5c46c92152a26234446b986d2c1a0f14a888f230e02137c46995d1064205ec1fa84b108c2529c8188fe309be234c3809511294e05ec23083f5096211e49cb93ae9fc759448c98fe3210e361ac74cc112c4a588a840d08131d13c8e46c951311a20c8490a88d7096261b438093171186095c0518f2325ea5834b7898ff0cde424aa89c8d711b261b4a8991072c7f4ecc46787012a22137c77988d30eaa1d5c2dd963f298e158c86588d4aa27485446b88d9262e230c05196f12a264c5c46196f111ae48549038e2b11b20fd4c3687010cde2354316950530f63de2a82d5051f29544ec25981aa40f485446180a311ae236498b96f1240e485405188d911ae12c4c3687012a26121c6f288d50c5a6482a89d86d11b2137c46995110cde3f9498b96f1242a028c46b83f509621c04a89866f07ea1c0484384791bca1b14c9090c12926188ca1e8563247a3ab491b9374aa27594446a92ed0c5a5412903d84b3035541675c972ca42b236446b910711962364c368d25262e2dfca8884df2ba2321c4618a7d160642fc9f193a31616634477a98cd2ea2485419088d118a64ecc4678c1d2a0a299cc188fd52f6256148038cf918125cfe9c991e4a42b332446c84df190e4854468900f18ca2dfcc3688cb2ba229f49d1951116062c2cc688ef5319a5d4498b87010cde2cf45a397b118aa235c26b84cf11865bc497a973f1ffe31b463f95511b3a)))) (q (q (ReplayFast.packedGroup 6 0x4cac8298ec2b0a3235c23090f9242a19ecb7687012f72503c46988a7294e3f9446b817b0976118498b95d730a22344c7d92452606524446a959b0f3e1e747f588790c5a4a549fc98232afa1ac44618e6701464f949958dd3292963eec2888d1242a5bb4bdc88d702f612ec2309317307663ec46a88790c5a4fe446194f30e026084a55932b9f423abc95ccf731d8563eebdc9215281e234c45396ed0e02235c33d98fab0a34854aeb96ed281e234c453867b1fca380cc2888d4a81f4c5cbdc940f11ae4ae446a83f907ea5bb490a984b265639fcc1252b991ae503c23090f8a81f4c5ca0788d1076e0c74b7697b93096235c0bd84bb08c2485433d8c652fe6575c4a28d23257249141fc9855086e4c0c46a8cf91cfe21e431693f92fae47c44618a7b32326344bfb84071d1e2344a7793c9264e5854a0391fa9d1f557475a80a130460d9c9d28e8f06ea535abfbc8d1076e0c7433d93031cfe5f5c53d93a31dea230cbfb8b03191223549fc862d10f23324922900f18aa336c25d8b7f19d246b41ad91c529d64c9c9ef8aed20be5ebc3268b172e4a563cba89911167a413295cd2152bae348c4a284d12fe64c5ca0788d1201e3154bdc88d708c212ec95c96ed0e0205ec33d8b7f18ca4534c1d94f311aa33248a18cf9088a2c0ca2e8e1924c629ec96093a33232634477a926d18123d2c22a8aed2f5e2cf4c268b472ea2518c803927d31f632249488f7f24925e0c5339674b1f712eca5398fb1f9e5ac28a1c8c304ae028c0629142a81f5bb4bdc984b11ae485433d9317281e49141fa83f91c06235482593032fe64caaa07c8d708c243e490a96ed11aa412cbdc88d7097660ec23092b90e0219ec98b97f32bae1344913968f30a238b43259823281e3d2446180a322870f5c89e9142b0a318b43809850addb235c90a9317118a5bb445397f3278e234a960d36b085a4b0295cc25925715bb657794671e663bd498b97b911ae2314b7688d326aa322446a938b16fe2c0cc608c092a2645b42688d23301e5bb446988c511ae45b469193172a26134426c82b9077200fc22a96a31812630458192150cf63cb479997b926aa30744678c8911aa21e457794672716336c0bd84bb08c22dfc67c914126066154acd984730925f8c8b78a7b16aa520c97b97af2ea241bca3196471822638c613967d2cfe418462991b10f4a0d24bc690372251603e4688c55201e51746648a7b167a5ebcc268b47209a5d44ac290072cfe33e4948503794ce40dcc0752f799d233ac851842f25ed3cb6b7688d3118a5ee446b817b0976118498b88c304ae028c06283d71e5a559c461989f275e0fe489556eda42a5ee4b768fcf0b76231498b803f08aa235443c88d702f612ec230867b30e2575c8835871b0e216ec462803f08aa21e40bd84610cf643acadc825725f64bac97294a12a763774a3d81ab11a253b41e294451d5e022ca3a91bf22b245a48cc8e4f0d664a52c38d0311f5a431cc389075248a4c0c8bf98432b3623441e295fb288a3abc04d910b2c665bcc3599163119d61c62dd9317007e5ee446b817b0976118490a867b229a41149d788cf2de643c41028dc51b8220446b992e530e246fab76d3172dda2314c4588d511ae230cad8949b1b764854a9488792512566cbdc84bb11a24f9423098911daa028c12b817b2186627c86294951b1a43247c08f5b037e447cb3c948d1d063cc41e8811b0b5a5f246f3990323a5526e46b91072ddb4854aeb97b91186095c46288d702f612ec2309317313e4314a4a81bf2dda566c3c488d1078a619488f8f5b293638941e883e31c4e4bdab76c8d708c2231446197b904ae4314c4f96c11a46622c6438c09262e5bb460e8b7f15de519c53e8f431dea4e2c90a867b2d4e5c94ac797512c8e4f7ca3188d502f63194b4792272606209467c985b298a41a48ea96731822638c613927d23ca12ec9d790c901163dccc298ee90f5e174c5338f22a3cb234462991e4b1175ee446180a304ae231498b88d708c2622c0628f112efd3c8e468900f18aa4f8c5818dd11ffe2cf4636970918fe304c7915355b09612ec14a914d07f24d52961cdb925854bde97b95ad282953ae32c8ef9297d45be26884d92afe1c0c8b757d5a4c649b459e8ee4af73485498b88cb11ae1184bdc87012faa63ec46994eb2fe64fb2a75d31727be53ac69197b9242a556c46888d511961c04bea98fb11a60edc18e97d714f64e8c6448cf90e3a403c62a867b16fe3194a1797f732322c0cabe85b30b6e63446048fc730464b4caf38ef51d1e3324c66983d2ea24b24326946315da2c5c80397af24fa5c94bd89290a9d7485446597b90e025f54c7d955b11a2235c23093172bae4bd4a75932aafab556c46897b90e02235c46592150cf64c5c46197d521fe229c7f288d510f24fe46f894b522f611841fa93ad1d5e05c4c108fbea2f74a548bd84611fd64c0c87c517b8b82579c969917aafab230caad88d1262e0f14bea92152bae5fccbdc870111ae232c33d8fe511aa21e494a90bf248a4c0c3cf917aa17f230c46a8df1262e485446b97b92ab62344bf993f9296a575c33d8fe510f24a549d496f108c2558475790bf242a575c33d88d52fe65ee47f28879252a4ea4aad88d1262e4fe446588d731ba52ec73f9302a977235c0b888c308c260847df58dd91860c749f280c531ba) (ReplayFast.packedGroup 6 0x3abc6e28dc121ea1c0caf6937b2f9239e446890b32b6239bac02d3170442230cc02927b3002230c05188d5262e48e411184d309b6088410d8ead11ae60eca0a88c11bca388c70d8deb2f09601699988d6a4f74c5c10b9603118a600446180a32472088c26984db0442086c46b95cd307611840bd8de5051a388c6f08eaf1b8a49ec1e89804b003235498b84e111b221e433d84e911a6088c26d821b042e13b446588d708c2600438095c92f26192c32492951f764ea4a2395e7088a3ad496b93f72d722344a1e8f6511824bd487a80f1006a0b9c75591cf02ee3efc9d78e1d286157265a988cb2262235498b84ed09c213a446998011606498c935862d11b2235c60488790cf6321c691822309a6136c110821b042e230c53e95c927462c2cc688ef5319a49c47ea88c311aa4c5c27684e109d2234c46588d911ae118433d822309a6136c10d82171dfe11548639599262e088c46193bb09c2236446a88d709da13a446998010436572431688790cf6085c97a8d97275257ccab488252dda35f4ad94d978436088c46b8d971186118411095612cae63b491781952209566646895993236555cc319907237223027eacaed242a3ab44608a6727c63f545ae97e111825bc446b92f51afa0f1491a91f51d5644f40bb91a6afc35fb44688c5328c65664c2197e12026401ca2b95e9104a222467c8c1d298a3c6c3fb87fb2a5a4ac4ae0973e9d5b4c5c27088d910f219ec27488d309da16b47568e2f1c6638dc80b4eada62e13a446985ad0446138446c88d709da086cae4862d0e0221e433d96ed2f2e515caf48ead1b46157c7364eada6523ab4b338ef6b0034c5c27088d911aa232c46b846109d2234c27688c508aa6004c8b88cb30021c7446293171dfe138446c88d511ae118443c867b09d2234c11184d309b6085c276908f275212a494a8e172832233c83488110a6e474c96695c529825ce4a4981bf2c7241fcc819506ab8b235498b82170442136c269822309d2234c27088d90cf621e446588d730021c7484784ed2b8a231423093a92832385c4678811252a14dc77f991127524c5c4628eff2c0605c40bb91af22423e24767932523822304a1e80850e0638f4ad159119276403c5a9913115de519c92b926b2716580c604821b199231945328f4d1dea3c0488298cd25ce49c4c88812102460daac8bc8d12b32511caab508fa01e232cc008b5322622bbca33925724d6231422a93171dfe4e2c10b960311aa235c2308c0909d2234c111821b19923194ad88a7b1e863bd4c669271211e4c5c27088d911ae4bd4c0088c508aa085cb01867b09d2234c1118221043613b40b88177322e5ce401f83c503524b6caec94ed1d563dbcab593b92a35645ec0088cb262e138446c88c511aa235c5a9913115de519c92b926b181256c453d8f431dea6334938900f271611842748c8711a6348c2768cc918ca645c5ae953b2fda3154a31900724fa3c9c70b88c49e4f33e47939290a11f423ca7988cf102264446eb803f078a53a4c2b808b020e5a349db591189d2234c46788110e3a138466d9131190e348c460991726f638f45ae8c552df25fb467c8f273221546e043961a9e4f5704581970aab634c5c27088d911ae4bd446284551dfe085cb01846109d2234c1118221043656c49dd88112ac263b48a3959b1e02431cafd5801918a115498b8eff09c2236446a88cb11ae118433d84e911a6088c26984db042e13b446195b130024c5c11188c511864eec27088d911ae118433d84d309b6088410b92f51e4e50648d78fbf2a3648d489e94c1007e0f14755907f2f96525aa8dd31711aa085c11084db09a6088c27488d309c2236446588d711863c9c462846109da50648d78e1719f219ecc8d8c552b8a12a4577946714fa3d0c77a98cd2c0644c45a98c09190e348c10d8cc914ca546ac00c8d12b326004c8d9557320e23046eb91b9807e41548dc551ba8ce495c93592711e864e2c46b8b03220a60147ab81bf2a360f44b9297032c6e2d74958974f2fda54828d7c4a912764bd446293bb08aa580c205961131da0a048d7830f05ae56b48464f27a62e138446c88d51196235c97a8223118a230c9dd8aef28ce29f47a18ef5319a56c422a82172c0611845a98c0910f219ec2748c871a46134c26d8221043613b466495611e4e1c0c9bd98ed1f7e546488296572a4a48bc5328193227a0f149575525a11e307462a88d725ea403c8988aef28ce495c93592711e8623149c5846119b631945819519220a595c7ab9525013206ec9179725167a524ca4b8b5d27fa4954856943d2fda49d4be18c111c9a1b14803939d25965b7493e8f2f2a664a1ca5690e2b1db05c40bb98ed1d5e400c75553bb80964eeab2bd62d1d56595cc325017a02e4ca43559294a0f3011c83c56ed8f3e229cb3396ecaf73230c46797b91fa5572646188cf2b92435caca8f14a28b12dc8a256ed8b5a19ec3cf879d1f764ca477bcfd10c963b72a80c3df00a2540276fcf4d168e2d74468900f18aa31947ab97212b825b346088c6d184e31fcaa890e32a664e74b9d8edf1ded3ec64618f15013e3ec2bdcc09f1e29485653e8b032f5d4c5e98b92150cf65ee446b84bb2dda1c04a0788d3114e529cc28924507ea4c0ca4888d51c06566c3cf879d1fd621e43168ff711a2608cabe86b127f2230c73380a327ca)) (q (ReplayFast.packedGroup 6 0x4e2c53e8f432e4a5ec46088c2718aa519c77a958f2ea22d4cc4f8b03304e518c80396472262233c1fa8ec9099e135c46883c5007e5bd498b88091a4a321ca8b970730ba316483d8177292a2cf40de90fd2e423cec72b507b91a6233c40488d92a2e0adc33784e111a20f147c494d9010e41ec46c88d1010e47ac87590c530ce11e470a4ec9a0d2616ac2ec66f30ba2dfc46791c32e765d344008c33186a54e438f8ec9265d494e60e88cf167a494ac8fd8f72722647a777c8c30b763bba732ce65231551ae4658b53226251aabbbcb032eee5e345b48b6b28a25b9c36696b69bff30744678a7d11865cec6ff950d24a14c5e98b9801248a235c23083f511aa236443c867b2f725eb4380862d221a564c4538fa51f3657cc787930311a243ac36d871d0e42566c3cf879d27f20f14465817b2556557475993691c1a55dc8248ec32eae4aa473d510db002235c46a97ad07ea236433d93171182443498b980111ae0fd446c97b92f5a3dd446588c10e0219ec46a83f707f2118492288a71f4a3c3cad3930311a2505c6cc86db2b361e7483196ed262e600492288d708c20fd446c97b92f5a1c04460859f0cf6229c9818f0f0db6418c7428c8715da3dd458197d51812299492f8b0b302e520c9388fa511a2403c4658c55097605ec125943711aa348c66483f707f231941109789266633e40508a7b287260e4a3190072636390ab76d6ed097605ec46a846128de0a54a5e969923195bb646796ed23364e1415f8f8926fa36a49195385ac964bc4c1e93852ade4a8c8ce510d91a6564427496bb2aaa2342abbd57721293a1646a862d10f213a415c87db265a5aa4b258e852069418ec0088d707ea236433d88a72606566c46097b92f5a3c3c98b86db08c23dd446594172b8649147d288d12b4e167c3808455032e066c83188cb097605ec1258461044210f4abb910d1c164b82831d06303b23baa7bad7b91182167cc0088d711aa5eb4316870107ea236443c8461248a4c5c38e8f0f11a6564427482b91b3e5aec7ec96a92c9623447ba903525e2500496b944e9e1f1c041fa88d90cf6229c787972726055eb698b97ad2b264c5c46297ad046a235cb4197b930020fd446c867b11aa21e41fb83f9248a229c7d28f9b2be64c0c468959b078a5ce401f96032982375c9739493212e115401f8295311e490c8325097919e204484b87031d8656f4a1e85cd2c36041c099921f082a5684465824b3245425e46284551ede0afc84b55a18d4e5682bd6c8c52f5a4c5c4698d9f11ad5eb6577946714ca3d3477a97b9118250dcbd68a7b1eaa563ca7e925724da4c5c462938b3002235c1fa88d90cf6235443c8d2319920fdc1fc924518ca229c7d295f32606234462a959b201e2c0c926933f24de3024a31900724fa60346438f3d3002235c66483f511b219ec92288a71f4a23448078c6518aa2bbca338a651e9a3bd4bdc88c1286e5eb453d8f552b1e495c93694fd118a4e2c98b8eff26062c0c926933f24de3024a31900724fa6034643953f2b36235443c95f31f36348c1fb83f922621c7466d8cf92b06204471e916528464a2ca058cf119c23674aa88c7f18da5b34ae092b116a6092c8b1558398122c0c468900f18aa23149c58aef18ca233c60f95832266591c5a997ab2e1631b4ae08c7f272a642a79ec8cb2b063cf467c9290a2c71acc7769162b01b231498b8d9f11ad560e125817b3072560cc0657ada62e2314bdc980111ae0fdc1fc846104a25eb41fa88d90cf6235443c9245114e3e94af9930311a2566cab69865313e432404c95fb06ce105478057ad91a613a4bd657b9a62e5ee4ac997b93002235c46a98430c5a1c0446183f511b219ec43c9245262e229c7d28f9b260623443cf879d262a5bc4aae92ab119642b4a4586a1298a4ca2bdcd31711862304bdc88d309d236fc98b88c12f72234c27498431186600446b83f511b219ec46a83f707f2412c98186ed2e5136fe6df88d0af73610cc0088d707f24c5c1fb88c31dc20944bdc83f511b219ec46a887908c249144538f9b0b5a4c0c3cf879d2dda4ca48cd86ab303e232c8b89332b087600446b83f9262e0fdc4618ee107ea236433d88d510f24914462984311a6229c7d295f326062344acd93e51f6208d41e296f1007e375caae8f81010e041a7d8d80111ae0fd446c867b248a610c46988a71f4a234480793032b36315446a88792be6321c53e93a324ae2bbc7a18ef524da4c5c462938b19b60fe41fb88c31dc20944bdc8d23199231944608a6518123ec49dd8c1d2aba027cb2b8df5167a4f3472981d922622d1cc2696b716a649c45ae92792fda401c93e953f1606432476f961106cd595e98b82513002235c1fb83f92cad58462038ce8b087230c98b84e9118a610c468831d25bd610e98b84e93002235c1fa88d90cf623541fb83f9248a610cbd64df5918a115446580a3049608549be96031bea48747d096111bb148e63d891c4b003600446b846121f137666ec9194b003235498b84e10436088446c8879300248e4c0287010c5a235cae6904508c205ec14682051b325b0c761531b96aa4acac02d317300248e4110821b300a235c82290f0b00b4c5c10b960309d2234cc0285bb11aa138446c88790cf613b4c0092390446088410d871d11ae4534ae6983b02f6233c14688111dda4c6c10286c51bc2) (q (ReplayFast.packedGroup 6 0x518cb2398e3313e33e4aeb8d25119e3b2498b8809007e321c8628f630efe4164966913f22365d3c59e973b2e1240ccc778cc9299d41fe82c92cd20fe480c09c990f29e5448e46b8fa7293a627c469845520a26204270866f2fde133c26b83f5119e3b2498b8809007e5bc423087010c5a607487590c51ec622043bf8f8720b24b348db9055b2364152c40c8d731023e9a7b1c03f11a20f14b2d8f63010e551c89182e91c1247127d3c8d7293a5bc44699317118a2bb47d388cb0cde500c02893b3220e544427095d11fca3d2432494f119f2455446b82b32462234446b93bf1d56021c75a94d918aa3024c1384e116fe519c46598bd1dea6334ba89463200e29f4aeb8d252a2244cc8988b5327c6321c46988092cce63aca7b92ff14ce3d54bd88c112d9a40acb9d90dd256a2cf49274f4988c20fd446282b32a4e574427093b311a24efc33787012de260747a49101230e3aaaa01cfa7119623144699317119e500c27092151d72454488193151cbe60728a8c8d725ea234290acc1d1812500c2708b7f1f4e2bb4a3388cb118a574453e8f431dea6334ba89647304e518c4698b032bae3494a889317119e2024337913116a61c04a4e93e3242a1dfc897915114ce3d54bd88c1131c6309c79c903324fe54c432497f519f2321c59e90cb323e1ebc62d8c5318de5674af58e70aa63233c98b88d3118a138472f981ca42b3074604940309c22dfc7d38aed28ce232c46295d114fa3d0c77a98cd2ea2591cc13946311a62c0ca8895d71a4a4854467913116a652749f188d708c2321c4688c55200e54c475b8177292a33e481d85ad14ce3d546e197b11822494c62c8c6f22724a0c7388fc1167a647a81dccf9280654444698fa7119619bc46284e11fca4c5ca788c09304e2dfc57694672ba229f47a18ef5319a5d44a318c55200e3074b238b032bae349490a88cf101244c45a9949d27c6321cc7596672a1233245338f551b865ec4608925318b2533c674938d3162377c81d959eaa633024c13940309c22dfc7d38aed28ce232c46295d114fa3d0c77a98cd2ea2518c62a9007183a591c4698b032a2219bc7f29215262e233c404913116a65274b7893e3190e3aac75a95310c92599ca788cf929ee299c7aa8dc32f6263dc6089252aa6352746049827280613845bf8fa715da519c46588c52ba229f47a18ef5319a5d44a318c55200e3074b2388d31606544490a88cf22622d4c9f18c872a62299c7aa8dc32f6230449298cf931ed40ae6648c59299e5d3c1ef902aaa4f549c22251878cde231438098b521d6461ac8fcc1d119e3024c8f5403a20e235a8c3c8c5276623441e28051056618b4380918728066024956900d1f020c2c8d14e5f8efe2204404871f0e3219bc462862d0e02397c9d092171c76211442186c30d3e1a849b090f71f2242a49b291dd2692398c72e9200b1ef575c692951114fa30244688c5518b231bc89c8cc9250639c4a678fc131622cf4c7b4e5f9cbe20243bf92171e825efc34f86a126c93e9e46b846107ea12cc0bd94f3222252747d388c50c5a1c04b7888d3220e575c27090270cde52acc90848708f24bb475c8ded2e5a4b647ac88d1068a584ac90c0970cde235c25988c50c5a1c046f286c5324242b4468908706425942813c8d707ea118488884b302f653cc8838257118a18b438096f1204e5024243847925da52ac8c18dbd1ee6485cb0954aba95660847575027a666235aa4ec8d708c2234c98b88c30b7652741599027293a620c46b83f5293a23148e1914d1195409e46c943b0cf621e4453879511963e3c81384bb02f6385c7789877118a62ec8188dd51f9d527646988c30b76235c2309317293a233c46988c30b764c5c40688d708c20fd479f803f08aa3b2482895172e0e3bcc8c892cd11a23bbc98b88d3118616ec40688cf11ae0fd479f8ec908aa41448c887931de631544689707259a563469293192a2e00fc9c58c1d14f64e8c2308c09304e321c7d3817b0966444483694f3167a2dfc93090e5262a2c0c67c988130b62bbcb7a8f3309ae133c6f982bf2f5e2d1cc2692ed209a5d4495b8c111ffe518cb23849b1992638c61395392e7631646379139299e4a0c7388ceb21464e347e08361107e4b04b7396f32d4a602a777c8cb1dde59148e19687269a14dc2e88ddd234a51d4a78922125c244ecbdb8eb709ae133cc5298752389527646c943b0cf621e445387952b1a48ac4658f8f204212ec764817b293a2314c3b98bb282a40c46ef8fcf9d5e464c1108fceb017299cb8450e5a9e616ec46b90e521d61c74c0595192812543c0458db92fde46fa79fc8c52386232c46288d711863cfc468910709c258fa79fc8d708c20fd40bd84b329e6444446291c3119e234c46185bb262e20341e28f3f0c92192c93b94f1220e63acc8095112c7e599cc5d933930165054818943d08f2121c6ef977523953cfe462870111a6230c2dd88d708c2441ca8884e11e7e5bacaff51c3918657447de55ffa1d63ecab53cc5511b213845bf8aef28ce29f47a18ef511a62314b53938b2e4a563cba88c092f625b345a9989f1606609ca31900722624f8c4688c1d1a4a321c67c95ff2afa16b4b2d8a6723862cf4b1a90db18b23f0463791392a663cbc9419359250a548aaffc8c508c2115446c95ff19f2307460484e116fe234c57790512d4e) (ReplayFast.packedGroup 6 0x42849e78e4729a15bdeb7b949d200243fc46b9855248a380ca0250ffadee0fd446b5001a93a2344b7b931711ae0fd41fc985520023e3c87f82c52ff63daa87fd49d11ae43fc46288d12dee235c1fa88d90c5a4c5cb6c88cf248a52748008879241622844528f8f30aa0fe41fb8ea702f611841db82b91eda5b7c759803525f24f24c84964b20ea3a7c805905f231a4bc4443932728d2476431687010efa61628ecd1d91d1a55bcbce929f0eb9476646188cf102661e48ec94490f863a748d6915f1e125a82b7bc8d708c243e2c3cc8cf1026476ab6cd6d930f2527415c96f7262e23643c1867b1102229c81056d9adb25272c3cd49d30f2234287fc2b931713a9ea4e931711963a9c87f84df128a13a446c98c3203a224446b8e311fee49147de949d21fe137c7539317119623649a288d1076e557cacd943b2fad3ef6461982330b6231287fd31711963a9c87f8fbd268b23644489892a1ff235c4659317293a234487f9345205250ea87fc8cf1d4e232c98b90ff11865fc49b588d6afe3630c29b85b72fe14dae1fa8461293a0ae421f50ff91a243fca4e88cb262e5b64a1d4ea79d4e527427588cb262e235c9b582c5268a23444409377293a13ac46b902926d54dde9bb8ffca68b527416284610cde4c5c9a2949d07ea576a9a2c8d9112221e421f9855248a4d148c0536b91ae3a9ca4e84eb1196233c9b595b726d6233c7d488d6ab6f2344adb949d07720ae498b88c32dd22204275957d0b6e3fb49f882b9318d4fc69f888d8ab6f234444088c30e3a4c5c2c088132fe256dc81692210b9a173c2e897e52d563e3484f4fa99196230c98b858108c23a9ca4e84eb0cde0ae47d4957d0b6616dc789935131c93ea6bf89221220e2364a4f8fa92a52592c46292f12d596396c8488d911224b4cb4e536ba93a031475384eb28093a9ea4e88cb09d64c5c753943aa5834b04213936aaa5f54bcc7294df29593e16465817b1f094b8e46b92e32b8e3aaaa4ec8d3262e235c230949d298a3e9cc41981aa98b2364a1d867b10f2229c3ca88cb1f1e482c913817b0976095cc1d8825298a61dc915985b118a1c0431694ab2573232c8c18dbd2571606e46b8fa707ea5274b7884613036448cc4088d31f4e235c1fa88cf1d924c5c404949d20a21c0c36992dd29b14146337988109c2575c46b88d31f4e115482888cf262e0fd47648da110125274c1385ad2e9a5e0ca7b8f612e0e3f443c985d321325a9c3518ee8b04f235c7d3949d313e2c0c23083f528320adc67c91230cde44c4c4084e116fe575c69288d3119e3b2498b8809183a1154828803f27165bc49f18c09304e321c533925f2bee3bd4a6c877f225e3bccb8e905914fa60c496690e12b1e5d44a319647292a3074604988109c22dfc533925f1f4e4e2c46995f71dea52749f188d708aa414433788cf07ea3b247798a7d21c2563cba89647304e518c98b88090efe41649668b0330625c74440989f2262575c69284cf09ae00fc643913f2c6a2cf489b97df2f1e3d1cb188c11184e5cec81998ef259a220433788d70c5a3e1c82a91b6b1df2bbcb8498ef1992533aa4aceab02ee525459e94cb037a5e3cbef96311822309cb9d903324fe39c4865943d1b3539c657797092dce63bc6378c7f1ce2646cace94f32a8e314ac0dc8cb02f612cca79981b056e616ac0dc8cb04ae12cc0bd846130364bb404b809d247641c4a5c54d991ae627c23083f5283233e4aeb84cf09ae234c22a9051007e5bc446883c529b23154604982709c22dfc533925f2716234cafb8ef511a22cf4c26975128c6401c5a383c511ae627c581866f2262575c69283f5119e3b2498b8809183a115482893e308c2321c7f286492ba253c453e98312e3a5e3cb2d96312c6a30447ff8c272e7631646379139250639c47e096e7256a621c0bd84b329e6383aa6cd4d902ee52540de98a51d5e3e046ed808b2b0246fcb43819128b65a9ac52c8d129e60a04c52847508fa4b62a6cc8d1078a0adc22a803f1f1253647b180872af5448e46b8fa722462cf40bb8eb708c20fd4a0c8cf9183a3024c4084e116fe234c22a90510cde446453e93a327165fbc53395f71dea52749f190e12b1e5d44b23982728c644c4aeb8d25119e3b2498b8809007e321c58194951ea206f4bc796311822638c613981d15de5c246ff90331af255fc66498530efe523ca65950b290a63bcc865853abae235c1fa846111a25a9cc2984b304ae022ca8c4d7991a6235c23083f51f4e00fc22a9051119e62042709123293a05dca4a981d1af23adca0c866f302a3b2498b88092a3e62d42e194c521d61c7ca7887492392416483a91f723b63a6c97e8881259e1fec7c990f726c2222c8fc8827242d4bf633788d309c262d487588d708aa414498b92fd2fde4464aeb83f508c22344b53965b09665462c0ec8d702ee3adc33797ef262e20243808fe5303a06540cb92fd29e243ac8e8950b08fe5214a8c51239f4e235c23083f528320adca4e94d92de23aac469845520a26204270866f2fde4464aeb84cf119e3b2498b8809007e448cb7a90c521d6095cc5a96a72afe52843bf81bf034e41fa862cc1d18122c0c46988d71f4e1154828988109c219bcbf78a67223229f4a4e93e316fe4e2cb78846107ea506415b8eab29b2448c5778dd11822309cc1393a32bee3bd4870958f2ea2))))) (q (q (q (ReplayFast.packedGroup 6 0x634c46088c3286e62bcac797512c8e403c632926d1e96518c803927d119a336c46b837306e20dbc1ba93a71ba25c246088e4d2f8a608cb7384d509ba5474b1a9307268e53ea984d309118d5bfe2308295056601441ef96ff060d5f4643c97692aa5436e4658b532262436a7bdc8c716063deab2ed65d2c61509eaa88ed9284d534e46c887925a63e6aa13ccc9284d577e46388d703ae0764907984b1d554e469c895dea3cf15dc8f3517da2865fce632900f26bd441649593c326f94d4ebaf928f26a643669fc90d9220a5fcc8184f359606231c46088c3286e3cd29a9d35319e53dee9c58f7aa2e723648b9917c9df723643ca88911c223beca695893aaa23b646649892ae7b23643c4973d2fa15f1662d8c652d9a4d7cbe292bb257a3b648025893999a624cb8c925919b64a326f2c0a309763792802d0052dd1626644898991fb645ce4d19172a757233427493ab1afe0e849a056e9aebe5ba47089358aae72bb446296cd2f5655cc6e84f559eaa2d728a7c4bb0592453c0bc989aa76316849d891feaf9f0c8cbe7575baeb6230a80ed7ab20394446674974f080a464ab0bcce92e9e101cb0b4d7f919a56449d5568584965a128f3c5670bfa479aa2ac4b304ae05ec230919328aa53cc6bf91109f873f0c46655df8e22577caea8e41215d52ae59e978e9f873b841288fc2a7373194807939ab023235c0bd9810a5733b2caa85387a57a4e1a765d00f2f415e6e807927ea677230c406933aaae74e44b5b4f3594ca29ecc699772a0f323042cf8709243535fe6bf9078aa7b304c726953caeb717fcbad51e1876a4782708c4ed1c2156be930926cb047319462c92cb3045434e53288c1118629ec86958d394ca634c460553daa7a56babf3cce919d64e34bf3973ab0835fccc205451983a233cba896471ffe5eacb189451217138767268c58ab5f319496592812285608e6349822a45b234c3c4922d2f9945161ea9144aa1b3074a8688cea84f3334c49971924b23d4ca13925aaa1b3934b9d950d2e115f6678d97d92b1548b69169666a5bf0c7427492dea1a750dc8695359a6b256ba790cc0921a55c6666d928eaac7234c18e9562b07f54d4c1f93892e324aea850d00f2141553662a88d131765532913c8d90f3a489aa69c8d90f2a2244ab44e738d8239cc86055ef91b22244af74e059c0a514aaa6cfff200e3eb2946ccdf1fce33cc9465845837a6112b5fd6bf1d5d611612898449f5b31948078faca38b2344045837523895c56be18e64a24f232c8988b53168e5ec47ff935f2aa259a494796e924b262c47a9972124b64ad486c8c13224e5c54679573382e25a62939d4090ce643c2c91d25b312d460e8c18dbd3245407693f973b2a7e4072b77cc33186a1decb77501da516316492c97a120395bbebae96ef2d6d638675d98e0ad17230c53e93e32ce9435e12890d6a84308cca10518b919a075cb074f8da7b256327d6d27d1f5952ce59e9674b0475f1c94398229f7f235c0b884331f7d40767f39551203960b6226982c9e0f16d4783568988da5a22b5ed6bd2d2139f646b83f51cf95a2612996889cfb235ca4e88cd09c2118487c56ef9f3a5bba9ffd3ff1e9939a64658e691cfa52ca734c6c11cd15c6eb8d8f8ca6a733249c151059d4e441272cce5926a6462a888c8d702f612cc88894f32d155bbe35f96eeaa7b54f49394e65aa7a638a730ce611cc9377e6ef9732b0673024c19536787c64d9a6efc3890716238aa4ed49d11a93eb6a9f8faca85f403c93f97a1250e50baad7d2592b5d428693f97a122854ffe9ff9690a0635d1c7f35105ae8e3d4a925cf4327fe492ab74d28f2dd14076b34901c9f5b4d7ca1758bb9812518aa17d28b2aa24964b3495af9fce4076678928ca28754fcaa89823a51659a4b74d25919e23d4c946d0d924b5401663d9004a6b34d649465893a6b2338a6cecd9d25194a066369280a4d731b46405257a4ae49aa931d26324d549b692b926ca4b3348c92c525d9a46497292dcd2324b54fe669292589d4f349492e57479a4a496a8b3d43d22cd4ede9db88c29d633ac4464577baef62362b4cd3a92d31429e85388d2b06f0c7496f54e9a9d22312822c90d2089451622e9144aac7558c469518f9022463ab8bcf432e2d3dfe7bf88c89b47169c6d158e7b1ce231ab3acf552ce94d76340935c9c6338c4c1b4f559e9a3d52925d24b2e8d5bde803927e9bef37dc62c5665886220fca039664a93b5274b7b931709be236433d84eb10f2482c9228ea7229a5274b7b931709be236433d84eb10f2482c46b8823248a13a44a293f931265ba4c11985b1189624e98b949d2dee137c46c867b09d621e490592451d4e4fe4c4993a93076235c26884d922854fe6a4e88d1076e233c75396f7262e137c46c867b09d621e490588d702f611844118825248a13a44a284d130b623149fc901d304656bc409942f0f363fbc2be98bb1f5a45ccc3b95271dda441481893a921424584c1d8ddf1d5e053c6de954d073a033ca698f211c3a3cd4ab9554da58a55346f4979b1e423b2c121501d91864284a4e96f7128a4c5c26f88d90cf613ac43c920b11ae4914c2d88c508c2549a850cea704ae5274b7b84df11b2251498b867b09d621e490588d7248a616c462862d0e0205ec230882309d242843cd901d22e661dc9d4983b257252aa850c8c50cf6) (ReplayFast.packedGroup 6 0x43245768f57118a230453d97172b1e5d44b0f88d911ae2334be884611c2254a4c1b88d311861684a1b862d0e22321ca0488d1201e315487c8cc907ee33e443c8c6519b651bc88292f111962d4cbd897eb2b0a3c5c80397dd24fa304cb595573919e3074c5d8811200e302493e96472ae6232c5aa817b04964acc85593311ffe460cbf98f47228555ce46088c3286e29ec462862d0e22315446888d910f22994bf5975b2ae6508c8be56b3ad2a5accbf994272286588ca1197db10225d6a864c8d910f2502446b88c72fa23844466952908c260dc46989a1315a321c468900f18aa43e466483f7221233e45c08a6524be2c0c9ff8ef518ca336ca0f9477057e58b49be9905314e2cf4ba88b4731765ec48038fff24fa5fcca9f9143224e33a4c69840704a2432490e5837a812234470890f910f223046cf82b92b2260dc462964b2d76230c388862d25e246343ee98591d0214ac7f8553daa7a4e346098e4d259654f4a138ce919d654d4a0394b6a28b094c8a257d191b25f44a048673212b232c46b84bb118e2334125817b21a202848c984612b86411484a83f92aba61cc7058e071f12362cb07843705dd5f4646388d72fa2364cb7f88d5119a23644608e311b3e555446256ff91aa33244638b8114ca497c58193ff1dea5bfcba88b3d30995bfe46b88cd2fa22344b7f9245118e0944230952909b6134c98490d725be321c99991311b2633e4532925f16064ffc77a926d170230247a5954d2c6252ac532925f118e2c0c9ff8ef524da2e046048f4b11ae2334be888d12dfe4914128846111b254a426d84d32612435c6c992df190e33e4aa688792a9e2302a55c8c515de4e2c7ab9725295538c671888d911a63e943c487fd104a5e4478d554f919a4ccc5c088c711ae2cf48558b470d8a5ec4aef8de4a1af4bd44638461052a01441ef82b321ae0c1cbe784451dc23aac171954eadff236443c97d1119a234496f8c8711ae231c6c98cf914ca497c58193ff1dea49b45c08c091e9657ccbb496ff2ee2235c46697d111b221e4af988d12ed25bfc4639333216e4b7c6438d9319f2299492f8b0327fe3bd49368b8118123d2c46087110c5a45fc7109332a2ff64148bf946b2f625532bb8c8c515de4e2c7ab97252b1e5dc4ba8954ca2ff2cf45a356ffadfe231abe8c8c711ae236446088c32fa2234c2d0917f248a415c3c4956b0ffa20448f188cf30b6453446288d511964cdc294973ca0af2354468900f18ca299492f88c716064ffc77a926d170230247a58a7b31a623044619437315e563cba8946318aa401c93e917f248a5f446438cf920ae33248bf92452fa2321c5c08a6524be231c58193ff1dea29ecc6988c1118650dcc57958f2ea233e49368c091e9641345768fad2f6252cc9244fad91a2403c6328a6524be231c58193ff1dea49b47a58a7b31a623044619437315e563cba8946318aa401c93e8cdb18225b34bf98fad312633a467598b12c46532441f97db1d7637f4aa6930b2e15415e4628aef2716385c6e888cf183a3044b6697f33126588c59e90572c4941364638cf917024e2c70b88cf2a9a2cf4826517f91aa5f444698fa511a22e0453288c7160629ec46088c3286e45fc57788c52716374464388d711b221e498095f32ed233244618c0918223194468900f14ca497c4638b0327fe3bd49368b811e9629ecc6988c1286e62bcac7975128c63154803927d19b65b34bf98cf93126588cbed88110b422364aa68fad2cda5eecb1997c52df145fe46a97d111a63e9446888d711b221e4980917f2be65da466488d910f223448078c6514ca497c4638b0327fe3bd49368b8118123d2c53d98d31182230ca1b98af2b1e5d44a318c55200e49f4be88c8711a633e466d8b3d21564e4459e8a6524be231c58193ff1dea49b45c08c091e9629ecc6988c1118650dcc57958f2ea2518c62a900711a2168467c8cdb11ae23649c5906f2f1e0a54bdd969b31ae57d4b198ecf2d9a3fcc4658fad0d4233a49878ceaa7232bb49c896752dc258c460896cd2fe63eb4c498ce919d662c4b11883f24a237f4bed53918c5a236443c8a6524be231c58193ff1dea49b45c08c091e9629ecc6988c1118650dcc57958f2ea2518c62a900711a25f4464388d319f2336c9c896cd1f5a62c4ba78d8320dd4e4653d8a65118e497c58193ff31a623044619437315e5ec47288dd127222d526c1c8d1201e319492f88c716064ffc77a926d17023d2ca318c55200e49f446b846119f223346c18d991ba2232c5a98c112d9a5f74bf990dd312659bcb11506f9702299492f88c716064ffc77a8a7b31a623044619437315e563cba888cd19f249b46048f4b11ae233caa688112f6241bc12586b30d5e3bb47ef57bb919a231c67c8c091702336c46b91332cda5d3c7d696cd2f565ec4b23824b2b865eecb8f82fb183d5f4646188cd118e235c2308cf9181223644608d9f09d20ae44628aed11aa3324884964b087e5fa43889301307a0fdcac8959b20964c9c4688c55076a50ccb1e97d10b421f6c60e8375265a3d1c59e9708af675ecc4655771918a4e2c5c08b3d20995536468900f18ca3154a31900724fa307466d88d718225b34aa68c272fe633a4675938d312610cc85c9770a667231c46b88cb2bbe4ccab7fd8e72dfd5f16bad88caae132e04532925f118e2c0c9ff8ef514f6)) (q (ReplayFast.packedGroup 6 0x5cdca19563d91aa58f446588cd11ae538446c98991c22235c159941f118a5f4446088c33166234c3ca889f114620342d093350ffa2324aaa856d0e22365442e88572da2598c30086032f165e64b8d9564a66b2364c4c8e1111ae58f446888cd0566507c462845f2292232c46395c32fd24cd4125817b305a013c1fb9839282a5074b25937d1b4a36cc6d68451285257e47bb8de9097212ac208840511c60ef46ef962b11923be46e44ddf8502377ac59d8991c22235c159963d1196233422f9149118e570c99a804f07ee3c12b1ec8d53132384446b82b3283e2304b1e96d3118958f646a97d13132235cb1e88d308be232446c879511223844c59930d91b219cc986563d91a22334b1e88d6b1332354be888c131325aec9e188cf11a62364a7c87550ffa1e0c78d85a70eae4b4cb8288c8a787626446688d711825f449e188cb2d763c0ca7088c2a787626446c88d52fa21e0c8b988c8ad772324be888d72d76231aa70c8c702f653828f0c8d92b964332c4cc8d7118e62646c991e1119a231c12588d73132233c9e1846b2266307c532925f16064ffc77a926d02f6332446a97d111b258644698795190e31545c08cdb1182230c53d98d3286e1684c578c092b1a563c7a590692ea249e4b23900719f2366446491732eb2235c46691e1118e6264467846b1b3233e48998c5511825f4446c96191186302460f8b8114ca497c58193ff1dea29ecc699437315e563cba896472f5649b47a59279200e05ec1258cc911aa234c3ca8c8711a2336c43c917316aa39449ca8c59285e42ac8a6575996aa23145778b5d2eb2616cbbe938b2f1a635c79d81d918264374888901cb1332304b0c88d92fa2234c3ca88d529f21d5c3aa9899119a4ccc963583783b25042963d7d111b2586446988d5118253e43ab875511864b1c4645899b1322362963c8d92b963fbc84451e1afa22364465961911a61e5446a917311914eae9259806a19b1c4446c90890abe43328b9c8d9112219cc8b95433ab3650cab5dc2b9119a13a446c93412fd2235443c920b281219cc6bf88caa8671e54a19561991922344be888d92c32231c15c88cd09d2232c46b96bb26821e549d594092605586646697d111b2224446384e905725fa485b88d4accb33a4675938d2cc9492e92588c69d7733a467598b108623aeabd9d84b2f6556466cf88c52da62302aa5d6672f9940fe1598455283e40fca3653bb81b24eeab1ec45f2c793aee41f8ebb1e415aee46988cb0496235c23096bb2a960ae4ac8961923c20d7c96350ab919612ecba7911123065024855563d85664bd427491492c7957761ef805105665772be8c8c72fa24c5c46457d1afa22322becc8d30ffa23643c497d8aa975aec97a954aae2b3074b8a57d191aa2364be88e11119a231c46b8461221243e41fb983731e260dc46b88c708c22364be88e11119a43e466483f7221233e443c8b8114ca497c58193ff1dea319466d88c128123f346c9825126663b84aef93c1226244dc5a99905314e2cf4b6996cf29865d445a388c515de5adcbd8938b1b3e51dcc22989f1ef65614643922d183a5b047fa92b514fa5f0c86d8e4d1cca316c93e8c692a793f3646c8e111182230c7e694091182555446c4fcd918a367ca0f947711a641a446789a12f9963c6c788e11119a235c7e688c10ada235c4638461119a54a443c87110c5a412c84a86732fd63c64b6288d30ffa4ec48f1921b32293f364628d9f26ae268446956c5a1f2230415c95912d8a592c7e6852b2bf94d5e4608d9f283e234c3fe91e2b06f235c46384612fa2384446690f907ee4424c1b9357118260dc46688d92fa2384446388d7228623146f188d3276226846438b0314ca2bb47ab88d1201e3154664952919f22e0492f93ff1dea49b463288c314f65c5cac797512c3e62545c08a6524be231c58193ff1dea49b48a18aed1eae23144608a7b2e2e563cba8961f306e233446c97d11c22235c6f188d32762321ca948cf919b651bc97890951182230ca1b8a7b118a18b43888aed11a2403c62a8cc911b221e46328a650ce65fac78b8dd12b0a401c93e96b318123042c4ac8cf317620448038c09212a5d6c93e9894ad67230c62a88d118ca5acc4604de391a2118446690f92a52230415c95911afe0ed418e8443305a592caf88de311961144c1e83d50ce64c9c7699552a28760dc468900f18aa235c463846111b25f4470888cd21f233241fb91092a5233e45c08a6524be2c0c9ff8ef524da319466d88c12716367ca3b8fc311a6321c4678c1d118629ecc6989a1276250dc408972518124254bad958f1e965d44c5d900724fa62545778dd11ffe3044bf98c27284e450cbf39622b12b23643398c5511a221e45c08cdb11821c4431697eb2846450cbf996cd312a5ec2c1bc8d1201e315446b88c708c22364be88e11119a3324a948cf910f22e04532925f16064ffc77a8c6519b62304a04983711a6321c4d098ad219223145768f572ae6577cc8298a7167a553cba89585200e49f4a9f9127052a0acc1ef805131ce5ffcb135573960629948648aed1eae231431688c10e22236443c940911ae231cbe88e11119a54a4230983711a62684c568c8711a2403c62a8cc919f22e0492f93ff1dea49b46328cdb118629eca1b85a12e2e563cba8961f2ae62e04532925f118e2c0c9ff8ef524da) (q (ReplayFast.packedGroup 6 0x1184925925f16fe633c77a94532ea2321caeb83f519b6231457796731c2e4e2ca0c9585119e30747ff978d057e0adca4092ed181262ec59e8fb311aa332485d97772a7e43ac7659387267638f4aa893832ebe508cc09928f1d4d441e46b97a7220e231a98bd317119149de46a9277119a234446b97a707ea3e1480988c69f0b230446897a71f0a137c46987fd2f52230ca889277119a233c8598f37214d3a9e75390309f0b235cbd39107118d49de46b97a707ea5e0c93b56b598125ad293fd00f24fd463e235918ea17b492c85e58bba01e5bda8c7c049231d5e0ebc188d72f4e441c463578391825ea446197a709c25444bc188c8a4fb5fccaa8536784ba12dc9b353ffa4be4ffc46358b7918e4e8cc5b581399e6604a92eccf124b93a9e6788ea6a50333c4c0953f999f24fe292cccf924b15abeb579280a00f401c94057dfafbe49f2819d6af24f949feb57927ead6b5ad4819573bae76316a734ce6911915bbeb7788c89f1b3e34469514fa29e235ab42d685119539ce73988c8af9b5f344695773aee6231a6d1c6811b4549be93798baaf535e9c46b97a9220e231ac22d845118d5ea6bd495d72f4d5ea6bd388d7118e5ea44658f85222e233c46b97a92c7a232c907977b11ae5e9c1fa97a924ee2dfc4638a6524be2c0c9ff8e052ea258f4465920f296223145768f571efe633cac28f85222e5c5460e88cd11924c5c59e8cf91182137cc208c8718aa3024b66979b11ae2d5466d983318b23b2caa88ed911aa4d4c9c39665251643646788cc92cd1445e46b920f118e445c97154b19196235c23083f5283252c4a2a57a9918e235c23097a707ea43e446488c711ae5e9cb1e97a91182544427084df2f0635cc4668a7d131a1c6438f93170b5a5fbca8498c127021924a7891911b25630646097a72c7a5ea427088cd0b5a231c98b84df190e2dfca888a6524be2c0c9ff8ef511ae11841fa88c515de6304c41941927163d5c46790692e4a6104b83958f1812315440087f92ea2518c803950d09c25444b39550d91aa590c532925f118e2c0c9ff8ef527163d5cb92958f2ea23154bd39883183a33e4b1e8cdb18225b34613979b2a1a554476c928b21b233c46649668a3232024b339190aa1b58f45328ecb18b22cf4a865665b1625c84b3257d199be4e1c6664edd8b563b72b1ed63d11ae364c463563d918e58f446b91072f4d58f646388d12f4e230427088cd30824c5c46454f591a222043c394f4af4f232446388d511b25e9c70888c12c7a19ecbe888d710f2482c230924510462094a2f922b30b6111446284570c5a509446c867b0c964332a12d42523c15e9e46a88d92c7a19ec46097a711a2235c7c788d30572231cc5c955511895e9e7c788d305725e9c8cf4f8f918258f446c867b2fa2235c45385ad1f1e48ac4638461087d467e46188c12c7a1c0c46c867b2fa2235c463919f11a215b495f88c5219623528cfc8c3118e467c6448a65118250dc53d924b24be3fbca418b55167a2d1c5ae8f352c425c4446388d708c23fbc46588c12c7a230c2cf88d90cf65f44c37824b2b8650cc46a90752a524424a0a969d10f25a3c9808f6d111a221c9bf88d311421b7c15f949f267a592c4628603209d5c465bf971111b2235cbe8963d257e2bb458188cb118a63d460996951dea49b4937958531c633e4381867b19b6235466493a524d23154b7d979b1812420c62c8ecb2142509cc588f47270e5b84869519fad1e235295fc46131724afc834919ead1f5f44b1e88d90f2a229cb479529118d3fbe46a88c12fa2230cb1e871d11b222447f7859f0e0619ec46b88792876234cc4c915d2fa258f4a1d88d311b221e4461889111821c0c46b8d9f20f2234c15c88d930de50cc80597e9118d41e646288d10c5a1e0c2b6907920494576bc1915d262a231c4628461293d409681297b4b13323643cc8823201558f6464963d119e2364c4c97d11182507c46287112b22234c3ca880924ce15b43fe966311aa23642b6871121962174340867f2b961ce4b24566391a623042d59662a4cf5f4493398991c22235c46888cd118e118446a9529221243e41fb97371dc2232c907901eab235644a0f88c511b2626470888d71afe231aac8c8d5119a499c06e98991c22235c46582b92b224844468541fa4ce2364c4c8e11119a5f4446b88c71b3e507c884845508c24eec46982b711aa3f0cbcf87951dc2392c43c9409254d499e46c98991c222334be888d71186499c46290950f064d5ac89cc1d2f1a644c79050959192499cbe898991c22231446688d7283e0adc15f845511a2231c23088d521f25e7cb9b88cb26fa4252933c8c32c7a233cbe888d9118223247f792670f065564aa588d929c2626470888d71afe231aaa5d54b11a5499e4638b8114ca497c53d88c1118650dc9258ef5167a6134ba8963d183a233c46c88d731323844a708d7f1812321c5a397d1119a234446a95291192118487c973716aa2d7443c8cc9049605ec67c9267317631548038cdb1606366479a98d31ca25d84608962518b242ac8504d7f9192233446a88790c5a118487c95290496230438882b92d5235fcb25903528124bc4c2c852b269619aca0a54e191b2230446588c90ce65384aaa88d4a9c3235446897d11196232446398991c22233446b84612a5243e4b9bc8d9112219cc43c930d1f36) (ReplayFast.packedGroup 6 0x13b4c588e7d11aa236446586731df623148a484ed244e6354461956918aa1e24b9a982b1c5e60baab4d8d51186204473e88d9119619cc46a8efb118a452427688d7199244ccbc382b3052a30249ef949d170229ec9d18aed1e863bd4c82975128c618b48078879078a44c45a98c8719b655a4922955d086e5da4af997432b9e4e9cbb58a670b425d6c3888b032fd65ebca1194feaed7336c46b8b81167a5daaab4ce7d11b2232c33988d51df6231446b8cc922665e1c14a8c0927be52745c098d514f64e8c5768f431dea6414ba894630c5a4bd4807913116a6321c66d88c32ad24ea49f981772af258b4ae78b3d26865dacb188a6728a21c44ac38f46aad3235cc6a88c3102239f446a88d9119619cc77d88c5229213b49138cc9226630249ef949d170229ec9d18aed1e863bd4c82975128c621e48988b53190e336cab490b70f3e209496993d92cce14dc8e994790ba2299c59e976ab163307cbfe96472fbe62c462a87892e6a60acb4093030b724ea4a9393f32ba646ac0bb8fa12af258b492193e72bca50b43d59176b16354fc60f8a7b15da3d0cbd58ed92fe64e4caa896312cd262c4b868b032f5d5dae8078c65306a3d0c9a196312ed6514476c976731be63ca8a4d7870566235c14a8e7d11b221e41e2846126824524bf4844328de5574b168f9b307a40d49d49327287e573cb4c95e502e25c3aae7c375248537965a993a31e86379477a99052b9d3796a9f97ab1db25fcc9c995512c6259a47aa8ce919d64e3441f95baaf075e0ca2854ffa9fe514663298352d9a5142ab1c7e10fca4c026e7c1d726fa3e246e751bda01e319460491bcb1ab635446983b709d2558ac6ad8d511aa39f446c87951bca45cc9994de59bca527412884ed2bbe45aa6f2ce7d1196635477d88d4b1ab030c128949d31aa4aac6f2941b03ae0f14b788f8926fa09fc8cb4de5a93a63540618e7d118a23546f29332aebb18b46198c352eba55c43bd8f9c9bcb236433988d72bbe3edc6f286c5216163568078c651606030c73e88d9293a2e04465867331aa307466488d719b6498c11a988d308a627c64393df078a00fcc628b3d2c6a5d3c7729279319a5d4496f949d26f2134c26d84ed046a235c0618e7d11b21e24b408f1b26063da296fcc55306a54fcb3495512fe65eac6049646a4c7232c73e88d511ae118466d88d910f23324c6a8c1d119e2c0c8988b5324c619cc8078c65293a2e044628aed25be321c59e8ee5319a5d4493791df09da3024b2396bd18aa5a04b6993a1111e222453396ef1e9a3d5cbef93432a7e58c49c98e772fe65544baf96692a6a599471f56bd983a591c96f8c8715da519c467900f18ca2c0cc1a96bd2a7e5fccaa8975f2cd254d4674938d316231a4c1090b92d2260fa8efcb03119644c45a99263293a2e04b7882511cfa235446b92f5167a3b94c66975131aa49bc96f8c8715da519c462862d08c2336c46c887919923074339900f18ca477c9b3910921f254a4abf823721624c24b168eab1f36561c362809f2f9e4ea488f83672baa3d1c20a96911e024d0c091963114fa40ccbe197af2a7e5c84a4056bd95da519c4628fff2f5658c46c491b32d7a4d0ac6ac0c304a2119c028950107be63541598f5f205e235a7cecf9d2b0d46f6c1a965d28a14c36c1a930c9e3f554478f530daa7e4a2e9af928a9df7236433988910f2a3beca94930cb05f4f64c1757b391965ecc46b5481a56a5204b344f6991ae11849d496f1007e4bd47b491bd1d5644f4a5791a89e3739f446c887b293a4de4c4680c3046a504c3c484ed28da491470b88cf1e36169c2d5986b11a95f1ebe39286a4ff49fca9f95bf257259a270ecc1d24924e4c70e54f591a215b4a7a9502a7375fcc9cd9287a50e59a6b348d9d25013b668078c651cee5fccaa88ed92b7e3842819cc1d2f8640caa40d48124f93c6e3fe87891e353c7e78f975ea8a354fca28528ba5164962a28d28b2fe6496692c955128a2625a708cc692a6a3d4c708975e9c3b3874adf8d8923666382940d28124ba648ab89d35f2aa25c4c7a9575faebe4a3c92c925b1fcd5976ba8965ca70754d47a9581398125aba7a9d75f251e49647a9925ba4b6604c6649382ad5f3074b2393931ffe5abca9f928b24b23d4c92d92812cd237dcaa85451a8a2496a82dcc531c3a31a482d5451acd24a02b2ecfff2cba51426fbd35f24d631d463b938918d21f5c6fb591db23a635a82dcc5320b55ad659e95aea06730748198c092725520660e94812d6960fec1f95beaf073d54b18583fb00e4e4a749d58730b239847494e3fae7631a282dd05b1c7e60fa70ecc1d1c39416e62988d12a6a416cc1fcc1d307e233abd3c8c92f4e5e0c46588c730222cf446a97a911862304bd3910709be544446b9783119649dc27088cd118e4c5c7818c5514ca50dc53d924b24be2dfcc678ef528a65d4458198d316aa42f4b3992492b0a30747ff8c09272662eca0c8aed1e6a63d485d8ecb190e554476c95d719b63324b34928f27f23f9cba3928130263aecbe85419ace65e9cbd488c3220e230427088cd0b3e235c463931709be234c40684612a220fd422a8e172832451c46790690f2e1e4ca6393150a6e3b72b39d7a72f52230cbc1910711821384466859f11ae232c93b88c7262e137ca888f0318aa299453d943716aa2c0cc6988d3101a)))) (q (q (ReplayFast.packedGroup 6 0x5734a2488d708c243e4467881127465ad47a18ef528a65d449378cc9190e2364a308ea91e862d5459e93429d533b6462a87891dae5e0c8eb85b90f564b4c8fe95ca9db3235c23084bb02f653cc8d38cdb237a3b647548ceab19f52745c0967531aa29ec9d18aed1e863bd4a299751319e2354462862d11ae4bd471084bb30964aac73e88d910f22d540bd824b190e118466d84ed2caa57848d081d7019a2cf480893432afe42c49f7958723063d1c60491492a523e24a31964b199260f48de87b118a9388646a92f50496235cc6a88c31cfa2364a4e87951c4208d4c1b8fb5293a4bd471088d702f61184276989b231212ec6f94fb59f6a5634834977d30b64226066941326053ed62dc85b51f6a4222710ce7d11b21e5446a88792cea235c97a817b04966354461949d1c42233c776923f097660ec92283f907ee4c0c8ba9073281219fc34092d12822464ca52966709b610f421b85b927b259243a4932730f2443c84d8315063208249b9583b9cfa635446b92f511aa388491f84bb049652745c0967515da302466483c5118a05ec23090f909b6134cc1d94f325823e34a048dd69f1b235c23090f911b2230c4678a7b27463d0c77a94532ea23074b23824b1dda633ca31880d0f2a21e45aa8c8719b64c04bcb9227104a22344438f8d27b21d5cb3391e129124d742be8a6718aa45847a28f552cba49249c98e97043a084c962975d1e8e49fa74bc24b1bad48fe1e288d5118a18b4c6a88c3101a39f446c88792cea235c97a817b04961184a4e84ed1146595487c952922124c141fb8f9b20e60afc01a923f2752221c80893c92c9640d4abf90b1307a3a5cac398591d024c9ca348e0b2d8646547678e591d1248a4758929d0e51388646b92f52f0e3884955955c9c43453497a530588c243e41fb91a09baf235cae6836121e159d646b92f502f6092c23098d5118639f446c949d0ce62354b3a8235306e0f1401f8455309612ec8a7989b119e13b44088eed244e51146eb88d90ce621e43169305248a55749818f9b1d663eec3588e210ca64052982c46130b63e249828195282d375e6eb94e90116026c9fa808b078a230c83482bf1f12373c75b820527b23714a3c91d30ba25a7a9fad77d019a4fd408385a1276d626e12593b5019a46828a7c8d7097605ec8a7989b019a4f5ab3ace7d11b2235443c867325ea235ca4e88c50c5a4aacc25912509da59d4922955d086e4c0c7cd8eb329de3eec35486b1264e405485686512b1159d646b949d1cfa4bd446c867311aa21e4462862d1df6612c89284db09a6118425d817b29e6469c96092ab199213b4c6a88c30496539c4678eed102229ec9d18aed1e86632477a9131190e2e0459e984d2ea249bcb3a8e2d0b721d5cbc191d328f231542e890b91db159d69d18f4331923bd459e984d2ea249bc77d88d90ce644c4b3a862d11b221e433997230e22534ab3aca672cea3b6462a87892e6a60aa85cca672ce9534e71094d29db3403c6329835183a3024ba89647119e235c2308cdb2c6246f49c98ceb271a3b647df90b8a24b2364a9491091f3641cc8928e20a9cf5e1cc4d5837819260da97ac8d731aa230c73e88d9293a232c33988d510f23bec97a94e709da385c46792572cda315292bce7d11ae2364465867311aa21e477d92f5293a6354a7384ed1c2e302411a8c87199239f44658efb201e319489898d514f64e8c5a99257293a2e0459e9261319a5d449379835183a591c46188cf1022236443c867319b65d9c53385a12eb6530cbf990b92d6e375c73991e6afe754fc59e97ab1db25fcc9c995512c6259a49a19423311244d2bb3cc1d201e3194465913131aa29ec9d18b5324ae336c46b88c3293a2e0473e9261319a5d449379647306a5d9c6c492f31c7246ccb7c8ebf27565142bb3d53f2f563b64bf993932aa258c4b349767268559b6b9a9782aecf5d9c9254e1788aa00fc11a83c508c2236414a903f1c2e0accbc3966d2b364914a5f977d1f3657cc99395cf26464194b999184a9cf115401f8235078a230c46c94e72a524424c5c88cf1f3654dc83482bf10224ed47b78ffb21d616842e885d50ba645a43539208a5eb235473e88d9119619ccc6a88c325ea233c6f28c552e6a5e0c6648e7d11b2379462a8789293a2e04c6a8a7b27462bb47a18ef5320a5d4460492f5183a591c46188cf10224f7ca3188d5118a18b446b88cb1df6403c63288790ce62d4c643846121f254a49818f9b113e228c44497df1cfa2364339939f2db55f7ebef953f2e5e299c2d0975b0e225fac9c797cd2bfa41a4b25572fa262635453d949d17025cbc7a18b3d26855cbeb9788d71cfa3bec8078c6519b6635453d88c3293a2e0473b97f32aa23d4cb3495352ece31a47a2973b167a5992bc1c8d90f1221e4276946d244e2094c174de5999239f446588d51df6403c60488d927be52745c098d514f64e8c5768f431dea6414ba8946325ea307446188cf1022231431688790ce644c45a98c8719b6379453385a12eb61c44bf5942328a258c459e93429bcb403c632983527463d0c77a99052ea22d4c6f28d8925e638e48d98ebf2df25e0a97acc091cfa23649ef949d1702635453d93a315da3d0c77a99052ea2518c46a88c50c5a235c4658efb25ea403c63288790ce644c45a98c8708c2336c461829505665e1c8998cc92292) (ReplayFast.packedGroup 6 0x39f446c867325ea234443d88d30f1243e4bcb93a911aa235c276930319923bec63293df190e2cf48988c53293a2e04b698ee514ce51b406188c32cda30244678c1f207e44cc159914d15da49e4c668f4d2ea25ff2a36c8d525ea2344b698a67167a234c73e8efb1dca236443d867327421e2487c97971112223c9d4946d104a235c2769303199231949ef8cdb190e44c4629949d1702489c834985b15da3d34c2697511812518cbfe966d2dde599c4618a7d2c9a5a2c2b193e304a258c4ad595012d9a1aa460e900716a64e4ca9f97732b7e4ad4634905b24d65d7a913c8d525ea2344b698a671cfa23643398b3d11a63bec772887b27421e2487c97971112223c46b84ed2606332463293df19b6321c8988c53293a2e04604922715da08d481f985b119e307415f82b72cda5bbc4618a7d24f24f8c7db924b26fa61345a99751268658c47ff9393200e56fca9f9668a44f39f446c92f511aa234c46b8efb21f213b433988d110f61e24bcb862d273e3024b698a67167a3b949d08889111e4ea49818cc918ca4f7c66d8c872262314ca4e8b811e9a6134ba89463244e230cb4582511b2658c4b7796cd200e54fca808c1d272656fcb345739918a5ce411a803f207e616c0dc94c1119e41a4bec966d2b02230c1288fb71b9a3e2404f8db11b6a4d3ca43575faaa25d7abfec8d708c2336c4678c1f2ffa44cc14a914d2c8e574c5a997ab2d824d0c803935f2c6254fc78f566998d249acaa8975f2cd254d49c48f46aa03235c23082952a02574caee522791b219cc43d88d30f125e5c44793a928da209446b84ed2606489c77d8c6519b6321c90c966d27b21fdc3fd88cf183e3b5cb219133052a463cb2397ab2ba65b0498650f9999239f446988d51df6319446c93df11ae118466d92f511a21e246438b3d0ce644c443d8c53293a2e0487c91092a520fdc9818f9b315a41cc44f88a3111250849c590692c762314576862d2da64e84772939f224a299cc668c0916a63d34ba898072b094e2ea4e88d51cfa234c46b910908c243e41fb9073284223643398efb25ea23443c4887b2a5262b46648c6519b6321c59e913118a62e049c5949d11aa39f446988d72212118487c83f720e6508446c867325ea234443d95291f3622243c493031146227c77d98ad199231949ef8cdb190e2cf48988c53170218b4b6993a11dca4e7c8928a6716a66334ba88c092b0a58c49a18b0327fd4e2e4628aef046a4e2c9bc803f317240fcc4d90e9276a519c4618a7b1f12233c5a98daf1b6a094c93095af16063cccbe68db11e16384cbd783c92ea249bcc8e94ad30255616ac296cd200e54fcb5782b32d125074c1684512eaa54bc94556af919e3074b5796ef272633a4675938d2b7e10cca5b9712acdb234c46c86732cd93b965818ee4ab03234c061958122b6230a97ad2f511a60ae497a88d301a213a41db8fd8a5eb4bd446b8d9f1cfa2364a4e92f501a213a496888d708c2635446188c5057243e488497e92c9623541fb918d307a4bc4ab188790c5a3e6c80888d708c24bd427482b92c96231473e88d92fd24634a4e80d125a2235443c8f9b1d4260f4993862d25e25aa422890f907ee3324c6a8a7b27462bb47a198c91dea0edc66d8b8122622244892888f18ca2d4cc82900f27ba0c74af893eb2ea249bc4678c1d1fe60f548e292f51cfa2364a4e80d109d24b4415c97e911ae235443c8f9b2be20f547f9846121f20fdc462862d224a592cc1e92f1231a5aa4228982d31aa26843f3831d264e4b441db90b11f8a3e8c8758ed31cd21a9c860943d24714716810958b0fc631548e298352eba2cf4858934318123f14b189393048a3ffcadf94ad2735404646590111e0a55fc9f78d772f0e3a04c2c87b120ea4f847498e611d4a3a748ed91151d164a5a858d57f2162616435386a127a94bd646b846119b6635453d93a31cfa2364a4e8b81190e4bd4125817b2cea2d54b5a88d51c424aacc2584bb319e08d48a7989b167a13b493083c5007e1154664904507f2557421e90732792504ca2297651e165d44937924526862c0cc5b504591ae092cc25985b057e3e249be90452731633e46b92f51c4212ecc2592ab1cfa236446a887931aa29ec9d196752d6a2d540bd824b190e118466d88c3293a2e045768f431dea514cba898cf078a539c66488cf24de20448d383f92aba41cc7c48eb3006a4f2459e9343248a502433f92d12826572cb4291111f7610dc8de944518aa5b0c84e87550f5e475a8d3d8d51186235c97a817b1c4212ec95594e7119e204453d93a32cea5ad4a4e8b8115da3d0c77a94532ea249bcc2588d519920f14c6788c50c5a39f446c887916aa092c643846121f2469ca7984db09a6573483487550eae1114a9395cb089a3e9441292d327b23eec82e8eed043a084c9be8b3d27924d0c76c8c552ad61eac96195e49ddb635446192f511ae092c0bd84bb2556539c4678eed10220f14b3a8e7d11b25a1486891932cc2388c7678eaf22c2368c8b3803b263d3e9673e88d911ae4bd40bd8e2109764aaca7388cf293a2e04c6a88c314f659d446a8aed319e1184a7995cd0eaa1d5cae588c520d2549c222984b078a21e49808fa52ed240d4c1e8fbb1f7e4c9c75b91c520e65afa922d2450976236443c8fa52ed231548de96171b7a5d3aaf2d5e522ed4c7e98f9544ab9b)) (q (ReplayFast.packedGroup 4 0x92cc2598772de25ecac3bc8c330ee502433f868124e6442cc1796670142208cbcc873923fa5604b0e944931425a6421e93c92ab961de46c887b11a61e2423088cb02f661dc12588112f065164783856320d23b3ca1a90f1218208749be93c92d85578673e949d2bc254a4a049300acab3bec6048cc911aa321c46991311196092c5aa8e7d11b24bd4468887b18a652745c084ed2caa5784a9481d903ae2cf47c48cdb11ae1184a0e93053172592c81a8eb3019a5bc44628aed307a4bc441494f51f8a230c53d94671e86299cabf93ef2d6a4984a2993432b0e3a043d3975124de597478b95bb18ee5bdc5818f452a7e644c70e92bd2f4255449c14efb91ae3bec27697871cfa236497a88d111a61e2489888cb04964534981955d014249ca77dd7872262232ca4e930511ad44c673e88d90ce644c497a88d110f6314ca4e8b81167a235477d84e901a250849ef82b92a5260b4af78c652b263e6cac588d719b6223c444889f1b3e44249a0941d1992231457683f708a218b4b6993a1273e3b948928a67181263345a98f4d2ea24d0ca3196312d9a401c7868c1d27264514a97975524d6233c63496ef2b7d49ae93597c69e1b0ee406897871e1a5fe277dc8d51cfa236433992f511a221eca4e88d30f12235c77d90f909da5e5c98193a92e72) (q (ReplayFast.packedGroup 3 0x3bec27480d12ca64b448c581d925aa408477d84e901a2501446b8efb0fca1f7c73e88d909d244c4465949d01a2462cb2981d925aa5fa496892f511a221ecad288c511aa412c8c093a904963f14abf93712b0e4dbc786846102f64c14a0e964b230635dc9e495e32bfa5a6483a8e6131b1408681087892b3659c2786cefb09d244c4465949d01a2462cb2981d925aa3c3277dd1311196092c97a88d11cfa2364a4e88d30f123bec467965511ae1184af0823508aa60dc834844521125df2af0d5e1118941a683482bf056e56049be941aabc344c44658e7d11b24bd446888d30f122354b2a95e111ae05ec2308efb119e) (ReplayFast.packedGroup 0 0x2324bd38e7d119a52744634e7d918e527473e88d925ea234443d91311196)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x44000001000000040000000000000000810008020000010040000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x44000001000000040000000000000000810008020000010040000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x44000001000000040000000000000000810008020000010040000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [42, 52, 77, 87, 100, 107, 174, 204, 230, 234] 0x44000001000000040000000000000000810008020000010040000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 21 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j5.mp hpred)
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j3.mp hpred)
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
