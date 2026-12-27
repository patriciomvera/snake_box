import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1a233c6588f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12581a))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1c23746a89d)) (.fork (leaf 0x1021f43a83d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xda1ac32863)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ba3544a855)) (.fork (leaf 0xee1cc31853) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xda17426845) (leaf 0x610a212422843084)) (.fork (leaf 0x1622a453889) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x16a2744a893) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xbc5712e0)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ae354698c3)) (.fork (leaf 0xda1ac3284d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1822844f891) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3c43c8750e61c630851062)) (.fork (leaf 0x11718d) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1de39c678c7)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x1b23544c859)) (.fork (leaf 0xfe1dc39867) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x15a29416825)) (.fork (leaf 0x1e22c456891) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x2023c4768b1)) (.fork (leaf 0x13e2744d88b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xcb58f240)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 3 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 113 [115, 117, 121, 97, 81, 49] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 7 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xf21a432829) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19226444809) (leaf 0x110619430))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x17e2dc4b837) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf21d439865) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1da2b45582d) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e23a472869)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x12be50278))) (.fork (.fork (leaf 0x10aa13) (leaf 0xc3d802fe)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1e636c69893)) (.fork (leaf 0xfe1bc2782f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x4e01c)) (.fork (leaf 0x1c62ac51883) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x14224446889) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xb355f2bc)) (leaf 0x1f62fc5d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1f636c6985b)) (.fork (leaf 0xfa1ec3986b) (leaf 0x105603262))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xbe15c27847)) (.fork (leaf 0x1e62d459893) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1e634c59873)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13866927e))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xd2d9e33a)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 5 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 0 7 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 9 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x19e32c4784f)) (.fork (leaf 0xe21a433829) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f23dc738d7)) (.fork (leaf 0x17e2844f88f) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1c237c6d89f)) (.fork (leaf 0x18622c41803) (leaf 0x10de14266))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1ee2e45b837) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1b235c69857)) (.fork (leaf 0x1e61cc29833) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x18620c21803)) (.fork (leaf 0x1762b4558a3) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1d239c728a9)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xc05792f0)) (leaf 0x1822f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1e635469893)) (.fork (leaf 0xde1ac3384f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023fc60881)) (.fork (leaf 0x1822844e891) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ea39462865)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x1d239c728e3)) (leaf 0x17e2f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1f63746d89b)) (.fork (leaf 0x1ee1dc33857) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1622b41882d)) (.fork (leaf 0x16e2d459893) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xcf597242)) (leaf 0x1131c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 4 5 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 8 7 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1c234467851)) (.fork (leaf 0xda1ac3182b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x14227c4e899) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e639c728e3)) (.fork (leaf 0x15a2444688b) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x17a2ec568ab)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1f23646b859)) (.fork (leaf 0x1ea1d432855) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xe214427811) (leaf 0x4207c0e81b)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1de39c6786f)) (.fork (leaf 0x1722644b889) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xd619431843) (leaf 0xc758730c)) (leaf 0x2023045f8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ea35469895)) (.fork (leaf 0xf61d439853) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x6704e)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1ce38c63867)) (.fork (leaf 0x13625449883) (leaf 0x139842))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x11b806)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1f61ec3983b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1a233c2884f)) (.fork (leaf 0x16a2cc52895) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1422744a81d) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xd65a5348)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 6 5 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(prev h 10 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1de3446784f)) (.fork (leaf 0xd219c32849) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x10f1dd)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x2023c440871)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1e61ec39853) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722c454889) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1aa2744c895) (leaf 0x125e44274))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x11d80a)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1da1b43584d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023fc7e881)) (.fork (leaf 0x1c22844f821) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1da39471865)) (.fork (leaf 0x19e27c4788b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1ea3cc6a8d3)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ba36c6985b)) (.fork (leaf 0xee1cc33837) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x620bc1682b)) (.fork (leaf 0x10e1b1) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1762744d893) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xea1a432863) (leaf 0xcd593242)) (leaf 0x1ca31461845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(bitC h 45 1 1 (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 8 3 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1c2344678c9)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xce12423843) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x2023846e8d9)) (.fork (leaf 0x19623445883) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x17a2d4568a5)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1c23646b859)) (.fork (leaf 0xea1cc32855) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1da2b44682d) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x12de54278))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x11f88e)) (leaf 0x10d1bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x1021c428831) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x5a034)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1d239c63867)) (.fork (leaf 0x1a228448889) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xb5563234)) (leaf 0x1f62ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xf61cc3585b) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xba16c2684b)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1422744d895) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xee1a433847) (leaf 0xd4da2246)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 6 1 (by decide))⟩,(bitC h 30 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 1 4 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(inc h 10 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1de33c4784f)) (.fork (leaf 0x1d21a433829) (leaf 0x12689c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x17e27c4b88f) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x13224444809) (leaf 0x134838))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x1ea3545a895)) (.fork (leaf 0x17e2dc53897) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ae34c4b857)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x19222424809)) (.fork (leaf 0x1da2c4568ab) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f23a4738c9)) (.fork (leaf 0x13e2644b893) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x11e88c)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b635c69893)) (.fork (leaf 0xfe1bc3582f) (leaf 0x129822))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x5)) (.fork (leaf 0x1c22844e821) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x12223c46889) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xb155b2b4)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1021e43a859) (leaf 0x103e00260))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x20230440841)) (.fork (leaf 0x1762d459893) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0e81a02c) (leaf 0x1f63cc71873)) (.fork (leaf 0x17627c4d88b) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xd159b244)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 0 3 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 30 [29, 32, 26, 22, 62, 94] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 9 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0xf61ac2582b) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1f636c5d87b)) (.fork (leaf 0x14227c4e821) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e6394718c3)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x11462126a))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x17e2ec5b8b3)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1c23646a859)) (.fork (leaf 0xf21dc39867) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x114a27)) (.fork (leaf 0x1722844c889) (leaf 0x13e84c))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x120890)) (leaf 0x19631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b23544a855)) (.fork (leaf 0x1e61d439863) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xba14426845) (leaf 0x73066)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1de39c53867)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xb956b236)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x102a03) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xbe16c2b853)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ba2744a88d) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xd85a9248)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 2 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 11 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1be3446788f)) (.fork (leaf 0xe21a433865) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1021fc3d83f) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xee1cc33863)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf61cc31833) (leaf 0x12c828))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x640a813024043084)) (.fork (leaf 0x1722a452889) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1aa2d44a893) (leaf 0x125643274))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xbd5732e4)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ae35469893)) (.fork (leaf 0xfa1b43584d) (leaf 0x1288a0))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x14227c48821) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1da3a4728e3)) (.fork (leaf 0x19e2444788b) (leaf 0x13683c))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1be36c678cb)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ba36c698cb)) (.fork (leaf 0xfe1dc39837) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xde19c17827)) (.fork (leaf 0x1e22c456831) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1b627c4e89b) (leaf 0x133e604be))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x121812)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 3 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1d21a432849) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x107145) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1be33c4f85f)) (.fork (leaf 0x11e23445883) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x16e29c4b837) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b235c6a859)) (.fork (leaf 0xfa1d439865) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xba1540e815)) (.fork (leaf 0x1da2c45688d) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d239454869)) (.fork (leaf 0x1ae27c4b893) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xc4d82302)) (leaf 0x17e2dc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x1021c436851) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x5602c)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1a224446889) (leaf 0x1388c0))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xb4561234)) (leaf 0x1762cc5589b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1f636c6585b)) (.fork (leaf 0xfe1ec3986b) (leaf 0x105e04406))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xee19c2b847)) (.fork (leaf 0x1762dc59893) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x140850))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x123896)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(prev h 5 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 1 2 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1de37c6788f)) (.fork (leaf 0xf21a433829) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x18624c41803) (leaf 0x10e615266))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x17a2d44e895)) (.fork (leaf 0x17e2dc59837) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ae34c63857)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1322240c809)) (.fork (leaf 0x1762b45582b) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1e23a4738c9)) (.fork (leaf 0x10e195) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xc157b2f4)) (leaf 0x17a2d45683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b635c698c3)) (.fork (leaf 0x1de1bc35867) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023e478881)) (.fork (leaf 0x14227448821) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x11018f) (leaf 0x13783e))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x1ee3cc738e3)) (leaf 0x17a2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x106a0b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xe615429813) (leaf 0xf61cc1d833)) (.fork (leaf 0x16e2d459833) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x17627c4d893) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x122894)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 4 7 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1e234467851)) (.fork (leaf 0xf61ac3182b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1822844f89d) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ce394718a3)) (.fork (leaf 0x15a2744888d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x17a2ec5a8b3)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1c23646a8c9)) (.fork (leaf 0x102175) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x13a26c0e81b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x10d1ef)) (.fork (leaf 0x1422644a889) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xc8589310)) (leaf 0x202304588a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1e61ec3a873) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x6d05a)) (.fork (leaf 0x1ca2d452825) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x13625c49883) (leaf 0x12163b272))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xb8569236)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1f61ec3585b) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xba16c2a853)) (.fork (leaf 0x1ea2e45a895) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1422744681d) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x124898)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 6 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 2 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x19e32c6388f)) (.fork (leaf 0x1d21a433865) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ea3545a875)) (.fork (leaf 0x14227c4d897) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x12622c41803) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x2023f44087d)) (.fork (leaf 0x1722dc53837) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1e61cc31853) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x12620c09803)) (.fork (leaf 0x1d22e454889) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x126e46274))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xbf57723a)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1b635469853)) (.fork (leaf 0x1da1b42682d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023fc78881)) (.fork (leaf 0x1c22844e899) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1da3a472865)) (.fork (leaf 0x19e27c4780f) (leaf 0x11762744c))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0x1ee3cc6b8d3)) (leaf 0x3703e0600b916c2a04c038)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ba36c6589b)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xde1ac1782b)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1762744d88b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xce595242)) (leaf 0x1ca35462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 4 3 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(inc h 8 5 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1a233c64851)) (.fork (leaf 0x10a169) (leaf 0x12781e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x2023846c8a1)) (.fork (leaf 0x19623c45883) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1ea3945a8a5)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1b235c64859)) (.fork (leaf 0x1ea1d439855) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x13e25c0f817)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1e23bc738cf)) (.fork (leaf 0x13225c4a889) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xce19431823) (leaf 0xc6d8623e)) (leaf 0x1161bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1aa34c62895)) (.fork (leaf 0xf61dc3a873) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x5d03a)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1de39c71867)) (.fork (leaf 0x340580a012223846010) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xb6565234)) (leaf 0x1f62ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xf61cc2d83b) (leaf 0x132834))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xbe16c2784b)) (.fork (leaf 0x1e62ec59893) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1422744a88d) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0xd5da4246)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(bitC h 51 0 4 (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 6 4 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 1 6 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(inc h 10 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1d21c434865) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x19224444809) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1be35c4f897)) (.fork (leaf 0x17e2dc53837) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xba1340e80d)) (.fork (leaf 0x1da2b45588d) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1d239c64869)) (.fork (leaf 0x16e27c4c897) (leaf 0x13c848))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xc357f23c)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e635c69893)) (.fork (leaf 0x1de1bc3584f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xd613425843) (leaf 0x7)) (.fork (leaf 0x1101a1) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16224447889) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xb255d2b8)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1b634c6589b)) (.fork (leaf 0x1021e434839) (leaf 0x131832))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xda19426845)) (.fork (leaf 0x1762d459833) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1e638c69873)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xd1d9c336)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 5 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(forced h 2 0 (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 0 5 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 9 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1101d1)) (.fork (leaf 0xe21b435865) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x110a1f)) (.fork (leaf 0x1c22844f899) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1e639c718c3)) (.fork (leaf 0x10f18d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1f63cc5d8b3)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1f23646a899)) (.fork (leaf 0xf21dc33857) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x106151) (leaf 0x14227c1081f)) (.fork (leaf 0x1822c456891) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x2023c4778b1)) (.fork (leaf 0x1b22e44c889) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xca58d240)) (leaf 0x1c631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ba35462855)) (.fork (leaf 0x1e61d439833) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x79072)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16a2644a893) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xba56d236)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1021f43d83d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xf61cc2d853)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1418d2))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xd95ab248)) (leaf 0x3943a86d0cc1963084504a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 2 (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 7 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 2 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 11 6 (by decide))⟩,(low h 101 [102, 97, 109, 117, 69, 37] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1a233c6388f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x12589a))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1021fc3d85f) (leaf 0x133836))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xea1cc32863)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1aa3144a855)) (.fork (leaf 0x1e61dc39863) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x2402803004003004)) (.fork (leaf 0x1722a453889) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1aa2744a893) (leaf 0x124e42274))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xbcd722e2)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1da1b435865) (leaf 0x128820))) (.fork (.fork (leaf 0xa212423809) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1c22844f891) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1111e3)) (.fork (leaf 0x13e2444788b) (leaf 0x115623444))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1ee39c6b8c7)) (leaf 0x1822e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1be3746d85b)) (.fork (leaf 0xfe1dc39857) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xae15429843) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622b448831) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x2023c4688b1)) (.fork (leaf 0x17627c4e89b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xcbd9031e)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 3 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(bitC h 48 1 2 (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 7 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1d21e434865) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x103145) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1922a444809) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b235c6a899)) (.fork (leaf 0xf21d439855) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1622b45288d) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1d239464869)) (.fork (leaf 0x16e27c4b893) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xc4581300)) (leaf 0x17e2ec4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1b2354698c5)) (.fork (leaf 0x108a0f) (leaf 0xeadce252))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x4f01e)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1de3a473867)) (.fork (leaf 0x16224446889) (leaf 0x138840))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x11a804)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b634c4d85b)) (.fork (leaf 0xfa1ec3585b) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xde19c27847)) (.fork (leaf 0x1762dc598a3) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x123816)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 5 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x19e31c4784f)) (.fork (leaf 0xf21a433849) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f23dc738b7)) (.fork (leaf 0x17e2844f81f) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x14624c41803) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17e2dc59897) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b235c4b857)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x12222408809)) (.fork (leaf 0x1762b45588b) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1d239c72869)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x128649276))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xc0d7a2f2)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1e635469853)) (.fork (leaf 0xde1ac3382f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2023f47c881)) (.fork (leaf 0x1c22844e891) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x10d18f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x1ea3cc728e3)) (leaf 0x1f62fc5e8bb)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1f63746d85b)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xe615429843) (leaf 0xee1cc1b833)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1f63dc79873)) (.fork (leaf 0x1762744d81b) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x122814)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 4 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 128 [126, 124, 64] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e234467891)) (.fork (leaf 0xf61b43582b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x14227c4e891) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ce394718c3)) (.fork (leaf 0x15a2744688b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1722dc5a8b3)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1b235c4c859)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x12f82e))) (.fork (.fork (leaf 0xe214426849) (leaf 0xba16c0e81b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3dc3f8780ef1d43985706e)) (.fork (leaf 0x1b22644b889) (leaf 0x13065927a))) (.fork (.fork (leaf 0xd619431823) (leaf 0xc7d8830e)) (leaf 0x2023045f8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1aa34c4a855)) (.fork (leaf 0xf61d439833) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x6a054)) (.fork (leaf 0x16a2b452825) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1ce38c53867)) (.fork (leaf 0x16625449883) (leaf 0x1398c2))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xb7d68236)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xf61ac2d83b) (leaf 0x10960b264))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xb215c2a853)) (.fork (leaf 0x1ea2d459895) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x124818)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 119 [120, 117, 115, 127, 87, 55] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 6 6 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 2 2 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1a233c4784f)) (.fork (leaf 0xd219c32829) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ea3945a875)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1141dd)) (.fork (leaf 0x2022043e861) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x2023e440879)) (.fork (leaf 0x17e2e45b837) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1e61ec39833) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x11620c05803)) (.fork (leaf 0x1d22c454889) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x126645274))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x11d88a)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1b635469893)) (.fork (leaf 0xda1942682d) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023fc7c881)) (.fork (leaf 0x1822844e899) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ea394718a5)) (.fork (leaf 0x13e23c4580f) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1be36c6b8d3)) (leaf 0x1f22e45a839)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1f63746d8cb)) (.fork (leaf 0xee1cc2b837) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xb615429843) (leaf 0xda1ac1682b)) (.fork (leaf 0x1101b1) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1f63d479873)) (.fork (leaf 0x1b62744d893) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xd219431845) (leaf 0xcdd94242)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 128 [127, 124, 64] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 8 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1e2344678c9)) (.fork (leaf 0x105169) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x2023846e8d1)) (.fork (leaf 0x15623c45883) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1da394568a5)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1ea1d439865) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xbe15c0f817)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1da3945686d)) (.fork (leaf 0x16e27c4b817) (leaf 0x13d84a))) (.fork (.fork (leaf 0xce19431843) (leaf 0xc658523e)) (leaf 0x1101bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ba35469855)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x5b036)) (.fork (leaf 0x16a2b4548a5) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1d239c53867)) (.fork (leaf 0x1a22c448889) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xb5d64234)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xf61cc3583b) (leaf 0x107607262))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xda1ac2684b)) (.fork (leaf 0x1e62ec598a3) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ba2744d895) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xee1a433827) (leaf 0xd55a3246)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(bitC h 51 0 2 (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 6 3 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 1 5 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(inc h 10 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe21a432849) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1be36c6789f)) (.fork (leaf 0x15224444809) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15a2ac5282d) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1f23a473869)) (.fork (leaf 0x1ae2644b893) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xc2d7e23c)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1e635c698c3)) (.fork (leaf 0xde1ac2782f) (leaf 0x1298a2))) (.fork (.fork (leaf 0xb613425843) (leaf 0x85)) (.fork (leaf 0x340380600a113826048020) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x14224447889) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xb1d5c2b6)) (leaf 0x1f62fc5d8b3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1f636c698cb)) (.fork (leaf 0x1021e43a839) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xba15426845)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x10813d) (leaf 0x1f63cc69873)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd1d9c244)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 5 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(prev h 0 4 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 29 0 3 (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 9 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x10e1d1)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x10ea1b)) (.fork (leaf 0x1822844f899) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e6394718a3)) (.fork (leaf 0x10e18d) (leaf 0x114621440))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1ee3cc5b8b3)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1b235464859)) (.fork (leaf 0xf21dc39837) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x1422741081d)) (.fork (leaf 0x1622b454831) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x2023c4778d1)) (.fork (leaf 0x1b22844c889) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xc9d8c240)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ba35462895)) (.fork (leaf 0x1e61d439853) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xda14426845) (leaf 0x7506a)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1ee39c638a7)) (.fork (leaf 0x13a2644a893) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xb9d6c236)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x104a07) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xee1cc2b853)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x13a2544681d) (leaf 0x141852))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xd8daa248)) (leaf 0x1b633c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 7 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 2 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 11 5 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1de3446788f)) (.fork (leaf 0xf21a433865) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x1021fc3b85f) (leaf 0x10c611266))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xf61cc35863)) (.fork (leaf 0x17e2e45b897) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf61cc29833) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1d22a452889) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x16a2744c895) (leaf 0x125643484))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xbdd742e6)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1b6354698c3)) (.fork (leaf 0xda1ac2682d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xd212423809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1822844f821) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x19e27c4888f) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1ba36c6a8d3)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1f63746d8d3)) (.fork (leaf 0xee1cc33857) (leaf 0x130830))) (.fork (.fork (leaf 0xae15429813) (leaf 0xee19c1b827)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ee3d479873)) (.fork (leaf 0x13e2744d81b) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x121892)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 3 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1d21a432829) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xae12423843) (leaf 0x112a23)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x116a2b)) (.fork (leaf 0x13623445883) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1ee2dc53837) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1c23646b899)) (.fork (leaf 0xfa1d439855) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x13a2540e815)) (.fork (leaf 0x1da2c45682d) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x12d653278))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x11f80e)) (leaf 0x37c3f8600bf16c2b84f03e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ba354698c5)) (.fork (leaf 0x1021c434851) (leaf 0x12a824))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x5702e)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ee3a473867)) (.fork (leaf 0x16228448889) (leaf 0x11de34270))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xb4d62234)) (leaf 0x1f62ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xfe1ec3585b) (leaf 0x106605262))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xa213c2684b)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xd45a1246)) (leaf 0x1ce33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 1 3 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 10 3 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1be33c4784f)) (.fork (leaf 0x1d21a433849) (leaf 0x12681c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17e27c4d81f) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1be36c6b89f)) (.fork (leaf 0x18628c41803) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x1ba3544e895)) (.fork (leaf 0x16e2cc4b837) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ee35c69857)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x15222414809)) (.fork (leaf 0x1622b45588d) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1e23a473869)) (.fork (leaf 0x10f195) (leaf 0x12964b276))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x11e80c)) (leaf 0x17a2d44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023e460881)) (.fork (leaf 0x1822844e821) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x11518f) (leaf 0x1378be))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xb0d5a2b2)) (leaf 0x17e2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1be36c6989b)) (.fork (leaf 0x1021e43b869) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1722dc1c837)) (.fork (leaf 0x1762d4598a3) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1b627c4d893) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xd0d9a244)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 0 2 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 9 3 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1a233c48851)) (.fork (leaf 0xd618c2582b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1c22844f89d) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ce39471863)) (.fork (leaf 0x15a2744680d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1ea3cc5a8b3)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1c23646a899)) (.fork (leaf 0x108175) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xc214426811) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1822c4568a9) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1121ef)) (.fork (leaf 0x1722644a889) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x120810)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1b235462895)) (.fork (leaf 0xea1cc31833) (leaf 0x12b826))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x72064)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1ee3bc73867)) (.fork (leaf 0x16625c49883) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xb8d6a236)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1c23746d89d)) (.fork (leaf 0x1f61ec3583b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xea1cc2a853)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xd7da8248)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 2 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 11 3 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1de33c6588f)) (.fork (leaf 0xe21a433849) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f23dc798e7)) (.fork (leaf 0x17e2844f897) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x14622c41803) (leaf 0x10d613424))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x2023fc4087f)) (.fork (leaf 0x1722dc4b837) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1e61cc31833) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x14620c11803)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1d239c728c9)) (.fork (leaf 0x16a2744a815) (leaf 0x13b846))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xbfd782ee)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1e6354698c3)) (.fork (leaf 0xe21bc3382f) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023fc70881)) (.fork (leaf 0x1422744c821) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x104159) (leaf 0x1f63cc6d8d3)) (leaf 0x1101b9)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ba36c6585b)) (.fork (leaf 0xee19c2b837) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xb615429813) (leaf 0xf61ac1d82b)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1b62744d88b) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xced96242)) (leaf 0x388350660c818a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 4 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(bitC h 27 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 8 6 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1c234467891)) (.fork (leaf 0xde1b435863) (leaf 0x12789e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13583a))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1ee39c5b8a7)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1f23646b899)) (.fork (leaf 0xfa1d432855) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xe214427849) (leaf 0xee15c1b817)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1422644b889) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xc758723e)) (leaf 0x118a2f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1aa34c62855)) (.fork (leaf 0xee1d439863) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x6604c)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ee39c71867)) (.fork (leaf 0x12e25449883) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xb6d66234)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1f61ec3985b) (leaf 0x1328b4))) (.fork (.fork (leaf 0xb215422815) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1722d459895) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ba2844e895) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xd5da4346)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 6 5 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 1 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 10 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xf21a432849) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x17e27c4781f) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1be35c6789f)) (.fork (leaf 0x15226444809) (leaf 0x110619268))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x14227c4e89b)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12e82c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x13a2340e80d)) (.fork (leaf 0x15a2ac4682d) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1d239c54869)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xc357f2fc)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1e636c698c3)) (.fork (leaf 0xde19c2782f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x87)) (.fork (leaf 0x16629c51883) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1a224447889) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xb2d5e2ba)) (leaf 0x17e2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1b634c6585b)) (.fork (leaf 0x1021e42c839) (leaf 0x1318b2))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xea1942a845)) (.fork (leaf 0x1e62d4598a3) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1e638c59873)) (.fork (leaf 0x17627c4d81b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xd259d338)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 5 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(prev h 0 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 9 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xe21b43584d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x101147) (leaf 0x2023f47d8dd)) (.fork (leaf 0x14227c4c821) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1e639c718a3)) (.fork (leaf 0x11318d) (leaf 0x114e22442))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1ea3946a8c5)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1f23646a859)) (.fork (leaf 0xf21dc2b837) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x109151) (leaf 0xda19416825)) (.fork (leaf 0x1822c456831) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x2023c4768e9)) (.fork (leaf 0x13e2744d893) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xcad8e240)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ea3746a855)) (.fork (leaf 0x1e61ec3b873) (leaf 0xf15db256))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x2102202402803004)) (.fork (leaf 0x15229c52889) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1aa2644a893) (leaf 0x13a844))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xbbd702de)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1021f43a85d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x20238440861)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x9611421803) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13d673282))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xd9dac248)) (leaf 0x1181cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 7 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 3 3 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 11 7 (by decide))⟩,(bitC h 36 1 5 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x298a17bcd8f05ef364411cc7e7047308e453842f59ae20bd60008d7285e7319c179c67318d1009e531802781de009e01380f485d301d4037402f94de00be142802f805e0a3215ecbd3057b2f54159c58f14d102462d58091812229aa150cc590543091c62d413f98ee04fe63c813d94ce04f609e813f827e0a8653582a18cfa29e214acc67052b2b04634427f992609f60b38a6684f7321413dc24b190d03262e980c9819229b2076cc4501db310c076cc1701db2aec60c40eb985a03ae0758c2e8017002c076cc3f01db30b4076cc2f01db09c4076c00b01db0afc076c2e301db30fc076c0ed04f72fb413dcbfd04f7303c13dc00b04f70b8c13dc29704f730fc13dc0ed04f7310413dcc2504f7309c13dcc1704f7306413dcc0b04f72fec13dc2f317d509c660082719572300a076cc2f01db30b4076cbe301db2ab45f2400b85ea002e076800b85c6002e5ff800b857e002e5f8800b857a002e5f0800b856e002e5e8800b84fa002e13d800b84fe002e14a800b8542002e138800b80160ace79382b39e4a2d82005c00b16dd09c61388b7c85430a845c34295852a2e5213fc27f174909ee13d8bb484fb0acc5e140ed85c603b615f80ed852e03b615b80ed857603b660980ed982a03b660080ed980603b65fe80ed97da03b65f780ed97c603b65f280ed97ba03b65e580ed977a03b6076827d852609f613e82e9973a0ba65cf82e997320ba65c682e982b22e2a076cbad01db2e9c076cba901db03b417442f585c60bd615f82f5852e0bd661482f598560bd660b82f598320bd617682f5981e0bd65fe82f597de0bce5ed82f397a60bce5538bd485db3064176cc1705db3004176cab518050bae17582ed97120bb61218b8a85d709f45c642e98c2a298a171cbf305c709245fa42bf852e0afe15e8bde852f0afc14bc2e3052f0a5c174c29305d309f4174cbaf05d32ec4174cba905d32e74174cb9f05d32e64174cb8d05d3054c5c542e385762efa15fc2b717990af615e82bf85760afe1598bc0857b0adc5e742bb976e0aee0018bb8856f2f1415bc245178d0ace13d82b3852e2eca13dc27f04f709ec5d1427f852a09fe13f8b92852b0a8414ac29517090a8615082b385660ade79282b79e462d7a159c00b16d90a861388b7a852f09ec14bc293174109ee13f827b84f62e4213fc29504ff09fc5c14295852a0a5e14b82a19e460a867908b5c852f002c5b5429584e22de2149c27b052709f45c7427b84fe09ee13d8b8084ff09fc149c293052b3c8414acf1f16b50a4e0058b6884ff09c45bb427d84f609f65bf827d84fa09fe13f82939e3a0a4e78d8b5684ff002c5b2427d84e22dca13dc27b04fb09f413fcf1f04ff3c745ac427d80162d9a13dcb7504e329745b8400b94b22d8a004c00900172c3c005425980120966586800a84a30024128cb0b0015093e004824f9612002a126c009049b2bfc00540078012001e56c800a800b0014003ca99000d092e002824b952e001a124c00504932a540034003800a000e549800680030004001ca910005091e0008247951e000a122c001048b2a3400142438002090e54580028483297c120ca5b150908fe52e823f94b22a0a11eca5b047b297c540422994b208a652e8a7e844f002c113ca5500110896005822594a20022111c00b0447293c00442218016088652680088417002c105ca490011081e522800a840b28a40054203937e002a100c7f3000d07fe3f8800683fb1fbc00341fb8fda001a0fcc7bf000507de3dc800283e71ec400541df8d16001a0eec689000d073e3428006838b1a0c00341bf8cc2000a0d7c5bd000d06ae2dd8006835316e4003419f8b6e001a0cec5b1000d066e2d78006832b15c400141898ad6001a0c3c569000d060e2b3800682fb1594003417b8ac6001a0bbc561000d05be2af800682db157400341638ab6001a0afc559000d056e296800282b3149c00141538a4a000a0a8c00702a3148c002414f800e053e2908004829b001c0a6c51f0009052e003814b8a3a00120a4c0070293146c0024147800e051e28c8004828b000c0a2c5170001050e00181438a2a00020a0c0030283144c00041278006049e28880008243000c090c50f0001047e001811f8a1a000208ec5050011046e281800882331404004411789fa0022089c4db00110426128800481f7093c00240df849a001206ec24b0009036e124800481b3091c00240d7848a0012069c241000903461008000818707fc00040bd83fa000205ac1f9001102c60fb8008814b053c00240a382960012050c1490009027e0a38004813b0514002409b8286001204cc1410009025e0908000812b047c0004093823a0002042c11b000101ce052800480db028c002406b81420012034c09f0009019e04e800480cb02640024063812e0012030c0950009017e049800480b701b4000405980d6000202bc06700010156032800080a7018c000405180c20002027c05f0001010e02d8004807b0164002402f80ae0012014c0530009009e0288004804b009c0004023804a0002010c0050043008c003401f800a007e0108006803b001400ec01f000d006e002801b803a001a00cc0050033006c0034017800a005e00c8006802b000400ac0170005004e0008013802a000a008c0010023004c001400f8002003e0088002801b0004006c00d0005) (ReplayFast.packedGroup 6 0x113675e844d889a3afa2fccebd0bf3110c75f44fb89f617e677485f98b563b9a27dca7709f50f6678483d984b23c2a1ebcf1107af002478943c1857a0f0660883c187b20f062f583c1857e2fb215ec3d7057b0af41e0c27f07810af62f58bea84ff2f4c13fca6904ff2f5413fc2bd04ff12ec530415d82ba09fe13f85f994da17e634a8c9282bb29940aecc9302bb057453d42f79b220bde17b85f994f217e611d8d8e836306c453545f394ea17ce25f85f3847a17ce3fb88e68bdf29a42f7c9f70bdb19c437c45eb97c617ae0478be48bb7310c2edcc450bb719542edc64f0481175e6ef85d79be6175e6fa85d79bca175e6f385d79bb2175e5788dce8ba709042e7c249047d09ae118826b84d608222e5c0010b97096c2e5c2110411150637f8a6886ef29841bbc3770a830dc42a0c5410939171641782408b8304f42e0c08f0b831c940d845bf94ee16fe4ac85bf967e256a2dec88514e516ee37b8a688b730ae42dcc2b5047d16de53785b7889a00ba2dace350b6b38dc2dac51d0b6b22fc53945b393c616ce5a489ea86530b5c194434d94f60d36228834c8b630cac2d8c0d7066116be11b83f88b5b1abc532427d84fa16b634a8a6c8b57282c53445a394c6168e31385a383361686319824081f729bc07dc28d01f700bc07dca7701f70f9407dc3dd01f703ec2d0c0a1047d111621f8445888a2a1a2c9c60714c116460198a64808f011c533458f8812163e205823e8b070f142c1c3c3045109ce53d82738ff609ce1398a708aef29cc2bbc88b0aef2cfc446419b94c6066e313819b8336188a2bac88714e515ce2548573875e127a2b8c95514ed15be328856f8ca62a222b5c9910ad726342b5c98b0ad7263c2b5c2410ad7192c2b5c64d151115a6752856993263a9a2b3c8bb0acf2304120456594ea15964778565964e23c2221c44314f5030653180c18112030606080f48ac729e42b1c22f0ac710242b1c4010ac72b141fd456194d615860998561838e06ca25fc861097d157e536855f8d22157e37587708abb13bc53a455b8a0e261a2acceef0ab3134c77844fb9dce13ee77484fb89f615664fd8a728aaf29b42abc79d0aaf1b9c3ba45518f121dc22a7c9950a9f2664544454b89b6278a015c02b14dd15062c48a728a7f0a745384539999a338a296c6350a5b18dc283452b962618b207bc0f714c514a64478a728a4f2604293cb4113091496531852583d203e2291c6910a43199c331451f9da2147e1278ed28a3b38d428ec3411c6d146e752851b9d4e146e4ce851b933e090228cca630a3307b407c451781f2298a1b2c9e706cb2cf44f6409194ea02461b2809195ea0d82047c08f0123024453145159c12387a126ce6f049b0934738450d9de61432079ca6301e707a4079451394ea144e16c83608a231cc4535450f94da143e2e8850f946a1dd2128c2511df914361288efa89ff13fc539450b931a142e4c58a88873324941ccc39914e1141e50a8507941e2a22282ca310a0b2854282c7a1148d140e2df85788a0319b4120436386c629d227fc2ff09ff2b7c18044fd9d4a13f62068ea689f73b9c27dc4b11dd1094677b825184a23be227cc6ed09f31bac11e44ed8956278a26dc85d09b5137e3b984df967a1de226ac4d514c1137657c836289b7216c11e44d9835213660e7824089af0d8453a44d58c02135658f85fe847308e453c44cd86ca29d2262c3e1098b2b7c1f144c385820da2260c3fd09832b941ff44bf90be08f225dc07b09771644539448594ee12161ee848587ca12160508485881208fa132c265090912e603a84b980ee12e64fc8a72896f04ec1fc44b593f22792259c33f09670cec11f44ad93f212b64fe82fa895724f4255c93f0479128e1d4849e893b1814530449b9466126224ac89f0929126647c849991ea2a2224bca75092f0dd424bc36305cb0b9424bc2e704511256451824089271824530448584ba08a203bc0770df1120653584818992120604381b088ef03f423bc0ff047d11ce5358473899611ce04581b088e31f2c238c98f12ad11be170846f85be08a20ddca6b037706ec237cac7036d11b61ba8a6083fb29cc0fec88703fb07f4445446b94ea11ae23482cb859e0b2e165822888d329d4234c25f068d119e16a846785a608a2232c2a508cb0aac11f44619e323ca217ac2f51af9116617a8d7a88af0bd46bc443785ea35da218c2f51ae909ee13d8c90885f09ec647442d84f63232215c27b191510a613d8c88827f04fc6414423827e320220ec13f18fd106e09f8c7c87ef04fc63d42a1854231921fac2a118c50fce1508c6087e30a8462f43eb854231721f4c00b18a90f661718bfc87af0b8c5fd43d185c62fe21e3c2e317ed0f0614b8bda856f0adc5e543a5856e2f2215dc2bb17790bae15d8bba85272eb4149c2eb05270a4c5cf43a385d62e6a1caca5b0b250e4652f85508713296c29c412b94b204aa025ca5d00950e161bb838591fa29d210fc21f070b1f3453b435d94ea0d76474835d968a23b21a9c9f906a71634381434f94c60d3e046834f872e03ba1a6c25708750d26424834990a60d2653a8349871e0d821a3c37106c50cde53a833790ae0cde48988e6865b1774196ca350ef50ca616d8228864f29c4193c451064f08dc14c43178c820c5e3218a8886230914188c5850623212c2bc430f81e6)) (q (ReplayFast.packedGroup 6 0x29da26fc4df14d9029e12480a687f30fe453c46ef8dfa29a2372c6fb14d11b2e3808a688d931cbc5354007800e1eda35ac6b514c90bee17d8a728d8f00043e0424f849e2712362c95714ed1b064c08a788d7f00143fa46bd903629c2071c0e314c10dae1b58a7486d30da453a436786ce29d2300c60114c11ade3018a608d671dd453646b18ee229b2357c88d14e51ab64448a728413000410446ab911629ca2b6c0030ad91a7e4128a708d3b2074538469b91e229d234bc8e914e90f761ee8a7685f30be453942fd85fa29ca17fc2ff14e50c0e1818a7286030c045394695848a01ba070c0e114c103960728a60850b0a145374283850629ba347c8ef14e91a361f28a7687b70f6c53b43e187c229da1efc3df14ed0f8e1f18a768803100453c43ff87fe29e21fec3fd14f106160c28a6680bb000c02e417982f22992331c2470cc506d60da8a6a836f06dc53541b3836629aa0dcc1b914d51a2e4738a7485370a6c538428d851a29ba145c28b14dd1a261438a6e887710ec53d468792b229da342c95b14ed1a0e3558a648d031acc532467f8d5a299233ec95d14ed096612c8a4085330a6453846798eee29b233bc6f914d119864a98a7681e303c453140ef81de298a314c62914c518b612285788c47188c531462b8c56298a312c62514c5189e3bc8a6c8a13189c53144138ee629b2207c76f14d90fce00485088577103c15dc413150d00d601a8a6e84e30fcc138c2710577313415dcc4f0577311415dcc43057703b415dc62d057709c415dcc4d057703b415dcc430577311415dcc4f057718e415dca63057730bc15dcc330577307415dc2bb0cc33004330c0c9180518b6530862d820a18b6531862d985a18b6619862d983a18b615d83d198020f4660180bb8bc202ee05d8a7484e318b4138c3d104e330bc138cc2d04e309c4330c3d10cc330b4330c6770cc318b4330c6610cf30aec33ccc1f0cf3301433cc3c70cf317ac33cc27f0cf30e9433cc2eb0cf3183c33cc3a30cf32e5c33cca9f173119de1e88677985a19de316867794c219de60c8677983a19de33082ba84e3305c138cc1d04e309c415d4661980219860578c028cbf29b432fc7890abd197653a865d91f619762e8835c8cb7286c32dc6e70b6509ee53c827b899e09ee53c827b827609ea32cc0c50cb302fc114465794c2195e3c286578b1a127232ac16114cd0d8651b8361946a0d82326ca630c9b07b4326c04101dd19261d9822881eb03d4531429d916e0a7645e8a88845729c4115c29904570a74115c22b0c8700f411f460f8c1e2eaa1e8c3d1186d13ee27d8eec8c8313ec775462d87a230e213fc27f17ad17ae2f58be68c4329ac310c08d0c4307b40d8461d86ea29ba156cde5055b0ab46f346179a32185e39e8d1a8c2b38d430ac8a51c6d184e002823e8c1b355c306c1e71aa917a669385e99a5217a668c85e99a3617a668685e995ae34122d7c8b9151115363948a6a8a7729d429dc3610a772acc1b54289851229ba22ec7830ee1115622e845594e211564d8845588aa29e2297c23708010fee09d83fe87d329bc1f4c28d07d32a7414443c184360bea1c0c21b14e5011e02383818a9a298a19eca73067b12cc19eca73067b0b0419ec37106050ce61b9833987020ce653a8339897e0d72176c2c106cd0b8e53b82e393f20b8e4fe82e394e60b8e10d83dc857f0d9c15fcae906c1039e53080e781ce0afe54e80e2857b29dc15ec21b057b12a41ee41f5899e06c20f5ca3b0a75079e0f381eb83d607d60fa8a6683d71e8c53141e794da079e0f381eb83d60af653582bd8f4a298a150c5a90c450a7e14f8a70852f29dc14bc3af052f11041ee429587f629e213dc45f0b5d04fe121852e81f329a407cc70101f32cb437e40eb94d203ae4fb80eb8cd21be2074ca6301d30c3c074caab01f1033e19e80cf86722a1a005c2950017184c005c27b001704fc005c2b7001731d4005c2a100170f04005c2bd0017002c067c297019f0afc067c2e3019f3154067cc43019f315c067cc01019f0bb4067c0e9019f300c067cc01019f3114067cc43019f2f4c067cbd5019f033c075c5e914c103a65ed80e997de03a607580e9980603a660080e9988a03a662180e997c603a65f280e981d20fa63068a6281d72ff4075cbeb01d72fec075cc1101d73094075c0eb18750af615e83e998160fa61f4861581da30821e0c3e9078303b41e0c3c10c2b309430acc3d0c2b002c62b461382ba327214accb1052b32bc14ac613052b327c14ac2951941184e15b861398e2184e2118613885e0fd60ae8c9a856f0fd415bc613056f0f4415bcc3d056f0adc30ac3c1184d184e629861387a2184e61b8613985a184e617861398a2184e6228613957a310a1e8c2b707a3308c1e8cc2107a30bb415dc293180d0ade14982b7857a3032149c3d10527184c149c61505270adc149c2bb0527183c149461584fe2f62309c5eb17d1183e309860f8c1e18565318615974e18562a68ba88c2729c4309ca670c272ea4309c049174d183e5d3860f808e2ea2304cd630c13001c6b246079b3a181e0028d9e8bff29bc2ffcdab0bff36b42ffc5ff0c0f098c53a45ff9b5617fe1398dac8bf317e42ffca630bff39942ffc39d1cc517e673185f987323992226ca6f089b11342fcc5f90bff29dc2ffcebd0bff26ac75f444d94ca) (q (ReplayFast.packedGroup 6 0x1aca19eca73067b29dc19ec21b067b0f7419ec68d067b028419e47a7896227923d2c7c70afd1e8e566843a8c930ec432447918f361e463bf84de8f1f083c1044779846a08223bbc1a70eef069411445ab842608220bccac902f1112e537844b8436112e2258284878329cc1e0c4b1078327dc1e0ca77078329cc1e0c2cb07830dc41e044b18b5612c62588a768eeb29ac3bac12f0eeb071c0da47738baa18b213bc27504ef09dc114477192721dc649d823c8ed729bc3b5c8fd0ed70df4539421f843e29ba38bce3f0e2f390438bc51d0e2f38a438bce0d1c2d12f653c84bd880e12f625e8400827329e409cc4cf027304e41fc40e380f2038a386ce131c551c067098e248dff37ac70046fd9b7e3752304cdbf1bb517fe30485fe8ceb347c69a460f9a3e34ea306c51f1a11181e6798d088ba733cc68744298852338a0aec15d197d16566528cbe8863057465c441b994a32e21d2c2f7074b18346f642f785ee0e963038dd685ef0bdc1d2c3a50837106c218c4311b0d0bde17b8dc0874b16541d2c3a50ba71c346a645958aaa16563808d368aab148c2aac6ff1a41148e28f85238dfa342a28fc51f0a4719d467a451f8852147e3078ce488530fdc214c429199d0fde0ae83f787ee32ea174c24505d30044174c46705d105761f5815d82ba329a22ec16508bb29b422ec15508bb05ac22ec45d14c90ae615c851f905a147e41b851f856a174a281c85d0a071604281c2450a071b84281c5a50a0513ee12384fb927613ee375852288c728f43d54461947a15521d0ca3b0b2901361d0804c825b118c096429385261c5a175c29305d730cc175c2eb08c3147c62543eb85260fae1f5846188c230d2226c44d09f517e62fc84fa8e27113438947698bf21c4a3b3cea31d611d767508eb08eb73a8c75747579d423aba3a9ce851d291d3e7428e928e9b394c22b47479c6639123a0ce311c891cfe7198e428e7738c472147359c123882399ce0b1c3d1cc66f08df68e5f378c6fb472d9bc637e2395c42d1b950bd66a082f48e53350c17a47259a2e34aa390cd151a551c7e68b8d2c8e3b33ac67f400b8016336a38cc00b19b11c5e61983ea85271c5c149c29318111c5e6028c1e87af3c041eb442f9dfe0f5a211cf011e090fd677f8f0484e309c466143a384e23302005c2710017002c66242b7874632a2138c71704e30fd4138c42f04e3108c138c271056f0adc6394717874632b238ac3a319550f5e78183d684a33bd412844fb9dca13ea389cee309f5190677086408e1f3b7c320444d9d7611322fcceb9089917ae75b85ea88b33ad422c44579cc2115a21bce5f086d093672e824d849a17e62fc8e68849b093473a460d9ba6181e17b8dbc885b3634216442b9b1610aa20ecd89083917fe6c2841a85ef10c417bc5ff05ef181c17bcd8305ef0bdc6c946078c0e36822ffc5ff1b5d0bd66a982f487e335441f843c79a9e0f1a304cd4b074910c6386843188621826304860d9a9218363068d588c1318246b3470d9a661c0668e86ff9a0e1bf6678867599c2183e6658429996e0fde0ae8ca287d73124175415d8a3e05760ae83eb88520fae1fb83eb98d60fae62383ea82bb057464a451f986211866028c1a84ff2e6413f43d9972e09fa1ebc46107af0f5c1ecc3d91e1d0f5e1eb8f1688c3118428fc51f0c1f0f64786451f87ae3c52226c51f089b3b3c226c44d1d89147e28f8ed88bd717ac307cecd0c1f113476145eb8a3e3b5a22cc4590bd73b2c2f5c44d1d81116628f8ed488af115c22cc5f91cd9115e1268e78886f10dc22bc5f91cd510de1268e76885b10b421bc43708af0bdc6cd44378c0e36a2216c5ff1b6d10ae215842d885a10de17b8d98885b181c6d3442b8bfe36d220ec41d085710ac216c2f71b2d10ae3038da4883b17fc6d9441b8836107620e842b85ee365220ec6071b45106e2ff8db085eb0bd420dc41b083b18346b0441b8c1235ba1f8c45907e30fc420dc60d1abd0fc63048d6c878f115c1e3c3c707e318346ae43c78c1235aa1d2c437074b0e941e3c60d1ab50e963048d6887470e8c1d2c42d074b09c41d2cc6f08390e8e0ae8c9885d70bac1d1c42b0747106c1d1c3f118d90bae0ae8c9684ff0f1c13fc5eb04ff09fc175c3a505d70bac1d1c3a30c1d14de33a8a68877b14dc1dec03514c10ed61de83b594f20ed61da86fd926e29da302cec70c0b115476445b5927616d633485b58dbe198a1cece59073b395c1cec39d0b6b395c2dac37d1cb10e761c28a7287330e641cec39d14c50a1e014828794de0a1e07f8287807a0a1e085828794c20a1e14385b5870a18122d7ce350b5f38dc2d7c5b50b5d15fe000857f8fee15fe3f087c08af309142bcc57f0af10f9653a83e585ba0f961c782be870327dc1c0ca77070327f41c0c9f907030e041f2452f94f214be263852e84d70004135406f848a01be054806f810e01ba171c9f705c5148612385208adf09142b7c08b00dd15ae4c5856b931a15ae2b7856a8df7091437dc0750df70b1c03745059432141653c8505943a141650f8505896e29aa004c0090a09099e12f826784ae099e13386fb866e29c237bc1e70f4d1bd64fb86f592722792199c33106672b9419943118bc60c4636c83108de70cd4379caab065d180e53086038c061bce58b84928de329a4378c7010de32c6437f44c5898a) (ReplayFast.packedGroup 6 0x29cc456c21b115b0dc4456c2c105f522ae09d81b88e9317a43a4cced19ed1d163a487458e8a090239cc38b09ad08ee534823b8d9a08ee39c80f8847308ec11c48a9909e22a6428823c9097286c35ac9f5109516b653285ad8d6a16b659585ac914f2b340c248a594e6229616088a5896613fa15ccde505730ae46f344bb82d229ea130c4bb14d1096e12d826184c208a2450c6e7114328744f1489d8dce29aa176ca7505db0dcc17642bf857e29d244ccc45113318e462143d198020f4660183d187a222662e38a6085d729cc175ce0f05d71474175489794d6225e2678897827606ca3b7ca6d0edf1b9c3b7ca6d0edf155c3b7c79d0edf2cc43b74895926222562cc868490d31dc4434c8690479224e0b28a6c91233aac448cead112315a4448ce991d35223e3e58240911b2994446c533111b1e4c33f488b84fe222e179888b996a10a22a1c543111714c409f488982aa29ea443ca6d110f104c443c679110f176427c48859ba2221653888859be622166fa8885855a22166ec88859b72370a261ca7509870dcc261483b87b220ee74f883b907622163b388858e2622162f5888384a2220e38788838a1a21b236ac6d514d110664c98419883229e243cca7510f3097c43cc37509bb137426648778f0629a2434ca7710d327d438cc7c70ae1002e179800b8e32002e43b800b9966002e439800b90d2002a43bc3a3001521ce0c58c9e8c0b29ec302ce7b0c0b0ed473e42f398ce0bce30282f398ce0bce63482f390e60bce1798a6890e704a4532460594ee181629b8c6887b3181453d427f90e609fe13f83d9877a0f62439ca6510e729bc439c3d910e700dc13f4805900a29ba1cec39d14dd21c61be8a6090db3c1c1eb4869856e09c2433c45107f1219653a886581722002431c9a510c7268c12046f3845e1bce19d86f2832b31140cac105188505660ca815982b208f2400c80114e9188e314862382c6188a19aca1d066b134419a4529962e14a2159c2b310c7163427f4443888629da0e7c677039f073c37747eb94d21fae3c987ea846708cc104437d90c60df61be8a6e90c72414539434b82120d2e1a5823e8c7b163c260463b8c7a18ee31d8a8890a729d4429c26d109b0e2c29d47ff9c0a1ffe70e87ff9c5a1ffa425c93113cd01fe03f807090830594536483d9d3e20f63b3883d8fe620ee755883b9d5a20ee27e883b9d2e3a6a3e1c7c30d8d20e6663883983323322414ca79105304c4414c40b0981209e65a841a904b29a4412c739104b162c14942eb9c2e0bae7148e3a852729a4149c6e505272ca437740ed852603b607682ea904727dc53448219b86376235dccc70d771aec66443538f260d4a40fca73103f01e440fc33f09fd062e663818b831633221a2ce35068b0d1471b481d94f2207614a881d95c60ffa40dce8b1d3520665318819811a03ba40bccef19ed205607f8a628acf38d42b3c5671c6d204e11a83f884df09bc409c2690451204604080a6901f00ec0c2440794f2101e74c840789fa101e3ab84079d3a101e75587f2880b101c20247ff8e8e1ffe38b87ff8e9a1ffe72787ff8e9e1ffe21b87fe822b19c45324111988a044662181118222045608a823e901b198c11e48099012298a3ecc7d91135202e13e8a64901307a4077407180e21a52403ce3f1c9d20166bf8805843a3602401c451087520061b9836282f719fc0bdc17b0d011ffe3ab87ff9d061ffe3f987fd9d1e1fee74e8eaa8feb0e4c29d47f38ed21fce2f587f384a21fce38787f387ea1fce286842e880b101454347f18e720902227c44f14f11fbe53a87ef86ce1fbe57683628fdb33dc68647a38f4629ea3f5c66b0ced113e202844f889e0ffa3f4c5810c591f9e53187e78c621f9e2cf86288fc7059453d47df94c21f7e2c687df8f2618023eac16514f508065358201899e080609d862083cb298c0f2c0c703cb079407741fb848207ee10081fb83f61982258ca0d096312c4539419f8cee067e0cf85408fa720d43e9c83115111f4653087d18c621f462c3849c8a2329dc288c4470a232994288c6710a2326ac342446d8a2229aa1bbc46d06ef0dd41bbc63106ed1d2e059874b816e08a210ec21f043b087453945c58b8a1d2e3a2874b8e921f422e2c7430b8b1d242e2c74b0b8b1d142e2c5c515111f4641982408f9f29bc3e7c4470f9f00cc14247cd836a1f3656181b68f93069c3e4c1a504ed1e9e25487a68f8b29cc3e2c2190f8b0cec18147c1881e1f0659886b28f7f29843dfc56b0f7f16643dfc5350c051ef653b87bd95121ef628587bd934e1a1a3ddc38f0f7702b41b647b98f361ee63d0850a8d4b066c352c5090d4b061c2cc45278a4e29e2351c6930d471a4411e41af8d4606be3528570800f06ac003c1af000d0eb61d687b9875608a22dbc02f0b6f16dc3dcc9ab14c90e56348852083ff1a140ffc1ff0ae101ee539807b80f60e523dbc9330f6f24d411e47b594e61ed62c587b58dde1ed60d786aa8d930594364c1550d932994364c7830d9309f4313459d88821e8a288c59d0a231ce4288c5110d932cbc36447a592661e923d9c4b10f6712a44f44193831a064e0c984b28b33263c2ccc991048115e62cc85788f6305943d8c1550f6329943d8c27d0aa11ebe1da87af874e1ebe1db87af94ee1ebe4fb89e480f701ec3d6c2b314c11eae0f387ab83c6)))) (q (q (ReplayFast.packedGroup 6 0x260e36d89e4930328d447e497f8cca19da35ac8430d6b286435a497d94d225f62c6897d8f2617ba4bcce4f086d25c64b88a7692ef29844bbc02d01c90336066822892e70ef414249718b3225c633786c492df19a433142bb8b0a0aea064c39306d902be05780c9819229824b6ca6312db03d44b6caa101ed17fe2ff874e92d715a453c4047808e299a459ca63116703d4459caa30a2d0936459824d9c9a09323a6c78914c118e63a68a74820f041c31cc63914c503ce53180f3808a03ca190c3211c451f363e68a6a8b2729842c9c49d0b272c442c949698ed625a647d896994e625a617c8969843629ba4b1c87d12c721fc2b841df83be09024aec01f12bb00744aecc4512bb310c4aec11112bb041c4aeca6112bb2264531495b94ee256e743895b9d16256e74f895b8ece256e3b4895b84a2256e436895b8a1a256e3878891912217aa4acc79d14c5096650282588827104c4accb390d61201e7168807900e10da08ec4fd023b146c53c411b823a046e08d80f492af37944abcaf11bcd0c6e18d8e2289e3298c278c39709e3011407b41b794da06de20981b78d6206de0f381b7967206da277c4f109df13bc4abca6d12af28e453a464f94da193e207864f964219e2082c1050c9f193c53044b1896229a22d3c6d10b4f169c3f4426384c629ba4aac0df047d0d2e71a834b869638da4a9ca6b12a7340c4a9c61712a33434691483d94c220f660c883c8ffb22c43fe48858bae2212408c4771021253e1fc894f81b20ffa169c85505a7216411e42bb90b20aee2d3862c84a70b4c129c20f04a7094c1194173805a0a12080c10102e7040c0b9c2bb08ed025604a8173804a05ca2f4cd290bd317a44a7cd031a1914fe162853f899615ca14fca71053f0a7c29fcae10a7d25361dc8778929714cc09f469794ea1a5e424869791f61a5a4a3cd19128f1d1468d45f394ea17ce2f9868a928729bc4a1c28912872b6c3444673888229ba094c1290ce719cc532494181121a52055c0a9015702ac114440d881a2506212894194f2250611f8941933a23a249bc9f9104524be71f892f9d5624be727892f9d3a24be21b892d91623a3a495cadb05fd24a653c892988a60fe2493ca79124f114c1ff4417882e249e4c98a78924b1794492c5e3047924860778921956203c248eca6d123b17944824919943a27ba48ac16114cd0cbe198832f95c20cba10ec21d14dd1d363fb874c921f29cc487c303121f2a9417e482394e6208e48788238436208e4118a768aa329b42a8c6a30aa1243e539890f86f60c0a482c127120b047c482c90514d915363ce854c91e323c453b490d811a0cc2485ca77121727d4485c93111e1242623282888f5b1e143d6c58d0c01098613087ac920f218c483c003047d24163c189058d461ac247ec6db11fb27e44f748f18d8a23c6595867c91df1b9c477ca1b13dd23b600188ed868608fa10fc6db14d1049610f8125852e29ba091c1250247048c476ca6511db29a4476c78311db1b6c475c9f90ced23a6001824091cf29bc473ca7711cf086c07d481593ee27ba19bca75066f0cdc40ac9130be71fe42f945e78ba2179e2f38815902a237a0daca6b036b06e40dacaa90369239653788e586f61f3a470c21d11c31f1c17d48df94c2237e01888df86f6039246dca6d11b7079c46dc1ed11b722743e048d191a229a246cc5dd14c5235649888d5943227ba40ac5d1102b177440ac81514c1234e04680f091a31b6c2f74537861e14de03080ee825304a429bc53714ed233e53a88cf89d211a2466c5e5097d02ee46480bb804e02ee2d8823e815f02bc05dc0bb14c51b566e786d59be21b566dd86fc85a329d4168c37305a30b443f741a38daa068e0d18a6a9197286c4f148c994c6232607e88c9810603d22d0c6310b4112b64fb84ad895a231e10d8a76918b29bc462c21b118b110414248c394de230e10a828c917f040445fc103150d22f616188bd846a1e3a37dca650df7110437dca770df719c437dc9ab0cfd012604586fa808f0124023c04714e113b650d84ec916f0dec537483d81da20f61f5883d832a30b23ffca750fff0b2c40047f394e61fce17c87f395e60bea3a6c91b0e9b177434543518ed60d461cc835186a21a6a302c24b0481157633c855d8c4e1576593855c898729d4261c4c30c0b2bbc176452994e614a629486ac87b318141ecc3d91079181653b860587b2181674f86058ece181644887f2873b0f641cec39d0c0b18143a6cdf50e9b381c3a6cdef0ffd101e1ec84068e2b0f643f945f987b217e22ffc39d0e9911661ec8458849b0e7412642f385e61c522aac8050bfd1076402841c84ff0bcc13fc27f0aab155469d442b900a10aa395c8050e550e8e17983a2856f0bcc15b415d84fe0576179815c84e30bcc13842f785e60bde40282f784fe0bda306c2f30c1b09fc306452385e6148e13f8522874b09fc1d2c2f3074b20141d2c3a51c0110c613f843185e610c245ac27f116b0bcc45ac5551a6910a6179842984fe10a21fbc2f307ef09fc1fb43eb85e60fae13f83ea81db0bcc076c27f01d9147e179851f84fe147e28f8d0e8e3b002c38e476987b21da2226c3d908991c4e1ec87128bd70f642f547538c0a1d4a3a7c6050e9d10de1ce843688af0e7422bce5508ad22ce3028e809163181474148af8b9222be2e6823c915b) (ReplayFast.packedGroup 6 0x291653a8a458726290e0568368948302bc520ca63148330bc520c19507ed280653d8a01875e280627483fa907b132c31043eb876619621e8c0af07a30fac41e40af980202be60180af87a202be0578a628dbb33e436ecd0d1401068e0d186dd8dba29b251fc4371bb928f6056836694771b5c51dc6d9047928de53a8a3789d226521f5c3eb146f03b451bc899185d28ce0b08a3382d20b92014c029146700f414446058686181645d8604843329dc10cc23f043308642424a2f9bca28be2dc8de68baf37cc2ebc5d7145f3794517cde7145f280c517cdc3145f20b4517c947144f0f1c513cd231a71229e6f288a7914e379a161c2c304510ea6175824c857b29dc15ec3a9057926f625989bd8de626f619889bd810608fa4ccc2fb133301a418143f194e60fc62c68a26878f26f41e342f5937a0bd638f82f59a260bd617a83f19a4e0fc639583f19a7a0fc639883f187e2266628a8999886e266639d89999bba26662ff89999be626663ab89999c0e26664cc87148aab26f42aa4a2b937a0fc2394c9bd0e5128a64de82f485ef26f417b43a5937a0e92513ca73144f27e42ba4a2194e6288611f8a218966288610a83008c0b181411f46e184c21b8631686e18dc229a2339c67314f50f6674b83d994f20f6621683d99d3a0f661ec8a218ece28867458a218e2a28867448a218ad23aaa4bfca6912ff16344bf4a1f94f2287e11b8a1f8a5e287e04e83f89233215c48c4a1380aa284e02c81b0942304ec20148858cf6221609e88859252299a3fec4c70ffb13444f547339b861cce6ef8733910a1cce39687339c0e1cce39987fd9c361ff639d87fd9c5a1ff62ff87fd9c7e1ff63ab87fd92f21ff63fe8714910b377c44244b5909212d2506ca35141b215c4f1486d9c2e21b6717886d8e8e21b62ff886d8eae21b63b4886d84a221b64368a0d8a1a28363878a0d8bd628367558a0d9d3a28364968a0d92f2282e71f8a0b8e2e282e30a8e22902f349c40bc5e9102f185c40b4419882e106620c823e876b0ed453d4a078e8a29a2361ccc70d871b0c6644a039bca280e41b8de694033494500cced0c0d219e20c886683bf05ec0efc1df0d0111262248a6e93733a944dccea71373267c4dc480394f6200e5658802825304a4534478b94d21e2e2c2878b8dc219da3bfc77f0f171e2c544490794ea241e51a89078242241e08f89078bca0cda433c417120d114653c845190ce11462288a01813a10024feca7713fb0a5c4fec44101430284346486790ce29e2290c93b0a4127ee09e84fa93db28d447749c594f2271609d89289387020445946df8dbe270e370823c938329c44e0c45f1383011414c49bf8cf6198a328c16514cd192e32586518ca2146a4decd47137b075c6a2427184e226f665a8cbc937737f44ddcdfb059126e675289b9881a3a9a4dbca69136f27dc33b480d8ee220324dac4e913670b3440046458cc219165a885708c7f18fc322c645048126c62e18a628c4716a431144b794f212de26484b690070edc401400d8156003236ec6dd14d126962ea89a58bb208f24d0c3991343244c1b5402794c6009e1c78026933b29bc4cec371133b086c017497f94d225fe4fc897f8f2625fe36f897e9333386c4ccceab133338b44ccce9d133338fc4ccc9791259265653a8995858226561c5899594ea265612a88949327170c3bd47019c761c0671e87018c2a1c06711870091632994458c53511610b26164899385ba264e5398991909229d2458c16d0b5922561b8836a911f02e443c466d94ee19b64fa866d8b3219b644a866d921619b6336888e832f2124458418f831e065e0cb84b2930329d44c0c8571303245c34548b193ea1e5a392c79d081d1c7e392871f8e3e22c668c88b19a3622c668888b19a0a22c656b8d02900b29dc402c9f70ae11ee653487b993ee067a195c00f06570054195c329065708c4195c38b06551e5e4f28797967627b23cac0b90ea707ec35846a594c61a963dc86a48e9f29dc3a7c50b0e9f2a243a7ca010d89115e22b8752883b115c3a743c7878e10721d1c3a319a909c61388cd68ea722c43a9442d91623a42215c42b085b2014216c42d1b9917862158dc8886f10ac6e340cd9ca210da065c0cb0199171e05785c78b8e298a2efc0af0bbf178453141d78bbe075e53481d78f2e075e0eb8a608bbf29942efc79514d107ee05781fb8bbe298a0c4ca69031329dc0c4ca65031319c40c4c9ab0313067c0c4c681031315040c4c18903f707740fd4971829225c2408c01f1021039653080e581fe039605580e4912b225453b486990d229da3dac7b514d10f064fc83c0926f21244c048238962208a092c7c7024902560c080948abb157453648db896224da37dc4470df51e460f488da8c6b170c31ac79b0c6b18d42844511888214423b9c6d90ee716143b9459d8f2229b2238c9f508e324c44f243fb94f60fee12f859c877f29e41dfc4c907f50ba62388a76801b00341744253877e094a45ec25d117b0ee445e48a7905a229e2dc88a7906e1812206c4270819172e1d885cb8586172e109826a8757229c53342d787560b5e16b85cb846a172a3e0c7c114d9211e36b88478cca211e34886628f4b211c3d2459585e61652071c0e314c113de27b8a7a8da3298c368c08101e90aee36882ba931328644f6498793f227a24c2ca1d13d1)) (q (ReplayFast.packedGroup 6 0x2b067438ac18ad22b023fdc7570ff51abe45186ae961f14e42e948b599da22d2286c92d0a1b3a2c286ce9d0a1b3a6c286ceab0a1b3aa4286c5eb0a191f763ee8b0f8f961afa552cdf115492c362e18b0d8f3a2bea585c1e70cf12bd623b896c880f24b420347258a36348a1c2c3850e4b0dc41f8464194ea1906160864186e20da22e7cc450b9f310c2e7caf502211436226850d88b21436128850d8c821436211850d8a1a0f5a137c26f1099043e4d28724821b310c086c10d021d0d3e1a78a628a37185c68244259d4a109675384258a3610962138425884a173a31fc0050c7d2c0e4908a6295772aec5314ae59a322b9668d8a91838e2a42521c38f14852b3e4b88acf93760e72490c08d124307b4490483b9d3a20ee41d8acf8ece2b3e7458acf9d122b3e2b48ace947b0e3c51e4aa7885a3a7215fc1fb057f170c15fca5b057d25be01b86008723011c1c8483195ca29d2367cde50d9f20c46f343e18d9e25ba1edc3e107b72c0c1ed49bb9bca26ee6f389bb940626ea4abcaa70c0110364cf840c8dab2a9436ac9570da92c266ec8af692b32c244acc0ad12b12c260fd8b098172103a582ca75160b19644ad4aff9a7a28aa20ccea5083310647534afb8d9a2bee3c286b295f33344550425b84b61de257bcdef15490d3e0f6834e95eb092c31f4317862e1662426ca75109b0b641394559886e15661e3855884e7213453a426384c609ce1398a7495e704d43104af1871e2bc632c82be95db17fc576c97915812bae7118aeb85722bae4768adb9be62b6e39d8adb95322b6e2ff8adb9c362b6e3ab8adb9c5a2b6a574c53919f1181629c8606868b38d41a2ce37068b0d143024ae5871e2b9606382be95c719042864ae19b8a3762302c8c10c092b7e6f78adf954a385a56dc92f0e292b6600285da95af34e41e34ad5982e2b565308ad594c62b566168ad591321832567ceab159f17ac441410f821e2a1a118c23104112b1605f8ac5811203ba560c757158324b43fdc7fb0e29137626e8a74951f3a94547ca8f1d4d2afe53a8abf815a21e24a6c2df12991c3e70c870f9c521c3e380870f8e1e38ea4b7c67b12dd2af6041896c8a7b0784187446188c214f2135c26b04512aee04689209573011c0744ab78f0629a23b9c5a50ee51bfe37e86fe956b29bc55ac37505092ace3e5895e953f2484531498393f2260a2f6ca690bdb28242f647eb9a321fae53f8d1a8f6b29a43dac7930f6b1fac3dac7b50481133654f84cd95f21332558c53311511f4e6f287d38fa6379a3ebc5350faf18cc30147c38fae1f0a557c2d9155f0dd43dd4aad86e2239a54ac68d152b0f8454ac4b115292aae3ed8aab905a1a72554c1e703712a9e0bb849c81d729a4075c58d01d52a7e1be8a9f91f60d8a54bc5c3152f174454f44cd86fa133647d84cc952329fc11f43439c6a0d0e1a18e3691db38d4476ce3711db0d14476c8ed0acd295653b8a558f962952363c7c70d8f1f843634a898492090253ec2c108d1266e54b849c8e730b2439cc8490e71265e4cb899b93362a224ddc82d04811c3e28e8e0c84d711bc13544a58e1e1432250c4a1094b1294543495b952229d2399c2d910a5012e023804a8ab326ec2acc5590e6521b62ac886c87b315641ec42f593760bd62ac82f4911715644ad483b8ab220ea1cec9bb073b15641ce40af94fa02be057888a880f156420347158ab21c5237fc9bb0dfd09fe057827f94fa09fa39ac9bb0e6914564dd851482bb02bc0ae460d815e183653e860c8a4702bc291ca7d0a4510c60578430916b02bc45aca7d116910a6057842994fa10a21fbc0af07ed03b605780ec8a7329f429c451f94fa147e057851e8e3b29f438e400b94fa002e0058aa799d63402128c55904a114362ac850c954b26ec7024aa394fa33a2550ca7d19cd2a664dd8e068fe329bc3f8c7f1051918a653786298f0a18a632b86299532180a295c52b0c51182e2e1860b8b42182a54fca63153f0e4c26b4a9d83fa1362529c36314a72adc1b547f186fa294a39bc7370fe12a6e2c68a9b8f0a2a6e5378a9b8b862a6e2d08a9b89262a6e32b8a99806e2a5e1be8284952b04a433b4a938cb2135a548c38f0a250e9653783a586ea1f3a17bca7d05ef26ec17bc0af05ef0bdc1d2c6ff074b17a41d248838ab2220e3898882951f1064547c24910c52a364fb8a689517133c4e24a858cd22012541ca7d150702bc541c431150714e4541c8730851183e30783c692ab27dc4c1410982122556052823e807b01b401ec03d12a92a0642489868bd3373c2f4c9571ba115662ac85e98bd22a0653c8a819dde2a065128ef08ab3156453545e99dde17a62688ef08327344c2f4418f8326063e0c780ce8f4f12a43d3c4b10f4f1e9c540cb5513d129fe39e8a7f839629aa26cc67709b3136437746ab94e61aae41f86ab91f61aaa53eccdd14fb068c66f4a5f94f6297e22387a28e9329ac3a4cd050e9334443a44a5d94ea29761ba8a4494b70e3c5314a59925a3a7252bc7f714af1fe411e417386f605ca52aca7714ab263c33e4a4f86f6293a33aca770ceb086c14b43bd8cea155201bc3bd006f00dc5324a53806e1802528c21b0519293e018828e949b29dc526c98f11e1292e2598a4b858a0c12524cd191493071c68d436794ea0d9e1b4836795de0d9a523ca75148f0e4c523c0ad0999) (q (ReplayFast.packedGroup 6 0x14bc433c19f10cf1984433c58d10cf219c5caca61172b020c5cac0fd17290db63a5836d86ea0db25cac0ad12d91a3e53b868f95761a3e504868f8ce219120bbc27b02ef2e4c535401194d200463c18011843a004653a801189d2004616c8011871600464268011802205de1b5817794c205de0fd817786fa05de2c681778cae05de300817794de05de0bb868f972a1a3e1da868f81a21a3e1db868f875e1a3e1e2868f92061a3e53c868f94ee1a3e531868f94121a3e1bb868e972b29d45cac38b172b0dac5cac281172b116c21d42bb8bc60aea217c6f1085f1a04217c17b085d2e4e2ee8b938d9a2e4e3ce86c897231b345c8c79d0c4d2e3e0418a9e96fb05a45be41bd825e06f25c6ca6b171b07b45bc4827904e2e2e4398af8943f29e450fc4c7143d2e265318b89808a2e260f6850c8533058414c4b878f3219e25c2ceb30bd52e0e0988926970304c45c0c1910755060e29a81838c06060e0c185ac84f3011413cc45b04f329d413cca5304f30e4c13cc2791703135c5c0c2a3170303145c0c0bf170302f45be47f594ea1fd613687f496ef29d45bbc4e916ef03445bbc3c516ed281653b8a058f7a28164d48a0594ee28163de8a05940a15c25bfc5990a211a3e2cc88f0862f262c18bc98d062d126e1d7849b94ee126e1db849b94f2126e1da849b8b06126e122849b88e6126e4e5849b827a126e478849b872a126e4c5849b931a126e52b849b89361a3a5bcca6b16f313245bcc13b036122ae53588ab899222aa57ec78315fb28ec358495192a22b5a413c595104f209c3da42a18f3a0a8206dca6301b72bf4069c0d301b7036c15149c394c6270e07e89c2957726ac21d481d94f22076098881d8816207214ccb7905311c3e0b482288a1b298c286c3971575033671180cd8e1e033638b80cd849a0336066850c86570234195c32b0cb12a4e1c98a9296fb05841144b7b87160db25bcc0bd16f305a41144b778e96125a5bac6db16eb1e0c3a94b7390922dce1648272947328e45b9ca2314e92dc64f48b7196aa27925b7ca6316df03f43684b6d94c62db60568b6d94c62db60f68b6d811a2db61c780ba8ea71ac43a9cb250cf107560ea875296d71e145b4c5d10d612d9e498865a966b348c5124a2389ea29ea086cc45021b310c086c10b0219096e12d8228883f03b420fc3d1083f30bc20fcb0d183104364ae810d883e04322a6ca6b0a9b288c2a6446188c20e42337c1490cdf19bc59a4b6594c62d960f48ac487070dbc1c1c38306cd2d8e53a8b6396862d8e43c8b6387862d8e1e2874a96c328d4540445588aa29ea520ca61148330645204b119d0e2c467118b119c5a2c463a38b1096bf37cc39a499189e6264254dca9b14c109a6134823096bb2c9c33c4b5b86ea294a557c25f155d254e67b895296b3032c39c4b0994e22c266e88b09855a2c225abc2cb16512d3e1c784c296971b9c4f34b4785822d1e1b98b45871e2d16056836687af0e3c1ebc0ad07af0b041b3425184a20f5a307c4ab13d9146e0b48496821b0434622427f8c1e09fe28d827e921b0e644864b4384be297a064c0ad01912d062f08ddc80df069c0374b3f878a2cfe2c186af88de25022c4c5890d5d2ce64fa8b20921b132c4864af394d62bce2658af3834a2bca39bc6cd0e6f1cdc3784b1f94c62c7e0548b1e874b29bc1d2c25f07492cd63668b358e6e1c0a217c1dd09290fd61fa842e962317fc588c71716212cce4a98ad6966303b420d462f8b3e18ba597cdf314552cae1668b2986e2294a591caf716472a94591ca0316471bf4591c94707792c8649889ec963f022407b4b1d8f4a249258dce2f1c7d2a8e01d858e953302344b6464d8cb21932447c1a7090329ac240c1ed0901144e752851390ce3a9a008ca7500230e2c289400d80220036009800c8e5329d4394c4f3111d10ae394842a945328a4215472b8e521caa211ca290e550946128842287eb09441fa473595321cd2550ca991c3928ae54c8e1a87470e8c551427184e22a8a512cd3f14551ed66698aa089a71344269ca7909a72894269c4d314d507f60fe87b4857f174415fc2d9057d2bc65788a749633174415f410f821e29b2137c26f14e92a5e0fd8a968fdf1fbc53a4347868e29d24d9c9b314e928f651e8a7495f72bec5364ac5958a298a3ebc7d714c129f653e8a748d8f24cc363483d907a29aa0b9c17314dd2a2e5458a78936b26d453a4971829a25c2408c01d102107660eb81d88fe31fc453a4b0d961a29b21f0c93507c1294e5298a748983130453c48b582c2299a31ac63514c51b8e37188b5926a22d633d8394825704a4095470f8e1e0baa084c0730211155645a855487b70f6c53b453d94c614f645f853d8a7a2a1a2accd050ab31d242acc6dd0ab334f42accd390ab328ac2ac454d8cf6153231fcc450c7f310c31fc63f02211fbe16687ef86e61fba4cbc9971d4d1536535854d8b52153257ec477061d240e16c8af084b3240c12c47f184aa1fc61ba87f194ba1fc657e8a4688431fc4530441f8842107e20f823e962f079c32741b98d9a1dea031c1b100c7018c0dc4b1594ea2c5616c8a3c8fe31fc414447dd9a46183a392c7250db90f1e24a83c78b320f1e3ee8240868f0b341a3427f84fe0f1a3d6c7ad14c12c4e39d8b139c5a2c4e2ff8b139c7e2c464bc8ac19d2e2b0653c8ac194ee) (ReplayFast.packedGroup 6 0xfe0cb803f94c600fe1cb803f8dce00fe23b803f92b200fe278803f810600fe01f8a6e832f29840cbc789032f0594158410b8cba042e530810b8216065e5318197808a065e1cb819794f2065e19381978cba065e530819794ea065e11b81978dce065e22d819793ea065e2908197832e0e0e4f4838392720e0e2698383924a0e0e228838394de0e0e3c88383971e00fa085ca77021720a4085c10b070711dc1c1cb1f16f90ac632782b18d620ac60f382b183f60e0a13cca6304f3116c13cc39704f329e413cc23704f31b9c13cc9f504f327a413cc4d304f3114413cc27905632984158c47705632564158c4f10563020c158c03f14dd09e63c485ba83971dd40e5c7e303972dd4534410f8022043e535810f8dce043e3ba810f88b6043e424810f90a2043e53a810f8716043e08781cb84f2072e53181cb808a072e06981cb818e072e50d81cb8fc6072e15881cb8f12072a158c27905632124158ca6305630b24158ca610563297453740c794c6031e02280c79092031e53a80c78716031e16480c788b6031e53c80c79052031e11b80c7897a031e15180c78562031e53080c78f12031e06386439322190e0ea86438c9e190e0f38382818f1ce4063ca97018f031c35843838a6e0e0e321830e8563298c158c045056329d4158c38b056309cc158c0ad056311dc158c4e70563138c158c383056313c4158c53d0563020c158c2b1047d09e653582798dce09e63ba82798f3a09e613c87fd8eea1ff642487fd85921ff653087fd84e61ff64c887fd96ea29a213cc7891325043e008810f9092043e164810f909e043e428810f9692043e373810f8eea043e53b810f96ce043e53c810f846e043e290810f821e09e6531827994de09e613c87fd94ba1ff64c887fd94c21ff64578550821f213c087c6e7021f1f8c08745218a421ff649d87fd8ffa22123bac45b0eeb28e43baca350eeb12ec3baca750eeb10ec3bac38b0eeb05843bac3290eeb0dac3bac28114dd1d1637389848d1f29e4347c13b124d16ee4fa85bb93ca16ee3f185bb927616ee49c849b915e1ac21f0c191047d0db60f3836d83c6036a197c9070ee10a1e51c83fa83971ac40e5c5b30397173425541b78db6261a0bbc74b0ffd03c658580ee81b71e2406dc5c309bd004600880db84ae29ba035ca6300d71274035cb7d00d7079c035c089153d004613e801188b60046008806b839601ae531806b808a01ae1cb806b81b601ae085806b81a601ae0bb806b89d601ae51c806b94d201ae3c1806b853201ae0d1806b8d9a01ae41e806b94d601ae561806b825e01ae265806b869e01ae5c4806b811a01ae078806b83f601ae530806b836e01ae03582878b1a0a1e5378287847e0a1e56e82868533298c14cc3970533011414cca3905331e0c14ccb6b053319e414cca610533079c14cca9f053302245be410b842229ba06dca7701b709f406dc45b01b7072c06dca6301b7011406dc39701b7034c06dc17701b713ac06dca3901b7004406dca6901b71e0c06dc0db0217068c085c6cd021720f4085ca6b02172b0c085c12f0217132c085c34f02172e24085c08d021703c4085c1fb02172984085c1b7021701ac085c8fb021708fc085c10b0cad036e0e580db94c6036e1cb80db808a036e0bb80db960e036e27580db9472036e00880db94d2036e3c180db88b6036e5b580db8d62036e33c80db83aa036e53080db83ce036e1a780db81b60a6654f829994d60a6650f829981120a661f08299963a0a620e5c177039713ac0e5ca6903971e0c0e5ca390397072c36d429f94ee0a7e478829f931a281201fc23f007f119401fc03f0545072e13e875282ef00440bbca6902ef0db40bbc0d102ef0ebc0bbca7702ef2df40bbc5bb02ef29a40bbc6db02ef29a40bbc01102ef0db40bbc3af02ef29dc0bbc45b02ef28240bbc3b502ef08740bbc67102ef2e4c0bbca6b02ef132c0bbc0d102ef2df40bbc1a702ef022c0bbc7cd02ef17740bbc3c502ef05a40bbc46f02ef29bc0bbc27d02ef05940bbc3b702ef29e40bbc8f102ef26340bbca4d02ef05dc0e5c783039712740e5c6f103971d4c0e5c1e703971e6c0e5c7a103971d140e5c7750397072c14fc1b1053f281414fc003053f119414fc181053f244414fc23f053f0a7c197c49b065f0374197c83f065d16ee53185bb808a16ee1cb85bb811216ee36d85bb84fa16ee53485bb8f0616ee2f685bb893a16ee2c685bb83ce16ee54f8a6086db08741b6c36d0b77116c2ddca6f0b772b7421d449d82ca12765ae86c886db116c1b6c27d06db29a41b6c78306db29dc1b6c68f06db2aec1b6ca0906db19c41b6ca7906db09ec1b6c52f06db19841b6ca6b06db268c1b6c6cd06db20941b6c80303bd05de008817794d205de3c18177843a05de16c8177871605de0bb836d876a0db6068836d876e0db61d7836d878a0db653c836d94ee0db6504836d8ce20db6478836d82aa0db613e836d94de0db61b6849d94c212762c6849d857e127647d849d8306127624e85bb8b76219e0d4859882ef29a40bbc78302ef08740bbc45b02ef1b6c0bbc86702ef116c0bbca6902ef00440bbc43b02ef08740bbc177172b1a3c5cacadd14dd219e4338b9588b62e5621d8b9595ba29ba433ca6310cf0e2c433ca6910cf29dc433c68f10cf2aec433ca0910cf19c4433c5ed10cf))))) (q (q (q (ReplayFast.packedGroup 6 0xebc1e9c43f07a729a41e9c45b07a7060c1e9c16507a711741e9c91d07a7178c1e9c62507a71edc1e9c43b07a70f4c297462588b618962868625875e189655d862594d2189633886258f0618960aa862582f618965048625833e18960ee8625848218963e586258c4a257a2b8ca610ae3190c2b846258b3218922b8c1650ae315c433dc75314c5191e3c48b688c8717443d8457194ea15c651985718a4215c63fa8a608a4328cc290ca970f61143653b850d94d2143628685218db614864be852194c21486290857194c615c65048571830615c6537857182d215c60b0857188ba15c62b886439272190e49d8643924a190e53a8643865229722b8c6db0ae30c9c2b8c9e50ae30b2452e450d84fa1436290850d94c61436534850d8f06143653b850d91a21436130850d8b1a1436530850d8a1a15c61e18571878a15c62478571815615c60b48b3e8a1b29a4286ca770a1b1e0c286c8d10a1b1634286ca610a1b19c4286c6db0a1b1bc4286ca090a1b1e2c286c5210a1b298c286c0450a1b060c286c45b0a1b15c4286cabb0a1b29bc286c7e30a1b1574286c7f10a1b2474286c1e70a1b2124286c7710a1b23f4286c7090a1b1434535457194d215c636d85718ae2190e53b864394d2190e50486438ce2190e3c1864388b6190e0cf86439112190e0bd864383ba190e12086438f96190e330864396a218965348625941218960cf862582f61896431852e8ae314842b8ca630ae301142b8ca770ae329a42b8ca090ae319c42b8c5710c4b1f1c312c6250c871b34321ca3b0c8729ac321c1ed0c872224321c88d0c871434530462594ee1896534862594121896338862583fe18962df86258f0618960cf86259112077a2ddc99116e5148613e852194d214860c1852182ca2dd20dcc79d037100fe0bd803e8a0329dc280c7cb149913c616484f19092291225dc849167109664d48258896b13a425aca75096b20fc32e443f94ea10fe274884c855310fc154c2a907d10b961ba82e585ca032224dc8b50155114643f845190fa23c21bbc74b06c5060e0c1837794ea28d214fc5850bd909e63c182798ce21a02119ca7704672814119c9ff053d060e0c18233897608ce0b0832883fb31140fec6471885060e59e8183946a060e51c818388a2060e0c181fd846607f613681fd94c207f654b81fd8f1207f63eb81fd94de07f61c581fd932a07f61b581fd86fa07f60fe8279871609e6136827883fb29a40fec9f903fb16340fe423394c608ce1368233872608ce26b8233818a08ce05f82338c9208ce53b823392fa29820c1c18304670a1c537418384da060e51c818388b6060e0b0818382aa060e1c2818384fa060e228818394c2060e54b81838f12060e51a81838022060e53b8183830608ce11983778cda0dde1c5837784d20dde1b5837795260dde537837786ee298a119c45104672984119cb3d04671f8c119c789046728e4119c26d04672a5c119c27d0467189c119c161046728d4119c011046729e4119c23309372a4c24dca6309371e7424dc27b14d5114651c8451946a11461368272870b112421d41dd94d2077633581dd8d0207760ee86f0856319ac39b41e58cf6211a068c58d0bd900fe53b803f8b3200fe342803f94aa1402008c011007f095c5374011802200fe01f80d1876a03461c280d183ca034653180d1872e034602280d1807e034606882b1876a0ac600882b194d20ac63c182b18db60ac619382b188a20ac600882b1807e0ac61da82b194d20ac619382b1856229ba228c38308a3260c228c5b308a329dc228c85108a3213c228c27908a319c4228c6a308a32644228c1d508a31bc4228c67908a30d3c228c70914d50e1653a8385864e29a21c1ca63070701141c1c3b507070e9c1c1c3b3070729e41c1c6590707196c1c1c34f14d5079601f81e5876a079600881e594d2079619381e594ea07961c581e58022079653481e58db607963c181e5807e07961da81e594de079615881e59306079642881e5909e07960f28278864f1b6c193ca3509690ac61c582b194d20ac636d82b1807e0ac610e82b194720ac613c82b185620c9e1d9832782d20c9e194832784e60c9e1b58327870a2982158ca77056325f4158ca61056305a4158c27305630584194427994d209e6164827996e609e639c827986d609e6530827983f609e61be827992fe09e655887de83cb1a8c0f2c9910ea5042e4c88b58807f004401fc775007f00fc085c27b0217042c0f2ca7503cb21240f2ca6903971b6c0e5c9f916e1065e284819783360c5a085c03f021709ec085c77502170044085c38b0217042c0cbca63032f2e240cbc045032f02340cbca61032f0d3c0cbc1e5032f07ec0cbc65f032f29a40cbc6db032f27e40cbc905032f22a45b8410b8216065e36d8a6882170044085c775021700fc085c27b0217042c0cbc693032f1a440cbc8a9032f2dc40cbc9f914d1043e315810f964a1892085c77502171f8c085cb7514d100fe13e803f839600fe535803f802200fe3ba803f821e00fe01f810b8dce042e5b8810b93f229a2069c789093500fe22d803f94c600fe1cb803f808a00fe069803f802200fe3ba803f94f200fe193803f821600fe531803f808a00fe22d803f872e00fe53c803f846e00fe151803f81a600fe008803f8dce00fe3ba803f84f200fe53b803f9052) (ReplayFast.packedGroup 6 0x1a4c19cc87d06730bec19cc33910e1219e413886794da219e53a886794c2219e2e8886790ce220e43e888385f6220e3b5888386ba21c64388a7090fb098433b4871802a21c60078871802609aa433ca6d109b1b6c53448398db629a2413c20f14dd2076533881d89d62076536881d8fee2076532881d89d2207653a881d90be2076430881d8d4620764e7881d93c220764ee881d88fe2076245881d89de2076534881d923a20763c1881d96ea207625f881d8aba2076531881d8cca2076423881d8a82207609e881d8e0a1882210c3e9084120462f288118bc615fa402c6711009202624588098eea202648a82288aff12ac2bfc23d0aff12fc2bf47fd94ea1ff6424865c8fef2224533407d80e608fa038c07d00e11fd64fb87f58ee227ba39cc0890e711fc636d87f18f0617ba006c08900191f7e04486948eeb022400640fb933203ea39cc915045107264fb8738838320440e0c1c103930724543473990ae2352392ca630e4b29ac392c08d0e4b07b4392c2a901751c4e12e8a6e8d3729a434dca090d371e2c3b8468194fe204214dcae7053519ee539867b92560bf2312c2f30c4b299c312ccb50c4b32f4413461b99ee186e3a4861b9a26205a041c01d0107005c041c0830c3712cc19845bb8322299a053c33f014f020c053c0fd014d16c626b85b18a7616c62e38a608ae32e4c536453d84360c12297c06b14cd148e6638523861e148e0bf85368a3f0f4428fc2f30a3f32f428fcaf90a3f33e428fc51f0a471c945344521877614861dc874a8a1b29e4286c2350a1b0ee454544f1909213c653a84f1859213c605684f186ea042a268ceab070717ac1c144bd89ea12f627485b281930dcc06444a18db218b213fc52304fd0f8653183e181fa2af21eec9971d490f6e48f83db8b3e226a1e9c3b507a70ebc4f3439f94c60e7e617839f832a10c21c1c7130707220c1c1c4a5070728e41fa43798b3618b21bbc37910e10dbe1db8928861f331c187ccc9061f299c187c83907c10abe04782af8c3603ba04ec0a5013b02740d942a994d60aa60978620854f1b9c46542a394de0a8e1b888c48533286c14cc4d3053329ac14cc08d0b6109a653a82698e9609a61b9826985820d8a0dcca191419060e259890e81470ddc53a409b8136028e05181b282172124085ca7502170e3c1b340f386ba03ce34d80f18fee249205cc1fb017302e426f4011802203c612b8a6e818f27e4307406b802201ae12b8a6e805317740dc401183060046286801180d6004653480118db600460088029876a00a61d88029876600a61938029930600a653a802990a200a614c8029818e00a653080298b86042a008c06b002329a4008c6db00231e0c008c183002300a4008c1cb0023213c008c85100231a8c008c0f1002301ac008ca690023060c008c0290023072c008c849002329d4008c38b00230044079c2c901e709a4079c85101e7213c079c6a301e71b6c079c78301e707ec079c73901e72644079cb7501e719e4079ca6301e7079c079c04501e72b145be40f182ca1ac2014ca6900531b6c014c183005300a422e40c7909e031e2dd80c790a201863518b74805329e4014ca6900531b6c014c78300531434014c18300530044014c1fb0053031c014ca610053170c014c5d100531634014ca63005329d4014c04500530e4c014ca6f00531104014c27d005303cc014c0f1005300a4030c0610547163c151c5ed1529031e0fd80c794f2031e03580c794d2031e36d80c78f06031e28680c78306031e00880c794de031e22080c784fa031e1f480c7854a031e06382a384fa0a8e0b28b74818f298c063c2a3018f298c063ca79018f01ac063ca69018f1b6c063c783018f1434063c183018f0e4c063c0c7054f03cc153c1b7054f11dc153c4d110390a8e53a82a395020a8e26882a3903a0a8e23b82a3872e03ca0c6c9f503190a661d8838283eb29ac0fac13b03e9042e427810b82161542121c24309550a460448b7c818f213c063c851018f1a8c063ca79018f298c063c393018f0114063c50d018f060c063c45b018f2dcc063c4f1018f138c063c4e7018f0dbc063c237018f031c148c4bd05230a8c148c2af0a7906363b889e480d701ac0c6ca690db501ae0c1806b87a601ae035818d8c862982035c06b031b05a40c6c16108dd01ae534806b8f0601ae286806b875e01ae0c1806b88b601ae537806b888201ae13e806b80d606360ea843a80d729bc035c01100d71434035c44100d70fa4035c3af00d709f4035c2a900d729a4035c78300d70c3c035c3d300d70a64035c49d00d7079c035c06b031b0a9c0c6c2ab031b0a940c6c441031b298c0c6c045031b0ebc0c6c45b031b0e7c0c6c291031b08240c6cb7d031b08c40c6c9fd031b12840c6c18d07b706141edc09d07b702641ed423194c608c623b8231847e08c603e88b280d7298c035c04500d708c403540a181420f7221fc4ab137d03c640480f0861f0f4c187c183061f1774187c45d14d103ce53180f3808a03ce079830f96160c3a1e9c18307a729d41e9c4e907a714841e9ca6107a728cc139429984fa0a661e9829983060a6653482998f060a6627582998ea60a662868299875e0a66008829982c20a660b4829989d20a6653a829989d60a66237829984620a621e9ca6907a71e0c1e9c18307a715c41e9c50d07a7)) (q (ReplayFast.packedGroup 6 0x29e4058c8bd016308a4058c16914cd003e23a800f801e02c633a80b1903a02c627580b194da02c627780b194d2026636d881480572984015c37b00570bec015c20f005500e62f3823e802b13ac00aca6d002b005401cc6db14d10056274801594ea005627580158fee0056532801594da0056277801584fa191a007c4e9001f29d4007c4ef001f13ac007ca6d001f003c00aca61002b1fdc00aca65002b29a400ac6db002b09f4323400f89de003e274800f89d6003e3fb800f94ca003e536800f94d2003e36d800f94ea003e007801584fa191a007c339001f0264007c4ef001f11d4007c489001f1fdc007ca65001f0054007ca69001f13ac007ca6d001f1b6c007c205001f09ac007c23f001f11dc007c00f0073245401cc0ab007304ac01cc12d0073076c01cc20700731e0c01cc4e1007329bc01cc37b007300c401cc8df0073038401cc4b90073076401cc229007302c401c426b84d60bfe19d890e807308fc01cc477007300e4074402b80de00ae17f802b85f600ae114802b81ba00ae11f802b8056039219cc4750673122419cc0150673081419cc339087b01cc21ec067087b19ec537433989d60ce6536833994d20ce636d833989d20ce653a833989de0ce65338339867210f603c80a68673190c530426b842a29ba103ca6d040f29a4103c27d16e908163fb820594ca0816275820594da0816534820594c60816277820584fa2dd204cc7f70133299404cc4eb013329b404cca6901331e0c04cc6db013311fc04cc48b013313a404cca75013313bc04cc099040b027c102c205040f13ac103ca69040f122c103c4ef040f13a4103c00f040f299c103ca6d040f1b6c103ca75040f2df4103c643040f1dd4530420594c608162ee82058f8208162ab8aa8840729dc101c21b13f9033e2a88a60802b13ac00aca6d002b0054067c6db14d1005600780158fee0056532801589d60056274801589de0056067801594c2005600a820384060816538820589d608163fb820594ca0816536820580d6299a101c4eb040729b4101c81d040713a4101c4ef040718e4101ca6304072024101c16914cd06764758a68819f29b4067c7fd019f14bc53840158fee0056532801589d600562778015802a033e3e080cf903a033e53680cf89d2033e067819d8d6206763c18a68819f1d44067ca67019f0044067ca71019f0d74067c881019f21fc33b40158fee0056532801588fe0056245801589d60056536801589d2005653a80158bba00562f18015924a005653180158d4600563318015827a005653480158f06005649b80158aba005638d801583ce00565358015811a06c2007c7f7001f2994007c4eb001f29b4007c4e9001f29d4007c4ef001f0004007c00f002b0054067c4eb019f29b4067c6db14d100563e080158bc6005635180158cf200563c18a68801f209c007c015001f003c067c013019f2c1c067c205019f079c067c7f7019f033c0cec001033b20740cec47f033b122c0cec4eb033b29b40cec4e9033b29d40cec4ef033b0674101c203040f13bc103cb07040f13a4103c4eb040f29b4103c475040f1fdc103c81d040f033c103ca65040f209c103c20704d713bc135c4e904d713ac135ca6d04d7122c135c47f04d72074135c0cf04d70674135c1e704d70004135ca7504d71774135c92504d71d64135c75f04d7298c135c66304d727bc135c13d04d71c6c135ca6b04d702340d842078e26081e53a820786ba081e3b5820794de081e22082078ffa081e5308207918a081e01882079102081e2068338840729dc101c203040f1794103c5dd040f178c103c759040f1d7c103ca63040f2034103c9ef040f04f4103c71b040f06c4103c08d14d508161358a70840729b4101ca65040729d4101c35d040723d4101c8810407258c101c4510407080c102c84d040b27bc102c207040b081421ec77f0ced10363f88a68867329bc19cc9fd0673239c19cc079149506764fc8a68819f0ce4067c0cf033b084c0ceca77033b27dc53440cf960e033e00980cf802a033e067819d801e09aa067ca71019f299c067c339019f2744067c001019f2074067c7f7019f2994067c489019f11d4067c47f019f122c067c4eb019f29b4067c4e9019f29d4067c4e1019f1394067cb07019f13bc067c0cf033b0ce40cec9d1033b00040cec7f7033b29940cec489033b11d40cec47f033b122c0cec4eb033b29b40cec4e9033b29d40cec5d1033b17740cec5e3033b24940ceca61033b298c0cec6a3033b198c0cec13d033b22dc0cec2fb033b09840cec877033b15740cec6cb033b1c1431040cf8f82033e1ae80cf8ed6033e18180cf85f6033e4cc80cf84c2033e43b80cf8d62033e35180cf8c5a033e04780cf84c2033e0f380cf93a2033e4e380cf951a033e36580cf94ee033e38380cf833a033e53580cf8f9a033e5bc80cf8b82033e0e180cf94f2033e29380cf881a033e54a80cf887a033a19cc7f70673299419cc4eb067329b419cc33910731e0c534433994ce0ce63fb833994ca0ce6413833980020ce640e833989120ce623a833988fe0ce6245833989d60ce6536833989d20ce653a8339960e0ce6277833990ce0ce641c833993de0ce619c88718bba21c62f18871924a21c653188718d4621c633188718aba21c609e88718e36188219cca6d0673157c19cc6b10673) (q (ReplayFast.packedGroup 6 0x2994007c475001f29d4007c0df001d01a653a80698dda01a637580698dce01a64928069866e01a62f98069921a29aa007c7f7001f2994007c4eb001f29b4007c40d001f13ac007ca6d001f0034007ca73001f1fdc007ca65001f035c007c475001f01a4007c4ef001f13a4007c4eb001f29b4007c00d001f29cc007c7f7001f2994007c06b001f29c4007c7fd001f2984007c169001f1224007c48b001f003c06ec16101bb08a406ec0ab00e101a614b80698252013e53480318f060672007c21d001f13bc007c4e9001f13ac007ca6d001f0034007ca73001f2c1c007c7f7001f2994007c06b001f29c4007c169001f035c007c02b001f2074007c489001f11d4007c47f001f122c007ca75001f1384007c4e5001f2454007c229001f0914007c00f006300c4027c7fd009f2984027c8db14d100c653480318f0600c648e80318cee00c6332857e801f29b4007ca73001f01ac007ca71001f1ff4007ca61001f29dc007c217001f0054007c031001f29e4007c169001f08a4007c21d001f1104007ca75001f003c027c8db14d1003e01d800f94c2003e07f800f8156003e53b800f8aea003e3b5800f81ca003e070800f809e003e0eb800f94d2003e5c6800f8cee003e2b8800f8252003e4b6800f8a2e003e1f1800f870e003a015c4ef005713a4015c4eb005729b4015c00d005729cc015cb0700571fdc015ca65005701ac015ca7100571ff4015ca61005705a4015c81d005711d4015c47f005729d4015c02b00d30984034c06901bb245406ec0dd039b00ac0e6c261039b13bc0e6c4e9039b13ac0e6c00d039b29cc0e6c7f7039b29940e6c475039b037c53a40dd81ae037611480dd848a037653480dd8fe203763c180dd8972037648e80dd93f2037653b80dd839e037609480dd8cca037614b80dd843a037606e81cd8d5a07362bf81cd9182073645d81cd91d2005206fc00101bf29b406fca6901bf070c06fc6db01bf1e0c06fc92501bf19940ce402b89de00ae274802b89d600ae536802b801a00ae539802b8fee00ae532802b80d600ae538802b8ffa00ae530802b891200ae23a802b891600ae53a802b8056037e06f81cd838607360b481cd922a08a20e1c001038729b40e1ca6903871b6c0e1c783038724740e1c9f90387157c0e1c23d038716140e1c78b038717b4096c129025729dc095c211052d037e054894081af13ac06bca6d01af1b6c534402b89d600ae536802b8056035e36d8a6880570034015ca73005700ac06bc9f914d100ae274802b94ea00ae245802b891200ae40e802b801a00ae539802b960e00ae3fb802b94ca00ae275802b94da00ae035802b94e200ae2ef802b928200ae277802b8ffa00ae530802b82d200ae23f802b922a00ae114802b84ca00ae2f1802b8bba00ae2ef802b8bca00ae06b802b800200ae492802b842200ae01580df94ee037e4fd862081af082406bc94d01af0c2406bc31301af29e406bc60f0e4902c6104802b800200ae108802b817a00ae492802b94ee00ae442802b92760e52006ca6f001b0034015c9df00572734015c7f700572994015c475005713ac015ca6d0057035c015c169005704b4015c0df005704ac015c915005729bc015c0d700570dec015c16900570034015c475005711fc015cb07005700ac058c245016308a4058c2650163083c058c0b1038729dc0e1c931038722f453c402b825600ae48a802b94de00ae06b802b86f600ae006802b88ea00ae23f802b960e00ae01581c38386073653781cd801a07364ef81cd8fee073653281cd89d6073627481cd94ea073627781cd923a29a20e1c4ab03871dc40e1ca79038729dc0e1c2030387086c0e1c441038702c40e1c21903871c4c0e1c03101c904b6130812d90ee04b6016812d825204b646886748257035c095c079025729bc095c16902570cfc06fc37b01bf122406fc47501bf0c1406fc20f1011035e27780d794de035e00680d793be035e27580d794da035e27480d794ea035e3218a60816329bc058c4410163239c058c28d016300bc058c9310163037c00a402b89de00ae274802b89d600ae006802b93be00ae536802b8c8629d200aca79002b08fc00ac58f1705003e0f08404801b0034007c129001f1fdc007ca65001f11d4007c675001f19c4534400d8fee0036532800d84fa0036275800d94da00363fb800d94ca0036006800f94c6003e277800f96ea29a2006ca6f001b0054006ca61001b1fdc006ca65001b11fc006c48b001b13ac006ca6d001b003c006c9c7001b275c006c00d005700b4015c02b01632454058c0b101af299c01eca6b007b02343e6402d84c200b643b86768057122c015c01500572984015c00f00570034015c9d70057271c015c37b00571fdc015ca6500571224015c475005713ac015ca6d005713a4015ca7500571394015cb07005713bc015ca6900571e0c015c541005729fc015c73d00572454015ca6b00570994015c1c700570734015c1c3005700ac016c78b005b04ac016c305005b00b401ec001007b082401ec6a3007b035c01ec0390d6100b6530802d86f600b6055802d845200b6016803d807a25da095ca610257083c095c215025702ac095c23f025711dc46f402d84ca00b6530802d86f600b6055802d845200b64bb802d805a04ae081812b88ee04ae222812b842a0a3a058ca1b0163) (ReplayFast.packedGroup 6 0x1a8c33f456d8a8e15b23a8c13d10791ce636d87398f0a1eaa39bca7b0e6f16ec389c01114c9032616680c88e2329cc388ca610e231744388c8fb0e231e14388c58d0913122432b4009935e002235bc4e70d6d1c16537870584be2672004c92300111bb653786ed84be0a8a1b3c1fb06cf170c1b3ca5b06cd1ba624986df806e29ba146c5c3051b296c14646b7871a0fca356c8a913051a56358869594ce1a5613e869582ae2992339ca750ce70ca45784629801a15ca1d1c3a30c53331c314c2710c530adc314cca10c53327c314cad119910e265308389806a0e2201fc03f14c90b963148a6084ff09fc534425584aa0b92337cb7d14cd191e5b18a7a84b70ca412d451f9336298214fc6e9053d10a6214851e887f048421f400f8852003a0eec1dd14c903ce0798a7481a7034c536463f82a219ba31cc73714d118b64818a74839b21dc0e6412d825a29da14cca1905310dbe1b78a7882170b24085460f96ea29b2150c2a114c5036e06d8a6c8b832dac53645bb82aa29ea2c4c58914e515ee5a18a7a8aeb2aac53842d593d60b565a689e483c30b540f04071815201c2053c079014d0abe0f382ae821f043c5314413882629b20eaca3903a915c63a98a6c8abb21143b9455194ea1546274855184be2caa2a5c1270a9705142a5ca190a9514e600d8539802e0c3a297c0210a5f007418744e589ca29ea0d8c1e703631e740d8440794ee101e74484068a4f2a6453144e584be29ba270ca7909c3133c2b144bb83da12ee46c87aa80631994018448b94c6122e046802686f315ec1bc448992ae2a7223fca7b08ff2b2c21d417982f2299223ac441005d114653d845187620fea222ca69088b19c4222c6df088b1e4c4db444395fa29b221ec263087b19cc3d1440584c6101652f8a6e880329b4200c6a315f90ff653c83fd88020ff656383fc87c71e4c5344067829e0da202fc06700bf017c0d9407380e60f8e03281b287bf087417d41e383c60f7e0f383df83da0f7e4438a62870f30641c3ca61070f30b41c3ca63070f14e41c3c0af070f331c1c3ccc9070f1aec1c3c5bb0c7d08d611a81de86d3298c1b4c5a106d309041b4c59f0c550ce60aa8a64862729d4189c4f310c90c1636d830593ee27aa17fca7705ff098417fc07905ff163c54a429f94d20a7e4fb829f8b6a0a7e334829f8e0a1502071c0fd01c50a6e539829b86e60a6e03a82fa852f084c1ef428f95920612146c1fb051b17441b4426b94e209ae22f826b808a09ae14d89c0846b29dc11ac671046b27dc0ff421994da086651a82198db6086648e8afc842328d4108c85704131d14104cb531141081e36d820793ee279a0edc1db14e908160b08a7a840729ec101c44104070ebc3d141e994d207a636d81e994d207a633881e98f061ee20f0c07500dd076e51a87fc83b32d5c53a41cf94362d2a0e6c26111a1070e51a81c394722652096c671025b27dc342412b967604ae3888540820729bc081c44114a1039651c8a6c81c338bc070c74701c317fc070c75701c31da4070c25101c31294070c5eb01bf3aac06fce9d01bf24b406fc97901bb147471f40d9853e29a206bc9ab0885033630180cd8926033635b80cd84c203361bb82fa8163079c058c1e9016307b4058ca6d01632274327406b861238d2034ca6300d3040c034c38701e900363fb800d94ca0036275800d89de0036536800d801a01a6531806994d201a613e8b74801b0034533402b9c4600ae38b802b92f200ae74c802b94f200ae744802b925a00ae74e802b94ee00ae3b3802b89fa0332007c51f15ad0036537800d801a003e539800f89de003e274800f8fee003e532800f89d6003e034800f88ea003e53a800f8386003e274800f94ea003e40e800f8fee003e532800f89d6003e536800f801a003e539800f80d6003e538800f801e00ae277802b80d200ae130802b805602c63fe80b194c202c60b480b1891202c623f80b18e7202c605880d781ae036612380d98be603662c28a6881af0e6406bc913066102c624480b1891602c611480b18e7202c6055869480d313ac034c069016313a4058c00f01630034058ca7301632c1c058c7f701632994058c489016311d4058c47f0163122c058c915016329b4058c6e7016329d4058c5df01630984058c169016302c406bc26101af05a406b40b1928202c611480b184ca02c206bc6e701af178c06bc5df01af179406bc94101af08a406bc00101af08d406bc92501af1a8c06bca7901af12ec06bc12d087d01a6274806994ea01a6275806994da01a6007806984c201a6015806989de01a6006806994e601a658380698fee01a6532806980d601a653880698ffa01a6530806982d201a640e8069891201a623a806988fe01a6245806994d601a60378069922a01a61148069800201a603480d7924a035e06b80d994da036653280d980d6036653880d98ffa036653a80d9924a036612380d981b2037627d80dd827a188206cca6101b329ac06cc06f01b3099406cc16901b308a406cc12901b307b406cca6d01b329d406cc5dd01b3177c06cca7701b3110406cc21101b31a3406cc20901b327f406cc0d901bb11dc06ec0e701bb075c06eca6901bb1bc406ec68101bb08fc06ec03b01d1035e09580d789f6035e09e8620801f13bc007c4e9001f13ac007c00d001f29cc007c7f7001f)))) (q (q (ReplayFast.packedGroup 6 0x11c66ec844595ee11163b98de687171fac3fc406180c229b2145ce9d05171d6c2684215842a0a2a1c3c84908e10d4e53383538a1a2df2174ca6305d3247c1504233898e128a062ca7b018b210c062c849018b29d4062c84f018b0b24062c851018b19c4062c815018b24c4062c0c5046713d4119c4e904672644119ca6d04671b6c119c78304671a8c119c65b04670754119c4bd046715c4119c6b1046719e4119ca6b0467134c119ca630467079c119c48b04670234119c38f0467042c119c299046703d4119c331046701b4119c23f04670714119c1b3046704f4119c847046722bc119ca6104670dd453740c59092031653a80c5909e031611980c586ee031653780c586ea031653080c58f2603162c680c5818a0ba653182e989aa0ba62998444838b071c37840c59092031653a80c58466031653780c586ea031653080c58b1a03163c980c584be03161bb80c5902a031649880c5909e031616480c590a2031633880c593ee03161c780c5906203161f280c58b62031653680c5818a071605f81c58c0207164ab81c58db6071635181c59012071629981c586a6071635881c5901a07160e282e994ce0ba612082e9904e1402119ca6f04672054119c931046715a4119c8430467388c119c84904673924119ca750467213c119c2c904672144119c671046727dc119c25f0467294c119c36304670dac119ca63046730b4119c38b046703b4119ca710467373c119c2f3046709c4119c00b04672074119ca6d046734bc119c6db04671e0c119c6a3046707ec119c009046715c4119c59d0467189c119ca2d0467276c119ceb304672024119c79d04673b6c119cd050467299c119ccb504671894119ccfd04671c7c119c74904672bfc119c42b046708cc174c81d05d329b4174c6db12f908ce5308233816608ce05b8233904e08ce74382339b7608ce21b82339bba08ce3968233907208ce29082339d2e08ce4268233934e08ce2d78233870e08ce4fb82338ce208ce498823385d208ce1d282338d4e08ce3548233843a08ce4b88233921608ce11985598482156618b8559905e15b21c3cc9f070f106c1c3c3870ab333e42acc6dd0ab315642ebcd0d0baf2b5c2ebce0d0baf175c432cdc310cb21bc432c73510cb3764567484d807e21163dc8845843a0e9241cc7a31073297c41cc0d7007d209e3248286903b05945334815902a2076536881d8faa299a40ac81d102b209c40ac81d102b214440ac84f102b1a8c40ac783102b205441cc849107329d441cca6f107321e441cc0b3107302e441cc79d107329ac41cca67107314345be482794c6209e2788a6e903b1b6c40ec97d14c12056424881594ea2056427881590a2205627a88159322205653688158db620563c188158d4620562b8881594c6205640a881d94c220762788a6e902b29b440ac6db102b1e0c40ac671102b27dc40ac58d0df1202633888098f0620264fb88098db6067a402c879100b11443a547fd926225523fcc6170ff3251c3fcca6b0ff3000c3fcca49047d1fde42187f785a229ca3f8ca6d0fe3068c3f8cab70ae11eae35d87ab95120c3a3b3c1a10ecf29a43b3cced12a5046653d811989d204661e2811984be1e8a089ca7502270e3c32040b5816a044e089811982322a1a38ac77112a918f6263863d858a1bca2a2c2c513c9009e53180278112009a29bc7710a6f27dc16a4531896214c62548744881f29e4207c3a7081f114c207c829081f298c207c563081f0054207c47706bf00ec074435989a61eca19ac7b3066b08bc19a423b94d208ee2c3823a831b21240c6433794e20cde1cb8337846e2702157ca79055f0e9c31e42a38a620a8e2a2813e82e300440b8c15514c900de42b8037922600de3fc80378ece00de01b817194f605c64798171946a05c6536817182ca299a077c52f0571037e70b80df9c5e037e3a380df8bfe037e3ab80df81be1c5201bca67006f00dc077ca3501df29b4077c16514f500de15180378ece00de537803782e200de53d8037824200de08f8037866e00de3f28037922600de1da8037926200de3d5803794ee00de01b80ef808e03be2a480ef94ce03be53180ef87f603be15780ef86be03be1ac80ef94d603be0f680ef811a03ba151c767054729bc151c1210547047c151c3370547299c151c53705470a8c207453794ee14de50085368547299c151c16514f505c653d8171854605c60b88a6c854729ec151c69305472994151c15514cd00de53780378ece00de3fc8037827e00de01b82a394da0a8e53d82a384ce0a8e09082a3823e0a8e19b82a394320a8e42b82a385461fc653987f194ce1fc650087f1836e29a229bc8570a6f1dfc534440f90ae103e536840f9432103e498840f813229a2157ca6f055f099c157ca6d055f2864157c857055f1b9c157c40f055f1fdc157c1e7055f298c157c76b055f29bc157c441055f2804157c9e3055f0824157c745055f0ed4157c4b1055f0fec157c35f055f0d64157c537055f0abc3f8c8e70fe31fc444d47f794ee1fde49887f7813229a23f8c87514e51ee64028a768f570594533477f94321dfe4c4877f966e278a3b9caf70ee72c8c3b9c82d1bc9115622a86bc8ecf29ec3b3ca670ecf17943b3c16514d91d7e12683db8a3a38ea0d5ca6303570f6c0d5c59f035706ac315475984ca080a3a9ca650ea7) (ReplayFast.packedGroup 6 0x286c0abca6b02af23540abca6302af275c0abc9c702af2d540abc1fb02af299c0abc1ed02af055c0e2c1a7038b0b840e2c7df038b11cc0e2ca69038b04f40e2c077038b1d54331415783f6055e46a8157848e055e53181578176055e0ab81c594ca07160e2839594ce0e560068395872a118e2238a6e872b1e8c1cac26514dd071653381c582d2160a0abca7702af091c0abca1b02af29ac0abc9d702af271c0abcb5502af236c0abc39502af199c0abc13d02af25940abca6702af29ec0abc68502af20f40abc00d02af29bc0abc44902af123c0abc2650f4502ee53d80bb83f602ee46a80bb94c602ee46c80bb94ca02ee0ab80bb801a02ee1d780bb8176071650d81c594d6071653181c591b6071612381c584ca29ba05dc95b0177174405dc463017702ec0e2c491038b29a40e2cb55038b286c0e2c847038b1d4453340bb93aa02ee4eb80bb938e02ee53380bb887a02ee50c80bb943602ee53580bb971202ee53880bb94c602ee0f680bb811a02ee5aa80bb942a02ee50780bb89a602ee53480bb8cca02ee42380bb8f0602ee41c80bb827a02ee4ba80bb92f602ee0d980bb838a02ee3a180bb96da02ee05d8565873215962b285738d3e15ce47c8573893215ce41585c488c70034231c14108c7286c231ca6b08c7274c231c9d708c7271c231ca1508c7134c231ca7308c70b14231c57308c70684231ca6908c71994231c78308c719dc231c19f08c720e4231c67908c701ec231c1f308c7165c231c4630ded236e4eb88db834e236e0f088db85c2236e3ef88db94e6236e130803091b3299c46cc15514f5055e348815794ca055e0ab8a6691ab07ec46ac5dd11ab29ec46ac00d11ab21e45374031806229a2468c00d11a328e40e548cb94ce232e0cc880e88bf0594533428f94ce0a3e22f828f82760a3e0f6828f808a0a3a407ca67101f07b440748c99086232650e8364830729cc0c1c2c50305231e01a88c7806619fa36ac6790dab2c9c31343db9c1e0f6e53983db8e1a0f6a0b7c16f0d7911b6535846d8d9a11b63ce846c882f3a9420bcea7082f268c20bc4170dab16dc36aca650dab062c533453f961214fe36a8af682eb003429f404d809a05d2460ca69118325fc356460b8f0a182e2c6860a90971b4c425c0c510951bf657b86fd954a1bf62f486fc870b08741c2c213070922fe22e8a7a91772174104427794da09de0088a6684eb09d413bc27711771d2c45dc0750add22e650c8206916f097c53748a78962229e25483649143055453d489d94f62276274857a8f5b29843d6c5d10f59031e42480c6852b0c9c14acb5516c104ce53c813382660a562058294910f29b4443c6a9110f211c466488583c2160a082cc45020b310c082c95d020b0414453448594ee121610d8485888212161d3848581421216242888588ca293a441ce35110722e471b43f3908606da145c92d051507c60f883f29103186c57f487f82ca29ea1a6c21d1569035e06b834c90eb298c43ac40910eb102c43ac47710eb0e3c43ac0e910eb2324551473387321cce48d8a9e8ab729e42adc50b0ab50e165428a76822b29dc08ac385022b11fc08ac1150c890ff63998a74813324c404c422d94f208b611683fd88120ff2397c37301451cb6396872f8e5e21d62f48ddc841b29cc106c20d10e9106e1e8841a8c7f1e1431fc58d0c7f282431f487d8ba22bea43bc43710ef1cc443bcddd10ef145456d4875804221d600d8875830629ca438cb5b14e921be53a886f84ee14ea3ddccbd15f11eae1ba80a28ecf2bfc3b3ca250ecf1d9c69746878d0e29da1e5cea5079715a41e5c3cb14ed06e649881b889cb13943dd471993ee1c66267871994f21c66498886e8d83298c360c10112d919163228a768d2f29dc34bc9330e311a265a28a7488eb11d4537466d94ce19b6059866d8a1a2df22b6c6090ad918ae6888d268adb15b4591433794ea0cde51a833783b60cde19b86968b6f1b0c3d5459394e6164e18085938b6e12ca284ca610a131e24284c5930a131ba4284c3770d110fbe1da83ef827a0fbe1f786c0832f065c53141b194c606c628481b18c5606c604781b08af315e4336486f89a621be26589ea82f304a40bc4867841e096a432c93110cb29a4432c1e910cb27dc5bf484d94ea213651a898082df05bc34f423b8f0a08ea41cca6910731b6c2a04215854a0852343c67d0d0f2cb434348318b0613461da84d18372134651a84d190ae134213fcced04fd20762888a6e8e2329a4388ca730e232124388c9f90e21184e52486138c26251a0c7c18f075508ce2548232861f2574187c6bb061f2b6418748158962205625482d4889729bc225c37b089700cc22548138952204e16288138996127a28fc6e90a3d202e539880b85821f12404c4ab0efd1056533841582aa105613e8a64882329a4208c78301b1040608084118822105620a88be8ff3295c3fcc9130d791dce23f880a8c870594321c64314d91b764098a78866f098c19b46c58ce21d4a354c85f0d532184354ca6d0d531a8c10c413594d604d609a883c8d4f29cc353c4b10d4f27dc353c8c70fe5175e10e85d78436175e53b85d78b32175e49886c48b6304cc1ff456d8bd22bda1c5c38b077915660dc8a7889a31ebc53c44a394ce128e53484a38346128e53684a3946a128e2ee845c89172184245c85f0d45)) (q (ReplayFast.packedGroup 6 0x33e40c942df85da0b7e69782df88460b7e16f8315996a0e8a176c2ed14cd0c2e535830b9a060c2e30b862a85df1fac177c53905df1b0c30942ed82ca29ea0a0c6cd02830504176c69105db199421f42e1842e0fa216fc00b05bf1c7c16fcced19f50afe00582bf99fa1c7a154ccfd0553344440b429794c60a5e6178297832a0572141cd03050729ac141c00b05071c84141c71f0507185c141ccef19f509d60088338819f29ec067c0cf04eb05545334185825e0612123caf7048f1bf4123c2b9048f14bc2aa419d94d206762c6819c841b29e4106c4c7081d033e067820d801a29ea067c849019f033c106c20d048f2994123ca7b048f25fc123ca61048f1ca453740cf94ca033e4f080cf93b6033e42480cf94ea033e42880cf909e033e12380cf94c6033e067827587ca29ba123c06114d1033e53680cf815a033e0fd80ce841b2994106c9e1041b2124106ca75041b29ec106ca6f041b0834123c729048f2984123c97d048f29dc123ca0114cd0836424820d94f60836537820d91520836532820d93c208364ed820d90a20836427820d94da0836351820d81a60836530820d90f208360fd820d920a29a20f2cdcf03cb37640f2ca7103cb11140f2c53f1b71071e74481c78e7e071e2ff81c7900e101a0e2ca75038b09b452341239602048e091864883070b0458c4173888205ce4fe890882af0554533412582da04960af81258b5a04962bd8a66824729bc091c21b02e503de53a80f784be125a061ca7501870b64061c9b501871f2413a403d807a030e53180c38b86030e53080c38bba030e0fd80c394f6030e00680c390f229ba01eca7b007b003401ec03d01872984061c0f314dd027e53a809f871e0bb201eca6f007b299c01eca69007b048c01eca67007b05a401ec0c3007b29cc01ec551007b178c01ec5e5007b12ac01ec5dd007b28d401ec37b007b0b1401ec00d007b027c01ec6e7007b00f407bc1fb01ef079407bc92501ef233407bc00101ef27b407bc7f501ef12c407bc82301ef12b407bca7701ef1f1407bc67501ef01d407bc2ef01ef0ebc07bc44101ef08a407bc0a101ef024c07bc18301ef11dc07bc49f01ef00ec07bc30b01ef0c5407b412382aa2992079c5d101e70afc53a40c3801a030e0fd80c3818603ce2f180f394ea03ce4ad80f384be29ba061c09f018729a4061c00d018707ec061c0c301e729d4079c95b01e7097c53740c78e1a1c02061c5e5018d027e04f8a6681770dcc272409f94f6027e04f80bb94ea02ee00680bb83f602ee4ad80bb84be29ba04fc03d013f178c04fc5e5013f12ac04fc0c3013f00f404fca7b013f179404fc5e3013f12ac04fc09f017702ec079ca6b01e704d4079c5d101e72984079c1e101e705a411440c394e6030e49b8a68817729ac05dc4cb0177188405dc13d0177179405dca350177003405dc00101770b7c05dc3c30177249405dc4f90177127c05dc4b1017727bc05dc849017729cc05dc629017729dc05dca69017705ac2da409f8ba2027e530809f8bca027e2f1809f8956027e2ee809f94d6027e0f6809f94f6027e006809f811a027e265809f807a027e0fd809f8346027e247809f88fa027e248809f94d2027e49b809f94e6027e05d809f924a027e0ab809f841a027e04f80c3818603ce0918384813f049404fc5e5013f178c04fc4ab013f29a404fc937013f29cc04fca6b013f027404fc12f013f06cc04fc1c7013f027c079c0f3038b27dc0e2c669038b15040e2c7830671055e535815794f6055e0b48776824b0234092c477024b1464092c03b0305048e22487a281e70a5c53b40f18076146205dc001017705a43bb404f94c6013e022834e807b00f4027ca61009f1744027ca75009f0b64027ca6f009f2c64027c00d14f500f601e804f82ae013e53d804f91aa013e0fd804f9436013e531804f809e02ee05d80f1826a299a05dc46f017705a4533404f9436013e50c804f89a6013e3928a66807b29ec01ec0bb007b235401eca63007b275401ec9d3007b275c01ec399007b0e3c01ec397007b29d401eca71007b249401ec0f1007b204401ec0f3007b0d4401ec21d007b00f4027c2c5009f11ec027c2e1009f29cc027c125009f1e94027c87b009f04a4027ca6f009f29dc027c123009f013c0e2c265048d00f646a803d94c600f61c7803d94ea00f605d803d872e00f6538803d902200f610e803d93a600f64ea803d81e200f61a8803d873200f6079803d924a00f63f0803d82ae00f653d803d94d200f650d803d94d600f64eb803d938e00f65aa803d942a00f6507803d89a600f60fd803d807a071650d81c5826a299a01ec395007b078401ec071007b1f7c01eca73007b098401ec7a5007b1f0c01ec8f9007b29bc01eca77007b110401eca67007b00f40e2c2a9038b0714141ca6f050729a4141c5c5050716e4141c2930507164414141c58d3e07164d681c5838a12621cac8d5072b298c1cac38f072b29d41cac0bb072b24941cac001072b29ec1cac229072b05a453342478f9e29920e2c77d038b1d0c377415794f6055e006815791aa055e53181579436055e53581578922055e0d28157834e055e0ab81c58176071650d81c594d6071653d81c5924a071600081c58eee07160b48a6682af29d40abc38f10dd02ee53d80bb8176055e53b815782ae07163348a6882af) (q (ReplayFast.packedGroup 6 0x1560008055859a01562a8805586e20156467805594c601561b580558a8e01561cc80558d3a01564198055905e01560be8055830e015602a81b183620a76224829d82320a763d1829d8cea0a76065829d876e0a76530829d94da0a762e3829d8c6a0a76004829d80fa180a0d8c9f5036329bc0d8ca01036324f40d8c001036319f40d8c00d03630b340d8ca6f03630dc40d8c36b03630e640d8c5510363224c0d8c03d03631a940d8c1b1053b1e1c53441b18c0606c60b084e480ab29c402ac7e100ab1a9c02ac1af00ab098c02ac00d00ab1b1402ac2cd00ab29bc02ac37100ab0dac02ac39900ab154402aca6300ab151c02ac69d00ab20dc02ac18700ab299c02aca0100ab07dc02ac00300ab001c02ac93d00ab000402ac055036311240d8c447036329940d8c7b914d101f63c6855a80ab003402ac2cd00ab29bc02ac37100ab0dac02ac39900ab233c02ac55100ab29ac02ac11900ab1e8c02ac8c300ab250c02ac67500ab032c02ac47900ab123c02ac48300ab008c02aca6100ab29b402ac58300ab171c02ac05100ab015403ec1b100fb19ec03ec7cd00fb04bc03e41af8d4e06be36281af94e206be3f081af801a06be0b781af873206be53781af84be06be24881af94e606be1668894800f29bc003c007035f033c0d7ca73035f0b240d7c9e1035f276c0d7c6a7035f1b140d7ca67035f00340d7ca7d035f05840d7c001035f032c0d7c675035f29b40d7ca61035f00f43d8400794ce001e00381af82ca29b2003c6c5000f29bc003c25f000f1a9c003ca67000f24f4003c00d000f0004003c03d000f001c0d7c6e7035f00f40d7c6c5035f29bc0d7c25f035f1a9c0d7ca67035f00340d7c001035f15440d7c347035f298c0d7c79d035f074c0d7cb7d035f05840d7c62b035f05540d7c169035f181c0d7c627035f1d34532400794e6001e3e380078a0e001e4fa80079462001e51680078406001e0b080078cc6001e53080078a52001e363800794c2001e4fa80078f12001e48580079316001e2b580078f7e001e3018007853a001e0d780078f32001a363c15514c91a9e53386a78d4e1b1e53386c791261b1e36d8a688d4f1b1c353ca350d4f299c353c6c70d4f00f435346c782ca29b2362ca670d8b1b14363c16514d91b1653386c594ea1b1651a86c5807a1b1653486c58db61172353c45d14d119d653a867584be19d61ba86748923033c36341438002050e0a18491828a1246131849194ae2c121edc37b0921031e06383da8d3f04dc161c2c7058519de274868a8ceb29d433ac4e90145085610a8a6e8c471e74311466988a62842333ca730ccf01d417c466394ea198e3a588788c5705ac53345a394c6168e2e185a28c5329d4314c25f10e10ab64dd82ad94de0ab61568a708c4b28bc537444b94de112e12f844a8c432d7c310c5e90a71184e2e186138f62299a303c0b30ffd15ce59785738ae617a62f48dd885c329d4170c5dd10990a9653782a588820a9608182a592860a963b5896e83eb29bc0fac2a505c1022e04581f486bf04a41afc67106bf29dc1afc4a90ce903fe53180ff81fe0d7a2f0c7970bc327942f0c1a30401135636f84d48ba72d942e9cb1715890d4e1a985d38f6a174e65a841a83af33b40ebca6903af289c0ebc49d03af185c0ebcd050c0905e60eb81788b8b07742e2c19f0b7309042dcc599156516d653185b5985a16d644c84308b632be42d8c87301d9169e21685a79076222a2cbc4db0efd1656302859590e610a22c8ca630b2307b4469450793ea141e06788ee89af29ec26bc8890e2509e613c8a64857309c43a440bf94ea02fe27480bf96fa02fe51980bf817e135a0f8c39b03e1089653682258bba155a111cd0d1669088636d8221801a088651c8536841736ec105ca6f04172cbc105c57304170ae4105cdd9041714bc105ca490417370c105cae912a1026651880998446026611080998416026611280998a0e0262076c0ed0b231ed42c8ccb516610ce638e8338869f12141a7c271069f1c7c1a7c749069d045608a8a7a8af321442bc415d862a05722b9cdf5145515966fa8aa08a7337d439a452b9be62a8228dc5e10e5914662f08dde886f10dc39644f99a4a289224ecd2515ad0e8e1d18cfc80170e8c005427184e233f2242c271001502be05785d2885302bc30343d1815e33e21a9c3d10b290bce1e882f281db03b42ca427f84ae1212009c01310cd0256214827e8117022c1a9404d82d61272025c16514f500960c08025804a012e04a804b809a012a272c72f14e90276535809d94f2027604e85b0893f1d6453d43678ba20d9a20fc41f14d903460688a6880631bac018449982aa29ea24bc87d14d902ee16080ba892327e43534233858a08ca071c0e314c111ee42b87f688e706843f844638a56298a176c15514cd0afe0aa8a7a855334bc154c3d105530bcc154c27105531894154c2bf055328a4154caff05530aa4176443f94ea10fe12f843f89d2146a211c4e9155d0b7e6dd82de883f173448244079262073a1caca65072b1e0c36242a9996a0aa653382a994c60aa661782a9832a2a0a141cd2f050732d4141c3a3050729ac141cd0305070a0c154c41f055328a4154c62505510e161c7892086a321742d343398e3e0ce21a7caff14510ce64408a2885530aa457f431581da0bca176ccfd05db) (ReplayFast.packedGroup 6 0xe3c320cac50c8328e4320c1690c83209c320ca770c831904325c7850c9716342f6464194e618361608b288c0f196408943038eae0c0a300ca750c0329ec300c25f0c03298c300c38f0c032b14300c1fb0c031724300c8190c031904300ca6b0c0329cc300c6010c0f29e4303c6030c0f29dc303c0c50e29180e53d860385ae2df2300c4ab0cb5176e53d85db801a176e079845c8b6734142d9cd0d0b6729ac2d9cb350b6713e42d9c2ef0b6733b430245a783ae168e1778a2681bf29cc06fce0f01bd15fe6768cf68ad729ec2b5c5d10ad728d422e419989e60fea02ec19900b9156e53d855b93ee156e28887a2888b269c09642b5993e0ad60768558820b36ec082ca6f020b30bc082ca63020b327c082ca65020b2bdc082c445020b3794082cde7020b041415ac60d056b0ad42adc82d0b6d15666768cf68a5327dc294c6a91641141e45a826489df099452f44e592620c12248cae309233acc22c448f843a1ee2135c30504d727a4135c8610ee108de5388237846e09ae1cb826a85470874151c5d705470a8c2bf448d94e6123610d848d89520bea0bcc6cb02f320e40bcc261095903e601e8eda8103298c040c08101f303f428b40f194d203c650480f181f203c614980f182f21b9200dc01b01e30064078ca6301e311dc078c0ad01e1120e2148483877a120e6dd848394de120e37f848381de0bda23fc2d908ff00341b544798c5629ea1f8ca6707e319541f8ca130e1d0f8e49883e38a0e2d9a1eec5b307bb033c4f743a994c20ea660b83a9913205721bbc6ff06ef29241bbc7eb0c490476325811d823a0dde32983dc860724bc1c142fd9a1a075a14ece2d053b1cfc14ece3f053b17fc145c979051509661da8259874e156211dc3030477243c11dc2fd0477298411dc26104770df411dc7850c01089601e8b7083f329e40fcc453055d06c61d485a6835f29ec0d7c45b08fd067611d8a68830f1b34534417d89de19da0b1c1e102c72bcc114414b946a08920a1ca6302870e3c57a40db84fa036a08cc1fb06c5037653480dd8db60672003ca67000f1b14003c00701bb29dc06eca0114dd030e36280c394ce030e00380c3940229da03ec3bd00fb0bbc2aa400780fa001e53380078186001e35380078d8a001e3e3800794e6001e166800794de001e467800786e2001e12f8007800e037653380dd801a037600080dd82ca03765be80dd959a037653680dd80a2037647080dd90ca037623c843a8187055453240bf84be02fe00680bf90ca1e8a03eca6700fb001c03ec0bf00fb1b1403ec93d00fb29bc03eca0100fb037403ec07d0187030c2cc40dd91e203760aa8a64818f371430440c383d2030e0aa8a64817f27dc534408f93a6023e4eb857080ab0db45094007800e0156682805594d6015635380559c9201562b480558d8a01565338055801a01566e7805594e201560008055829201560a3805582960156501805580aa023e759808f996a023e05f808f94e6023e707808f859a023e102808f80fa023e061808f94c2023e60b808f8bb6023e179808f94de023e12f808f9402023e2dd808f8aa2023e1b8808f919e023e1b5808f9d0e023e532808f993e023e531808f985a023e065808f8732023e361808f86a6023e2a3808f8b42023e04a808f9a5e023e2d1808f821e023e138808f8e92023e1a7808f95fe023e2aa808f83ce023e04780c78e62031e5a080c79b8a031e28a80c7965e031e6ec80c795ee031e70b80c79c5e031e06e80c78e8e031e4bc80c7883a031e49680c78eb6031e6dd80c78dfe031e0638119849a046674581199d3e046675581198bd60466226811987ea0466571811988b2046675481199d36046674b811996fa046602c8b7881870004061c74b018502fe4d780bf800202fe3e380bf94de02fe50080bf840a02fe2dd80bf94ca02fe48580bf80fa02fe05f8119946619d205fca61017f0f8c05fca61017f00f405fc7bf017f28b412c407d82ca29b202ac6a700ab1b1402aca6700ab29c402ac7e100ab003402ac1af00ab098c02ac1f900ab07dc02aca6f00ab015403ec07d017f06bc05fca71017f1a9c05fc6c5017f299c05fc7e1017f003405fc187017f058c05fc69d017f0e6405fc1b1017f298405fc633017f298c05fc001017f098c05f407d80fa04660af811982fa046634e8119873204660d8811994c2046629a811994ca046644e8119891a04661b5811986ee04661f88a6880fb299c03ec84100fb299c03ec6c500fb1a9c03ec05500fb29cc03eca6f00fb000403ec03d00fb046403eca7100fb299c03ec6c500fb1a9c03ec1af00fb015403eca7300fb01f40a1ca6f02871f840a1c00d0287050c14ec375053b06c414ec69d053b151c14ecb1514c504665328119888e046644e811982320a76246829d8cea0a76530829d8c060a763c28a688363098c0d8c39903630b6429d407d94de01f6500807d83ee01f649e807d906601f6417807d80fa06c622481b1888e06c653281b18f7229a20a1ca6102870f8c301407d94de01f6131807d927a01f63f0807d801a01f6000807d823201f63d1807d891a01f61db807d8cea01f6420807d80fa050e0a18a6280fb298403ec03d00fb002403ec60300fb1e0403e405594e201560d7805594de01560fb805584c6015635380558d8a01565338055927a01563f08055801a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bf470b43e58eda0f962a586a282cf15b40b3ca7b02cf1b6c0b3c16707cb1724364416794f2059e53781678bb6059e2ac816794e6059e329816793f2059e36d816794f6059e0b383e5808e0f9632d83e583f60f962e183e58b9a0f9653183e589560f961c783e58c3e0f9653583e594360f960e783e5897a0f9232dc6db0cb729ec32dc56d0d9119660b486728caf27e432bc6db0caf210c32bca190caf1ad432bc1cb0caf0d9432bca770caf0ed414346538bb6194e53786538ab2194e36d86539402194e329865794e6195e53b86578f0a0342329c5bb14c9187e531861f83da2062123cd05048d18661e8861990e62ba2304c2b90c130d3c304caff10ed143e598850f8a1e3282302ca390c0b13cc35945fb94de17ee53d85fb86e217ee16085fb86ce17ee36686c88ab329bc2acc5db0ab3059c2acc56d0ab31e142acca7b0ab3097c2acc6db0ab315642fdca390bf713cc2fdc6b30bf707ec2fdc5c30bf7044c531455994de15662ed85598306156636d855994f615662b686c884173a1c105cd050417383c105c51504171cec105c5ff04172b04105c979041738fc105ce2d0417082c2acc5591a19143e598850f8862143e64f850f982e143e350884481bf0c3c06f41678ada059e36d8167946a059e3c281678a1e059e2e8816782ce1dea2edca750bb729ec2edc6db037d175e25f85d793ee2c820dec33b037b12cc0deca910379168e0b4888483931b6c0e4ca35039115ce2cc881c8adb002c36d40df81de037a2b5cd0d07e1159e25585678282165a0d7c26d035d14261f985099c1e142628a85099db614261f98509838e14267078b2e87bf1a1c1efc4b107bd13360fd84cd83a61ac2070c0e1099b03bc70b44af94e612be1bd84af80ea12321f8ca2707e30bbc0eb418f9a0a063e0c78a6a87972ba459940ef9b7603ba187cdc30745082e682820b94d6082e6dd820b947e082e105830f8ae60c3e35d830f83ae370a17ecae905fb0c3c1e840ef81de0bf623882fd8d761812077cdbb01df29bc077cdd901df11c4077caf701df03bc302424795d20bf20dfca350c85035630486fc817f05b405fc15f0d0502563d38095902a02560df84da801729ec005c1550017002c04aca77012b079c04ac56b012b29ec04ac5db012b2c9404ac611012b1e7404ac3cb012b28e404ac761012b142404ac569012b29d404ac4af012b29cc04ace0f012b187c04acc2d012b0c5404accb5012b32f404ac5b1012b0ae404ac763012b34bc04acaff012b0d3c04ace87012b341404aca6b012b186404ac899012b3acc04ace49012b1e1404aca65012b327c04ac8b1012b29bc04acdbb012b133404ac995012b10dc04aca71012b373c04ac515012b152404ac0d5012b305c04ac3d1012b343404ac095017f0fc405fce97017f091c05fc0bf1db50fc653583f182760fc626783f1917a0fc205fca6f017f19c405fc761017f29ac05fca7b017f079c05fc4cb017f276c05fc007017f02fc2b3c7e90acf20342b3c3c30acf04f41f840958b460252123ce0f048f370c123cdd9048f0e8c123c0df048f14fc123c2470acf1aec2aa40d594f6035633880d58f0a035606a856794e6159e537856786e2159e12f856793ee159e4db85678b0e159e2fd85678bae159e37d82848a1329ac284ca790a131434284c13b0a13133c284c3f10a13133453744af94f612be0aa84af801612be53b84af8f0a12be0688a648797176c1e5c61314f50e8e28c8572871b197c325421794f6085e4028a74831f33b40c7c7ed0b4d002e65a800b8016063e2ed818f8c3e063e616818f862a063e65e818f8b62063e1d1818f8e3e063e3ce818f8572063e682818f94d6063e308818f964a063e3cd818f8f42063e759818f94f6063e2b5818f94ea063e0f3818f808e063e537818f9b76063e500818f8e56063e76d818f8cb2063e51c818f8ec6063e516818f850e063e228818f9a5e063e1d9818f95fe063e331818f886e063e0aa818f94de063e220818f94ea063e12f818f9c92063e65a818f8f0a063e532818f831e085e60b8217985a085e18a8217997a085e2d882179132085e64f821787a2085e686821794ca085e1d382179d2e085e53c821794de085e220821784be085e6dd82178746085e00582178f0a085e2c682178cae085e17282178022085e3eb82178a12085e4808217843a085e10b838d84360e361e7838d87960e36538838d9b9e0e36706838d9d120e3651f838d8a2a0e362b6838d82a20e360a7838d8fb60e36416838d8a9e0e362b3838d855a0e3635f838d913e194a0c7ca73031f0b040c7c371031f086c0c7c705031f0dac0c7c973031f147c0c7c38d031f03340c7c261031f0acc0c7c4af031f063c452465994f6196630985da8ca7388c329caeb0ca7292417a456d982e15b6616856d928e15b62db856d944e15b656a856d8aaa15b66e1856d8ada194e2b986539c2e194e71786538e8e194e5058aec899b1334329ca7d14e5133653a84cd84be133643c84cd899a195a325c8a90395063e097818e8bb7176c537464194ea1906274895a8c1b2bbc306c7c91025176e53d85db8bb618360aa8a648c03183453a45db8ad6176e02385db83ce176e3c285db90fe176e32085db883e176e2ed86018c021a52320c56b0c8329d4320ca7b0c83097c320c0470c83079c320ca630c83) (ReplayFast.packedGroup 6 0x38fc02bc97900af2b0402bc0f90a51014e53780538186014e0af805394c2014e092805394e6014e53d805382d2014e06180538152014e3c18053800a014e0d18053808e014e1028053809a014e233805383ce014e2298053876e014e539805386f6014e5318053898e014e0b6805380ae014e02c805380a6064654f81918a2e064607f81918646064618681918736064607e81919442064633d81918262064625381918202100a0b6c16902db22f40b6c8b50451057e53c81c8827b11f409ec1cd05f504d6257849e824b0014092c0a9024b0744092c783024b068c092ca7b024b0134092c0c3024b29ac092c2bb024b19c4092c783024b1bc4092c709026900ce0b6803382be00ca061ca6f018704f4061ca7301872984061c005018729ac061c0a901870494061c153018729e4061ca7b0185056e37185d681871b8c061ca7301870dec061c671018729c4061c9f7018711f4061c1cd018707a4061cb21018700f4061c0c302b7175c0adc7f302b721840adc6a302b7056c15141538f06054e531815394f6054e00281538346054e5308153808e054e10281538c7a054e45e8153809a054e055815383ce054e074815388ee054e09881538756054e0c881538066054e0af8460827b29ec09ec0a9027b1e0c09ec005027b068c09ec1d1027b013409eca6b027b19c409ec783027b104409ec6f1027b1c2409ac0cf026b28d409ac91d0fe904960aa8a7a81e3160c27740a994f602a60aa8a6480e3166c038c57d09410016530800594de00163438005800a01c653d80718e6e01c60b4807194e201c6054807180e203c653280f181e204962a3812594ea049653d812584be04961ba812589ba049605981258b0604963d1886481e32984078ca6f01e30014078c04701e329d4078c0f1024b0e1453540f194ea03c653d80f184be03c61ba80f18d9a03c6078812594ea04961ba8b1481e3298c078c79d01e31374078c1fb0d9101c653a807194de01c653d807184be01c6038857a815329d4054ca7b0153097c054c16901532804054ca09015329e4054c205015316ec054c3b70153114c054ca33015318ac054c165015303dc054c67501532994054c43b015318a4054c1fb01530004054c783015319c4054cabb01531bec054ca630153194c054c1250153054c054c1e701531e74054c443015328ec054c8ab01532de4054ca6b01531be4054c1ad01531a3c054c58b01532764054c863025901c65bb83a4800b0014038c16d00e3057c038c8a100672994019c783006709f42d640058d0e00163628005800a00ce019807194ca01c633880718f0601c639b807194e201c63d280718a9201c651d807194f601c6504807180e202a635180a982ca19f2038c5850df100ce0aa8a7a800b2984002ca63000b02a4002ca6b000b1a1c002c737000b29c4002c6c5000b011c002c83d000b0e14002cb03000b04f4002c399000b13ec002c047000b02a4002ca6b000b2984002cb03000b0e64002ca63000b0234002c4cb000b1f34002ca7b000b29bc002c169000b04d4002c46f000b20f4002c12f000b0e14002c1ed000b1a1c002c6c5000b00cc002c447000b1014002c3c3000b160c002c0ab000b01c4002c06f000b03fc002c23f000b0984002c00501e3281c078c0f10db513ee53284fb8ce213ee3c184fb941213ee42484fb946a13ee01e84fb8f1613ee27d85f2880b1014357c8490d5f28d4357c03d0d1502a634380a98e6e02a653880a994f602a65c980a98dca02a653280a98ce202a63c180a98d0e02a636280a98f4a02a653080a994f602a653780a994c602a60b480a98d9a02a650480a98dce02a635180a988c202a637d80a981521abe3d186af84ba1abe0b086af96fa1abe05586ae8dcf1b3420846e582aa29ea054c58301530f14054c0a90d5f01dc35746c78e0e1c0a362ca7b0d8b29e4362c62b0d8b0554362c1650d8b2994362c6c50d8f0804363ca630cf91b1653d86c594de1b160aa86c594ca1b1633886c58f061b1634386c582d21b1631586c5876e1b1622986c5840a1b1650486c594c21b1636686c597261b1653186c588c21b1633f86c595761b1612e86c584ca1b1605586c580ee1aba311c62314c51afe53d86bf82be1afe0b686bf8b761afe53286bf8f061afe31585ac8d0f29ec343c6870d7f05b435fc15f0d7f055435fca650d7f1e0c35fc62b0b591a1e53d868794e61a1e35f868794ea1a1e16686878b761a1e53286878d0e1b1653086c594de1b1612f86c582d21b1623486c581661b162c186c58f46219235fc6870d7f29ec35fc6db0d7f28d435fc03d08b9037e68280df831e037e6e180de8d67079c026469d94f61a76532869d8ce21a763c1869d94de1a7622d869d84ae1a7620a869d95761a76230867e8d0f29ec343ca6f0d0f29e4343ca730d0f05a4343c2050d0f119c343ca610d0f1acc343ca7b0d0f29bc343ca790d0f05a4343c2050d0f29cc343ca610d0f1a1c34eca630d3b1dd434e46b3917a19d2353c16d0d4f057c2d6469d917a08a2343c1550d0f2994343c1650d0f18ac33eca350c1d11860a9846188c20e2233bc1fb0fdd194e32986da8cb7196c33bc0f314dd196e36d865b8ada194e3648a7a870b0e14531461f9262187e26d88b88bb7097c300455986e615663a5855984da2dea0ebcb0f03ad152e0f08264897b)) (q (ReplayFast.packedGroup 6 0x11e023809982be02660c8809883130e9c1434099800a0266023809982da026653d809982d202660b080998db60266530809994d6026650e8099840e026649c80999276026604c818994c6062653a8189865206263148a6e81331e7404cc9a50d91011e002804782da011e53a804794f6011e0aa80478c56011e53280479832011e64f804786a6011e0b280479a5e011e0b4804782c2011e4fb804785e6011e71180478652011e023809994c20266002809994f602660b68099813206260c8818992620626103818992ce0626537818994ea062653d818984be062643c81898a42156a04cca610133001404cca7b013305b404cca750133058404cc16901330ca404cc155013318ac04cca6501331e0c04cc189013329ac04cc79d013302e404cc87914dd011e53c80479d2e011e2b480479262011e20380478ffa011e04c8047840e011e53580479a0a011e15c8047869e011e5168047941e011e57f80479832011e530804794f6011e429804794e2011e02381ad94ea06b61c281ad996a06b620d81ad9b9e06b672481ad86a606b63c181ad9a5e06b675981ad9db606b653781ad9b7606b610b81ad90f206b631481ad886e06b651f81ad9d0e06b60fd81ad817206b661681ad8b3a06b630881ad8fa606b662281ad96be06b61ce81ad87a206b66ec81ad9a1a06b61f88dc2832305840c8c50d0323198c537418994ea062653181898c3a28f20b6ca7b02db27dc0b6c6db02db28d40b6c45d02db27940b6c6f502db24ec492415f926222e20a9ca7902a727a40a9c7af02a7134c4a740c385e6030e1a980c38572030e57f80c3947e030e74380c39d2e030e71180c39a0a030e20d80c3848e030e6e180c38c42030e6ec80c38186054e1ce81538aca054e3e981538dfa054e0fe8554824b36ec187407b872201ee2a9807b874201ee0f4807b80f6103207cc771119103de03a826481e32874078c47b01e329ec078c1af01e30ed410340df8db6037e45d853681530fe4054c31d0d81014e2928053961603a2019ca1b09c900165308005800a00ce0298033834e00ce0d28033815200ce137803394f600ce002803380a600ce0aa803394ca00ce31580338066037e2398a3481530014054c05301530694054c1a7015300cc054ca7b015329c4054c547015302a406fc15501bf05a406fca6501bf29ec06fc58301bf29e406fca6f01bf099406fc7a310c9030e74380c39c46030e28e8b12817f36ec05fce0f017f33b406f40a9806602a653880a98a8e02a600280a980a602a60d280a9834e02a656980a994f602a60d180a994c202a609d80a9876e02a622980a98c5602a60aa80a982d202a65be80a994ca02a63c180a98ce202a636e80a9926202a604b80a9815202fe53980bf88ce02fe4fb80bf833e02fe2cc80bf8d0a02fe09a8a6e81532994054c67101532824054c17b0153068c2e240979576025e12e8a6e80a7014c04bc033012f29ac04bc79d012f29ec04bc005012f068c04bca61012f058404bc169012f1b2404bc1fb012f03dc537405984ea016636480598cee29ca02bcb8b06a5014e019805394f6014e5c98a6a80672984019c03300a729d4029c05300af011c1c2403394c200ce0298033971200ce002803380a600ce5308033808e00ce02b803380660166532805994c6016653d805996060166537805994e6016616280598ce201660d28059834e01660d1805982d2016613280598b4601661bd80598eee01663c7805993ee01661078059861201660168300806700cc02cca7900b3373c02cc00500b330bc02ccc1900b3298402cc2f300b30a5c02cc5b100b309c402cc05300b333b402cc61b00b31d9c02cc1a300b3068402cc059012f015c04bca65012f34bc04bca63012f065404bccf7012f327c04bc0af012f169c04bcb41012f0ce404bc51b012f19c404bc783012f29c404bc1a5012f069c04bc047012f104404bc6f1012f1e9404bc6a3012f32d404bc6d5012f1c2c04bcd05012f10a404bc07d012f371404bc1e5012f188404bcdd9012f159404bc097015303e410c4097812e02a653780a994ca02a633880a98f0602a650480a9833e02a653d80a982d202a624f80a984ca02a641880a98f4602a622480a9831202a605f80a983ba0f1a04bceb3012f0e1404bce47012f2c4404bc49f14dd00ce02b803394de00ce002803394ca00ce53d8033876e00ce0298033834e00ce13e80338f0600ce28380338066025e3d1809788c21bea02bc00500af014c02bc1a500af069c02bc05714dd016660c805994c2016665a839e80af29ec02bc16901e1014e5308053800a014e531805380a6015e537805794ea015e056805794f6015e04b843e80a729bc029ca7b00a7014c02bcc1900af0bcc02bcc2f00af298402bc29700af16c402bc27100af0c2c02bc48500af1c7c02bc00500af1d9c02bc42b00af29ac02bc61700af340c02bca6300af065402bc25700af05a402bc73700af16ec02bc20500af080c02bc25500af29cc02bce0f00af327c02bce4700af33b402bc3d100af02bc02bc42900af1f7402bc51b00af145402bc7e300af34bc02bc3bd00af371402bc3a300af015c02cc059015316ec054ca7b01531afc054c3b70d39016653c81c880af3a1c02bca6500af3acc02bce2300af054c02bc51d00af29e402bc73b00af17fc02bce2d00af) (q (ReplayFast.packedGroup 6 0xbe516802f84be00be36d802f8f0a00be160802f86e200be376802f843600be017810386d6040e081812f8dd204be1e9812f873204be296812f935a04be2ba812f8df204be3358a9a802f383400bc30f002f38b400bc017025f3a24097c3cf025f0314097c671025f0b94097c0e3025f0f4c097c317025f14b4097c9a7025f16e4097c6b9025f26b4097c24f025f20d4097c421025f0a24097c6df0d0503ae36d80eb94c203ae3c280eb81a229da027ca7b009f0554532401794f2005e2ff8017809e005e0a88017802e2bda041c021010729bc041ca7b01070b1c041ca61010700c4041c5c301071b6c041c79d0d91013e74b804f94f2013e711804f8bfe013e0a8804f95ee013e0c8804f884a013e1a281d6806327e4018ca61006329ec018ca7900631b6c018c785006300c4027ca77009f0344027c5bb14c900c653a803194c600c61c78031947200c612f8031888200c61438031940200c62288031876a00c61d9803185b200c63398031859200c60e38031839e29aa010c2c7004329d4010ca7b004329bc010c25f00432984010c6db00430084018ca7300630b04018c37100630a343d84021804200c636d803194f600c63098a60805f1bb4017c86b09a9008653080218b1a008653c80218062008653b802181d6008620680219a5e008653c80218062008653b802187c6008660b802185e60086650802186a600861a780219b76008615c802195fe008621b802194f60086537802194ca0086223802183160086530802194d60086099802194c60086163802194ea00861c78021825e008636d802193f20086498802187ba008614c802189a600862b480218b1a008612f80219d2e008672480218f0a008665a80218836008612380219b86008628c80218c42008618180219db600867598021809e00861c7802194d600860468021866200861b88021810600861788021805e0086010823e809f3834027c219009f195402740eb8db603ae49880eb8f0a03ae01e80eb8b9a03ae07586ac860729ec181ca7506070e3c181c9f906072984181c58d0607097c181c6db06071e14181c0cf060711fc181c55106070df4244403194c200c62c6803194f200c636d8031863a00c620f8031860600c601e8030863b29ec18ec15514c90c0e53083038db60c0e20f830394f20c0e163830394ea0c0e537830394020e3216ec2f305bb32f416ec05705bb10c416ec6190ad500c6018864a85b328e416cc36105b30fac3d142c794c20b1e53d82c78db606fa15dc7cb0b790ac659981d6854708f4151c6a31295089e3a78227844e1ef214ec7070d950a5e71182978e2e0a5e12a8e2c84df388c137c74104df1cec137ce2d04df1474137ce0d061d09761fb859484ab14ac12ac5e90ac9075e28d81d7824a075e28a829c815f075c057c873015d050e6e781439b86050e6ec81439c46050e21b8143947e050e09281438a2a050e71681439d0e050e71181438e82050e2ff814382860e7210cce870433373c10cce230433370c10cc1250433376410cce2d043321b410cc74104332bdc10cc5ff02873a1c0a1ca770287005c0a1c19102872a3c0a141c794c6071e04681c7871e19320a8ce9702a3388c0a8ce1702a31c5c0a8ce2902a325e40a8c92d02a30f640a8c7fb02a309340a8cea502a33a9c0a8ce3b02a3267c0a8c42711d902d61ba80b482931e0c0a4c14902a3054415841b38a3606ce09281c682870d141814139825e29ca027ca63009f0cac027413383da04ce4d88738825f0b64097c2dd0395038e31880e38b0e147a010c02101c704bc071c1b301c72a4437740b5948629d2040ca63010302b40a1404194c201061bd804194c601060f68041811a0106034804181fe010653c8041899e010609d8041889e01061ff80419052010604080418b1e01062598041808202d607180b596de02d605380b580f202d61cd80b5826602d605a853c826729e4099c2c702670b0c099c31902670eb409c408194c602060f6808181fe02062708081811a020653c8081899e02065388081810204ce3998133847e04ce09982199052086611c8454842f29d410bc5d1066d07f61648544805738b401541d19b8a07466ec853e838f14540e341af8efa2e1a0d6c2c1035b0e3c4de401f8042007e00f86248323051c0c8c1490559028e0a780a382a20ab200bc01701470064312409994e6026616080998676026619a880a808f29ec023c155008f011c04cc1910133299404cca610133031404cca7301330264051ca7501470dcc051c1cd01470584051c2c9014729bc051c25f014714ec051c0a3035b083c0d6c30d060106460028191808e064653d819182aa06465328191818a064604c81919832064664f81918c5606460b281919a5e06460b081918592064676d81919c46064665a819188360646759819194c20646539819194ea06461b981918d120646616819194c6064642981919b9e064653881918a3a06467248191983206461798191993e06461a9819184e2064653281918f06064653781919b76064616f819194fa06463318191842e064615a81918172064645e8191832606463ce819195fe064621b820a8133055404cc62b0133299404cc78301331a9c04cc0c50133059404cc6db013328d404cc861013319f404cc91d00f5011e002804794c2011e53d804782da) (ReplayFast.packedGroup 6 0x29ec02bca6300af29bc02bcabf00af28d402bc05700db2474036c14100db175c036ca7700db1104036c08300db00f422e405794f6015e0aa8a6480ab3a5c02aca7900ab29ac02ac6db00ab005c02acd2f00ab29ec02ace2300ab28e402ac00d00ab3b6c02ac03300ab29dc02ace8900ab015402bc46d00af2c3402bcc1900af0bcc02bca6f00af0b7c02bc06d00af29d402bce4900af0dd402bc08900af050402bc76f00af32d402bceb300af175402bc5d900af32f402bc64b00af13b402bc057013f29cc04fce0f013f0b2404fc271013f147404fcced013f207c04fc30b013f33dc04fc9b9013f2bfc158408994f602260aa8a6480db29ac036cb9314f5015653c805594720156535805594f6015600680558066015653b8055802e0156531805580da015653780558882015602a80838282020e3c180838066020e53b80839436020e36d80839502020e48e808394e6020e25f808386f6020e10d8083854e020e5b880838f66020e27680838fe6020e1da808385c6020e2f1808384c2020e37080838252020e14e87c080db2994036c15514f5015653a805584be015605a8055858204e2028ca6b00a305a40b1404f8f82013e2c2804f8d8e0c42018c0af144d009e6178027996a2cc2012ca75004b02b404f402395e6152a010ceb30361005e36d801794c2005e3c28017804a005e53980178b1a005e013801794f6005e163801794ea005e00b80218042008e2e1802394de008e01180318bde29da013ca7b004f05545324025804e009651c802580420096012803194c200c6163803194ea00c61608031802e00c653d803194de00c645e803188d200c6018804f8042013e530804f94f6013e2e1804f8db6013e3ce86c8806329ac018c4cf006304ec018c16b006301545be40278042009e53080278b86009e36d80278f6229ea012ca7b004b055453240218db6008653080218f0a0086010802594ee00960128027804e00c60688a72804f0b1c013ca7b004f298c013c027006328e4018ca6f005f176c53a4027858e009e53a80278582009e53d802794c2009e013802f86ce00be1b88a6e804f1b6c013ca61004f1ec453d402591122992010ca7b0043005c010c2c7004329d4010c021004b06245374021805e00860108025802e009653d8025858e009653a802594c600961c780258db600965308025806200960fd802594de009612f80258226009613e802594e6009605880258022009624c80258c06009616d8025811200962e9802581820096013802586660096012804f80da07e2018ca7b00631b6c018c7b114c100be00b802f94f600be163802f94ea00be0178031831229ba017ca61005f00bc018c5cd00631724018c4ab006300f4018c1fb00630084018ca7b0063298c018c2c7006329d4018ca6f0063097c018c11300632304539402f802e00be36d802f858e00be53a802f94c200be53d802f94de008e0c487b0804312645324017858e005e724801794ea005e60b801785e6005e242801794c2005e697801794f6005e711801794f2005e74b801794de005e12f80178042005e51c80179d66005e00b802394e6008e70780238a3a008e0e180238306008e300802394e2008e6e7802394c6008e61680239132008e1d4802380ae008e13880238e3e008e0178023996a008e21880238c32008e0c9802395fe008e2158023809e008e60b802385e6008e163802394ea008e53d802394de008e12f80238042008e51c8023802e008e53980238c02008e5318023985a008e1d4802380ae008e138802394c2008e44c8023805e008e65a80238862008e30c80238326008e24280238e3e008e697802395fe008e21580238582008e23480238306008e1b880238a3a008e70780239d66008e51680239462008e74b802394f2008e72480238f0a008e71180238882008e14380239402008e10d80239db6008e071802392e6008e011803194c200c6163803194ea00c653d803194de00c612f8031804200c651c8031802e00c653980318c0200c653180318f3a17ea011ca6b00473414011c2dd004700c4011c1d700473a24011c3cd004722b4011c6ed00470144011c023104d013e53b804f9d0e013e2b4804f809e020e53580839a0a020e16e80838a36020e09280838a2a020e71680838e76020e71f80838bfe020e4bc80838eae020e49680839d3a020e75580838bd6020e226808387ea020e571808388b2020e75480839d36020e7458083849a020e17580839b76020e6e1808399da03ba027ca63009f1b6c027c79d0d9100c653080319d4a00c608e803187920332017ca7b005f055453240178042005e163801794de005e69780178106005e0278017996a005e07580178062005e6dd80179472005e39b80179b9e005e60b801785e6005e65e801780ae005e15c801795fe005e51f8017869e005e21b801794c2005e2e180178f0a005e3eb80179a0a005e53580179132005e538801793f2005e2c680179d66005e51680179462005e53a801794f6005e12f801782ce005e53c80178db6005e72480179c46005e2208017850e005e500801788a2005e1d98017876a005e76d80178cb2005e616801785ba005e6e180178c42005e6ec801784de005e00b802f94ea00be143802f94f600be220802f94c200be2e1802f947200be39b802f94e200be4fc802f8b1a)))) (q (q (ReplayFast.packedGroup 6 0x6400ec3b5003b1ebc00ec86101990066531801994de00660278019816a006653d8019802e006602a801980da0066015801994e6006651c801994d600660e680198162006600680198db6006648e801993ee0066135801989a60066019801982d200662298019815e006611f80198032007653d801d801a007636d801d809e007651c801d80da007648e801d93ee0076135801d89a60076015801d94e6007600b801d839a0076535801d80660076537801d94c6007602a801d89ce0076271801d871e007600e80398072022604c87ae8073015401cc131007301b401cc783007329ec01cc6db0073005c01cc6b301110076531801d85820076379801d815a00760d6801d88ee007646f801d81fe00760f384968033391c00cca63003328e400cca6f0033013c00cc9f7003301b400cc671003329ec00cca6b003300cc00cc02b003329cc00cc1cd0033003400cc6db0033247400cc26b0033006400ec4d3003b00ac00eca73003b01b400ec783003b29ec00ec055003b114c00eca6b003b1b6c00ec017003b0e9c00ec829003b158c00ec541003b1cf400ec709003b029c00ec0390f81006674380199d66006674c80199a5e00666178019862a006665a8019997a00662d8801984e20066185801995fe006614180199db6006628e80199c1e006671180198032007600e80e38a5e038e17680e38832038e64f80e383ae038e01383ca819b217c066c887019b1a8c066c71b0cf102d603680b58ce202d64fb80b5802e02d601580b594e602d63c180b594d602d605380b58e7a20e2058c8bd0163298c058c5e701631e44058c49b01fd02be37980af8d3e253a04cc8e30d51013e00b804f8056013e539804f94de013e1bd804f94f6013e02a804f9a5e013e617804f862a013e535804f80da013e51c804f996a013e65e804f8b62013e138804f8616013e57f804f8506013e006804f9db6013e28e804f9c1e013e3c1804f88a6013e36d804f9c46013e53b804f9d12013e1d3804f89fa013e220804f8106013e676804f9d32013e414804f99ee013e599804f8132013e51c804f94c6013e539804f8582013e056804f871e013e13e804f903e013e358804f8cf2013e471804f83ce013a04cce4701333acc0eb408994c6022622980898982022636e80898202022622e808981822df2027c0ff009f026411f402b80da00ae3c1802b94f600ae535802b802e00ae027802b805602263ce80898296022653a808994de022643c808982d602e2015c04f005729ec015c0170057298c015c02b011328d4044cabf14dd00ae531802b94de00ae015808994d60226036808994f6022600b8089809e022655f808989e2022633880898db6022648e80898f06022622e8089809a02262f180898fea022638486f0805729ec015c6db00570154015c0170057298c015ca6f005713c4015c7af0057013c015cabf005734bc015cc2f00570c54015c06d005732d4015ccbd005716c4015c27100570c2c015caff00570a0c015c19500570044015cd03005729dc015ce89005713f4015c3fb0057391c015c21700573064015c39f00571864015cb330057146c015c089005734bc015cc2f00570c54015ca6b005701b4015ccb5005732f4015c5b1005709c4015c30b00572bfc015ca7b00570044015cdcf0057005c015ca6300570654015c0550057013c015ca6f00571b6c015c4f100571ebc015ca7700570fec015c21700573064015c39f00571864015cb3300572d04015c2830057146c015ce4700573a24015ca71005727e4015c4530057185c015cd030057388c015ceb300572284015c45d0057327c015c03d005733b4015c14900572094015c82900570974015c2ad005723b4015c3bd00572d7c015cdc500570794015c73b0057120c015c255005717fc01540899db6022614a80899d66022674c808982aa0222054c017015329ec054c4f101532afc054c42302d9027e269809f898e2d82027c06d009f28e4027c04f013f11e4307404f94de013e53d804f801a013e51c804f93f2013e036804f80aa013e229804f94d6013e36d804f802e013e531804f82d2013e278804f91a2013e3d7804f9306013e0db804f89a6013e04f804f8dea013e49d804f809e02a653a80a984be02a627380a989c602a61c780a9815a02a605a80a9865202a609b80a98152130204fcd2f013f30bc04fc315013f01b404fca39013f32d404fccbd013f16c404fc271013f0c2c04fcaff013f29ec04fc00d013f005c04fca6f013f298c04fc4f1013f06dc04fc4d3013f234404fce99013f1b6c04fc055013f1ebc04fc195013f0a0c04fcedb013f004404fc453013f340c04fca77013f3a2404fc4fd013f20a404fc563013f027c057c15514f5027e64f809f813e02be53180af85ae02be1488080813f391c04fc217013f306404fceb3013f0f4404fcb33013f146c044404f8ce2013e3c1804f923a013e0c6804f924a013a044cdcf01132d04044ca71011336ec044cdc301131884044cdd9011309bc044c105011317fc044c297051501b653d806d82aa299202bc3d714e900ce51c8033801a00ca02aca6b00ab1b6c02ac01700ab29ec02ac05500af015c036c79d00db01b4044c7830113052c044ca6f011321e4044c1fb0d9101b653d806d82aa299202bc05500af29ac02bca7900af1b6c02bc01700af) (ReplayFast.packedGroup 6 0x2afc036cc2d00db0c54036c00300db07ec036ccb500db32f4036c5b100db09c4036ca7700db01ec036c84b00db1d24036caff00db10dc036c01100db373c036ca3f00db0314036c93100db081c036ca0f00db3b6c036ca7100db15a4036ce8700db3924036ca2d00db28c4036ceb300db3a5c036ce2300db024c036c04f00db28e4036c01700db29bc036ca3500db29d4036c37500db29ec036c25f00db0b04036c36b00db0e64036c2df00db00cc036c87900db02dc036c0b300db209c036ca7900db36ec036cd2f00db2afc036cc2d00db0c54036c6db00db000c036c1fb00db32d4036ccbd00db16c4036c27100db29dc036c07b00db212c036c74900db2bfc036c43700db0044036cdcf00db28fc036c0c500db24c4036c20700db283c036cedb00db29c4036c56900db19c4036ce8700db3924036ca2d00db28c4036ceb300db3a5c036ce2300db1a44036c69300db01b4044cc9f01132cc4044c0890133091c04cc0c30133370c04ccc190133188404ccdd90133059c04cc63501331f4c1ce40938b3a024e3e9809396be024e1ce80939bb2024e6e1809382aa024e64f80939662063a02bce0d00af050c02bc09300af29dc02bc9f700af24c402bc50100af15a402bc67100af1b6c02bc69100af1a4c02bc0570133022404cc3430133091c04cc5cf0a1d024e2ce80938fa6024e30480939106024e2d780938a161112044ccc901131b0c044c699011315e4434407b806601ee53d807b809e01ee00b807b946a01ee53a807b947201ee537807b90f201ee05b807b816601ee413807b94ee01ee4fb807b94f201ee498807b8a0201ee338807b84be01ee3c1807b8db601ee323807b8b0601ee3d1807b8ab601ee224807b84fa01ee0ef807b8b161be2036c6a100db123c47240579d0e015e18a805784e2015e3a4805795fe015e65a80579b76015e51f8057886e015e28a80578e76015e2ff80578eae015e1c180579d56015e74e8057925a015e4bc80579c7e015e7168057965e015e0518057803e015e2e780578b6e015e2878246809f00cc027c003009f09f4307403394f600ce0aa8a64804329cc010c37300430b04010c3af004312a4010c17500431834010c1a5004311fc010c269004316ac010c21300430c2448740078b96001e160800782c21562001ca790007005c001ca7b0007298c001c003000f29d4003c0ad000f0e3c003c4c3000f29cc003ca6f000f2afc003c4f111a1000e01980038f06000e00c8003802e000e5c4800394c6000e53c80038db6000e53d8003946a000e48e80038042000e38c800382b6000e53780038046000e01e8003800e000e001804f8802013e06c8a72804328d4010c6db004329e4010ca7b0043015c010c51d0043388c010ca3500431b6c010c04f0043327c010c027004300cc010cc2f00430c54010c017004300e4010c5b1004329dc010ca7b004329bc010c441004329e4010c0550043020c010c2b900430a54010c57f004316cc010c01900432e24010ce0f004334bc010c18f00430494010ce2d004338fc010c01b0043391c010c97900430b7c010c51b00431454010c73b00433a24010c41d004333b4010cd0500433b6c010cdcf004329c4010ce97004336ec010cdc3004303bc010405794e6015e14a8057807a1172011ca3500471b6c011c91d004724c4011c38700471ff4011c4e500471aa4011c8610047221c011c5d10047235c011c8dd004725ec011c975004705bc011c07b0d79000e4fb80038db6000e498800383fa000e00b800386f6000e0e680038ce2000e3c180038032000e046800383da000e53d8003801a000e01e8003800e000e2d1800380a2000e01180038802000e10780038ab6000e0f480038f16000e2a08003827a000e18080038b32000e00181bc80370b0400d40558db6015653d8055807a1172027c15514f5006e53b801b8436006e220801b94c6006e0b4801b811a006e00d804f8132013e3d3804f867a013e14d8648807330bc01cc315007332d465e403394f600ce0aa8a6480572d1c53a4019802e006653d801994d6006602a801980da00663c18019805600665398019803200ce0a5803394de00ce45e8033806600e651c801c806701b4019c019006709f4307401d82c2198a00cc02b003329cc00cc06d00331e0c00cca6b00331b6c00cc0170033298c00cc019003b009400eca35003b247400ec01d006719c4019c9f7006728d4019ca7b00671b6c019c541006705ac019c45d00670134019c5e300670a7c019c709006712fc3fa401d9a5e0076617801d862a0076535801d80da007600b801d94c60076015801d94e6007600c801d804a007665a801d997a00762d8801d84e20076185801d95fe007651a801d8506007628e801d9c1e007653d801d80aa0076711801d94ee00761d3801d94de00760b4801d917a0076220801d99da007667b801d9666007600e803394ee00ce51a803394e600ce0418033857a00ce1198033858a00ce25780338126127a00ec01d006729dc019ca7300670af4019c23300670b14019c4af0067024c114401d9db60076759801d87f6007672381b28033298c00cc02b003329cc00cc017003329ec00cca6f00330dec00cc057003329ec00cc00d003328e400cc06d00331e0c00cc055003329ac00cc6db0033247400cc04f003327dc00cc26b0033)) (q (ReplayFast.packedGroup 6 0x10603480418236010602f804180e601060e08041822e039a011cab90081007600c801d802e007600e802394e6008e01180578176015e53180578582015e019805794f6015e00d80578a1a015e0b0805782d6015e3a580578cfa015e2348a6e804729ec011c435004729ec011c4e3004728e4011c01700470064011c0030047114c011c4cf0047008c02bc03300af006c02bc68f00af014402bc27d0c1d015625d805582960156251808a80a3298c028c1ed00a30234028c0ad00a10076019801d8032007653d801d80360076286801d8006007636d801d802e007600e8055876a01561d38055876e01561dd8055864e015653b8055818a01563d7805594de015651c8662803b00cc00ec019003b29ec00ec01b003b143400ec017003b015400eca6f003b09f400ec057003b29bc00ec055003b02a400e405794c6015e33e805782c2198a02ac03300ab007402ac0c500ab006c02ac01900ab29ec02ac00300ab133c02ac68f00ab114c02ac02300ab1e0c02ac6db00ab005c02aca3900ab003402ac4e300ab1bd402ac95500ab013c02ac11f00ab1a4c02ac06100ab078c02ac1d500ab298c02ac08d00a30e3c028c10101e9013e338804f8f061a6a00eca77003b0074027c3fb14dd0076019801d802e007600c801d8006007600d801d94f60076267801d8d1e007653b801d8cda007600e804f9472013e13e860e806729ec019c15514c9008e0f786b6803b298c00ec1ed10e9006e53d801b8006006e229801b802e006e00d801d93ee0076019801d94de007600e802394e6008e062802391a2008e011804f946a013e53a804f90f2013e0c4804f84be013e0b0804f82d2013e290804f8166013e0278114804700cc011c02300a309f4307404f843a096a00eca6f003b29ec00ec003003b005c00ec8bd003b013c00eca35003b28e400e404f8066013e011804f84fa183a011ca6f004700cc011c01b004727dc011c6db0047005c011ca7b0047298c011c04f00470154011c017004729bc011c37b004729ec011c003004722f4011c0190047298c011cb89004700cc011c01b004724c4011c9f700471b6c011c1fd00471a24011c91d0047056c011c051004501565398055818a0156112845c809f28d4027ca39157d00ce53d803382aa299200dc003003729ec00dca7700370e9c00dc01b006728d4019ca39006729d4019c3fb14dd006e027801b8f06006e53d801b8032006e001801b94ee006e019801b874e006e36d801b802e006e02b801b94e6006e537801b8882006e02a801b80f6006e53d801b94de006e02b801b94e6006e027801b8f06006e00c801b8db6006e00b801b84fa006e307801b8f2a006e531801b80362d3a03dca7500f7247403dc4bb00f7020c03dc45d00f707ec03dc5e300f712ac03dc5dd00f729dc03dc21b00f7298c03dc08d00f7225c03dc0ff00f70bfc03dca9100f70f6c03dc54100f7178403dc665097d0086006802080af013c02bca7b00af1b6c02bc01700af29bc02bc05700f727e403dc78300f71b6c03dc37500f709f403dc60f00f71e5403dc6b100f7298c03dc10b0449015e53a8057852a015e01e845c809f29ec027c15514c900ce1d38033899e00ce1178033881219a2001c01900071b6c001c017000734bc001ca7b0007388c001ca7900073a5c001c003006729bc019c2df006700cc027c783009f3acc027c04f00af28d402bca2d00af28e402bca7500af392402bcabf00af21e402bc37500af097c02bcc2d00af07ec02bc0b700af02cc02bc31500af209c02bccb500af29dc02bce8700af32f402bc9f700af24c402bc56900af16c402bc27100af015c03dca7300f7383c03dc51d00f7070c03dc2c100f729c403dcdcf00f70dac03dc39900f701ec044c04f011328e4044c017011329bc044ca35011329d4044ca7b0113097c044ca79011321e4044c0b7011302cc044c827011329dc044c931011300cc044c67101131e0c044c6470113160c044c7a30113156c044c1e901131124044c98f011309f40ef407b9db601ee036807b80f6022651c8089946a022653a808986ea022612f808994e60226160808986d602261cc8089838602266e7808994ee02260e680898a3a022670780898ad20226498808993ee02267438089957e02266168089862a0226242808990f202260fd80899c9202265168089946202263b08089833602260cb808991e202260968089843a022635080899b7602262c98089849602265248089855a022615a82f480f7189c03dc79d00f71d2403dcaff00f736ec03dc60900f710dc03dcde700f71b3c03dc20b00f71a9403dcb3100f723c403dcc9f00f70874472406d82ce011a02bca7b00af005c02bca6f00af013c02bca3900af28d402bcabf00af30b402bc31500af00cc02bc00300af21e402bc1fb00af32d402bccbd00af16c402bc27100af29e402bca7500af02dc02bc0b300af209c02bca7700af15a402bc93100af3a1c02bce4900af28b402bca3100af3acc02bc2df00af3a5c02bcd2f00af388c02bc01100af031402bca7100af373c02bcdbb00af01ec02bcedb00af212c02bc20700af1d2402bca0f00af2bfc02bc05700db005c036ca6f00db0b7c036c03300db013c036ca3500db29d4036ca7b00db28e4036c87900db02dc036c0b300db209c036ca7900db36ec036cd2f00db) (q (ReplayFast.packedGroup 6 0x62f280018992000609d8001929e00061df80018ce2000653780018006000636d800193ee000642b8001809a00063fa8001942e000602b80018eee000641c8001800201a604b806983e601a63a9806982f601a637b8069871201a60f587a880bf117436d405782c2015e532805784fa015e0f680578992015e09d8057876e015e22980578902015e0da805780c6015e1328057814a015e55d8057847e015e465827880ab059402aca6500ab09f433e405394ea014e53180538bba014e36d8053946a1172027c3df0d090106385804193ee150201cc003007329d40e440339b9e00ce538803399da03ba018cd050063383c018ca730063373c018ca71006336ec018cced0063063c018cdc300630c3c07040238d76120a00eca39003b0034272401b94d6006e681801b8c2e088a00cca61003323ec3d6400394f6000e0b28002802f08d4288400f8f06003e36d800f946a003e196800f89161eba001ca7b0007005c001c6db00070064001c003001f133c007c033001f1e0c007c01d001f29d4007ca35001f12ec007c00f00370ed400dc3a700370edc00dc7af0037221c00dca7700370c9c00dc2c90037218400dc85f00371aa400dc9f7003719c400dc305003729cc00dc061003707ec00dc7270037073400dca63003703fc00dc08d00371bcc00dc07b0037158441c400f8db6003e019800f8f06003e00c800f803a003e53a800f946a003e25d800f923a003e53d800f8036003e286800f8006003e09d800f899e003e229800f802e003e4a7800f80aa003e531800f811a003e007802393ee008e3388023804600c600e803194ea00c64248031806600c600780318ce200c602a803194c600c600e803194ea00c63c18031803200c653d8031803600c628680318db600c600b803182c200c60b4803196fa00c60b6803188de00c625c806e804729cc011c1cd00470584011cb7d004702ac011c1e1004703fc011c26b004720e4011c12b0047158403d400f94f6003e001800f88a6003e018800f8032003e267800f80aa003e531800f83e2003e00d800f8276003e4a7800f938a003e36d800f8066003e3c1800f803a003e53a800f946a003e25d800f802e003e53b800f9052003e227800f88ee003e020800f802e003e02a800f94c6003e00d800f8032003e001800f8276003e53d800f88a6003e267800f929e003e53b800f9052003e23b800f803a003e53a800f84f6003e538800f8062003e21e800f985e003e18a800f8072003e2d8800f84e2003e046800f832a003e4e2800f8db6003e019800f8f06003e51a800f8976003e723800f8a1a003e697800f9c46003e0ed800f9832003e537800f8552003e0b0800f82aa003e0b5800f96fa003e22e800f8156003e64f800f80a6003e060800f881e003e011800f87a2003e0bf800f8632003e035800f80fe003e706800f8326003e65a800f998e003e0d3800f95fe003e007804f9db6013e75981b280830104027c1fb08b90106539804194c601060468041881e010603480418a4e010619f804180f2010618c8041809e13fa018ca7b006310d4018c041006329cc018ca7b00630034018c6db006300cc018c78300630064018c01d006329d4018ca35006312ec018c91d0063006c018c50d0063000c018c13b0063133c018c4530063005c018c94f00630154018ca63006300c402bc08d00af27dc02bc67100af09ac02bc1cd00af058402bc04d00af02ac02bc72300af03fc02bc09d00f500c600c8031800600c62678031827600c600d803194ee00c6227803194f600c62298031905200c64a78031808200c636d8031806600c63c18031803a00c653a8031946a00c625d80318a1a00c600b803194c600c623b803180ae00c66178031862a00c600b8031803a00c653a8031807200c62d8803184e200c653d8031800600c62298031803600c653b8031905200c600c8031827600c62678031929e00c6531803188ee00c6088803189fa00c6744803184f600c65388031938a00c6020803194e600c628e80319c1e00c600680319db600c636d8031806600c651a80319c8e00c674c80319a5e00c67118031859200c61838031863200c658180318a4e00c601d803183f600c6157803195ca00c61ae80319d6600c6676803180f200c665a80318c3600c667b80318d0200c657f80318062017e60c805f92d2017e2fe805e80af015c041c161015501ee259807b847e01ee340883880ab006402ac01b00ab007402aca7500ab28d402ac03300ab1e0c02ac00300ab1b6c02ac05514f5017e2588292806330bc018cd2f00630aa4018c431006300c40eb405794c6015e046805794e6015e207805780d2015e08d8057903e015e19f805780f2013e1bf81c0808329ec020c00d008300cc020c01d008329d4020ca3500831b6c020c91d00830c9c020c04f00830064020c04100af29ec02bc6db00af000c02bc01d00af29d402bca3500af00cc02bc78300af006c02bc055003101065318041811a010600e80418066010653d804180220106538804194ea010651a80419092010632e80418036010636d80418006010609d804193f20106006804188a601060a980418f5e010654080418f06010625d80418a1a01062678041802e010653b804190520106227804188ee01060b08041809a010605580418e4601065378041881e) (ReplayFast.packedGroup 6 0x2e342800b83fe002e351800b88d2002e29d800b9462002e516800b9316002e4c6800b83be002e05c800b8732002e31d800b8b3e002e005810e80270004009ca6f002729cc009ca650027097c009c0290027298c009ca7900271f54009c27d002719f4009c16900270584009c2cb0027004c3d5400b8016011a016c001005b29bc016c9f7005b097c016ca65005b013c016c04b005b19c4016c02d00a71914029c21d00a71e0c029c41500a7231c029cab500a705ec432402d94e600b6166802d86ea00b636d802d805a1232027c4490f45012e000804b800a012e539804b93ee012e166804b94ca012e338804b8f06012e537804b84be012e1ba804b8052012e531804b94f2012e229804b8db6012e13e804b877e012e55d804b805a012e0bd804b833e012e246804b90c6012e027804b8096014e4ec860e8053014c014c02900bf29bc02fc059157d01760bd805d833e01760ee824080b7021c02dc05b037501660018059908605b202bc7f914e1014e537805388460002014c001005302ec53940258006009642b816c800b0004002c003000b29ac002c005004b0094014c4e9005313cc014c0df005322ec014c127005300a4029c00100a70094029c4e900a70014029c00300a729ac029c05500a729cc029c37300a70824029c2c900a70844344402994c600a6030802991122992012c025005305c4014c1550053000c014ca71005329ac014c00500530094014c0550053014c014ca63005300a402bc05f00af177402bc1fb00af29bc02bc00100af0dd402bc25f00af28cc1b14055943a0fca029c00100a7108c537402594d600960018025800200965398025804a014e029805594c601565c9805680a709b4029c37300a70714029c0c9042100965388025800a0096535802580060096012805394c6014e0298055804a0156539805582aa00a2029c0df00a71524029c5d905d100a6531802994d600a60028029800200a653280298052014e12f8a6e80531e0c014c6cd005309f4014c02900a71e544da402594e60096012805394de014e000805394d6014e001805388460842002ca6b000b1b34002c001000b000c002c4f5000b014c002c055000b0164002c00500bb29ac02ec05900bb298c02ec00100bb0b0402ec6cd00bb1e7402ec05300bb13d402ec8b700bb200402ec1fb0d91001653980058d6a0016002805d80ba018e1fe8a7080bb0ba402ec1fb00bb21e4537405980aa016602c805d94d60176537805d80060176366805d8d6a0176211800080b3000402cc05300b313d402cc02514e5015602980558002015627a805594d6015653c805580aa016602e805994c6016602b805994e60166008805982aa299202bc79d00af1b3402bc00300af015c02cc79d00b31b3402c4057943a015e364805783f6015e2ea80578bb2015e168805680bb000402ec26d00bb13d402ec00300bb02b402ec39300bb024402eca7300bb004402eca6500bb200c078405580a60156000805589ea0156535805594e2015602a805d80c6017602a805d80ba29ba031ca7300c7017c031ca6f00c70004031c37500c7097c031c00300c7298c031c55d00c72824031c4f500c707ec031c5d900c70d8c031ca3301f1017e539805f9412017e531805f8f3a017e001805f8b52017e48f805f85d2017e311805f88c6017e023805f8be2017e2fa805f8bee017e31f805f8c16017e24a82ba80bb29ac02eca6300bb1e7402ec00300bb014c02ec00100bb13d402ec6cd00bb097c02ec6c900bb07ec02ec5d500bb176402ec46900bb26cc02ec2c900bb287402bc771040d0156537805580020156056805580a6015627a887880a70004029ca6f00a729ac029c00300a70844029cb9300a7108c53140058cb60012020c5dd008307ec4e14001800229ea01cca6b007304ec447400194ea00060018001800200e642b816c80030554000c001007329ac01cc6cd0073299401cc783007300e4020ca7900830edc020ca6f0083014c020ca75008309f4020c16100832e4c020c04d0083079c020c04100ab004402aca7300ab094c02acb7d00ab02ac02ac05500af035c00640418082003202aca6f00ab299402ac01100ab29cc02ac37b00ab011402ac25700ab19c402ac78300ab231c02ac27900ab085402acb8100ab08c402ac47700ab0aac02e404194ca010600080418072010653c8041876e0106537804188a6010602a8041812e010602b804194ca01063c1804184fa010633880418006010653a804194e2010653580418d9a0106020804c80af22f4539405580020156535805594e20156001805596fa015612280558d9a015653a805593ee015651a8055865e2462020c17b0083244c020c83f00831bc4020c42f008318e4020c70700831c243ec400194ea000653280018ce200063c18001800201063668041809a0102000ca75000300e4000c053000305a4000c0550003010c000ca750003000402bca751469010e21c80438866010e53c804388a6010e1db80438992010e09d8043929e010e1df8043896e010e0b480438086015e24380578eee015e05e8778808707b4021c4c9008704ec021c45300871204021c1b50087018c021cb7d00870294021c0bd008708fc021c3e90087010c407400194f2000653280018f0600061db800188a6000613e800180be00062e880018bc6))))) (q (q (q (ReplayFast.packedGroup 6 0xa636a8a6c804b0d4c1e8401394ea004e51180138002004e53a801394ee004e53d801394f2004e1d3801387f629ba007ca63001f0234007c4e10101002e45782a28003000453d400582ba2be2000c001000b002c002c003000b13a4002c6db000b13d4002c9f7000b0b54002c931000b0ed4002c005001f09ec007c001001f002c007c003001f13a4007c6db001f13d4007c9f7001f0b54007c939001f13cc007c00f0027004c012c55d004b0184012c88914c9004e00180138002004e005801389d2004e36d801389ea004e4fb801385aa004e1da80139262004e0028013801e004e1f9801389a6004e347801394f2004e271801389ce0142007c001001f002c007c003001f13a4007c6db001f13d4007c9f7001f0b54007c939001f24ec007c00f0027269422e400f8006003e000800f8016003e274800f8db6003e27a800f93ee003e16a800f8026003e4a4800f9d0e003e000800f8016003e001800f89d2003e36d800f89ea003e4fb800f85aa003e498800f9112003e532800f801e00967248025993e009615b8025985e0096076802584e20096531802582d200960028025832a009653980258ce200963c1802585be00966dd802586e6009670780259d32009649c802592760096759802589e6009669780259db600964a2802584fa00960b080259d4e009633c802581a60096165802598320096520802587a200960c9802595fe009621b80258a2a00963c1802594de009653980258db600960bc80258e1600c2009c1610027000c009c0010027002c009ca7300272bbc009ca6f00272224009c013004b05a4012ca65004b19c4012c783004b0dcc012c229004b083c012ca6f004b05ac012c433004b231c142401394ca004e27480138db6004e27a801393ee004e16a80139272004e49d801389e6004e12280138442004e1ca8013881a004e0ac8904801f0004007c00b001f13a4012400b801e002e001800b8016004e0148013802600b6008802d8b762992014c3af00530e9c014ca7900531b6c35a40138016004e0008013801e004e0098029800600a636d80298d6a00a653c80298a4200a61da8029864e00a643c8a6e80270554009c00b00270f0c009c00100270f14009c74b002729bc009c87900272994009c67100271e0c009c003002729c4009c00b00270edc009ca7900271f94009c06d002700a4009ca630027247c009c00f00271574009ca0900270ed4009c83f00271e94009c5dd00271a8c009c02d0027000c009c0290027298c009c00f00271574009ca710027002c009c3b7002729e4009c7a5002720fc009c001002729bc009c25f002719c4009c783002701b4009c3c300270f14009c74b00272824009c3b500270014009c449002700d4009c6a30027298c009c5dd002729c4009c7e500271b5c009ca3b0027015c009ca570027150c009c053002704fc009c01311e100d601a803f85ce00fe0d3803f80ee15ba01ac3c316f900b62df802d82f600b601f802d80a600b601680358dae015a009c0350699003e000800f8006003e025800f801e004e13680138026011e00580478786011e0008047878a011e5398047859a011e2ac800e8027057c009c1c900270b24139400f82aa003e025800f8002003e539800f86e6003e005800f8006003e027800f801e004e1d780138762004e1d9801382be004e3a580138392004e1648362801f013c007ca65001f29cc007c00b001f00a4007ca63001f0004007c013001f011c007c06d001f05a4007c56d001f0ee4007c3bb001f003c0bb40138052004e6168013993e004e07680138016004e0008013809e004e00180138096004e02480138392004e539801386e6004e0af80138592004e1b180138a42004e74b801394ca004e5318013802601661898059996a0166598805994e2016675980599b9e016617480599a5e016618a80598572016657f80598ad2016672480599db6016674380599c1e016616f80599b76016621b80598a2a02fa024c0010093002c024c3c500930f0c024c74b00930014024c16900930f0c024ca730093160c024c7770091014e3f2805394c6014e48f805392c2014e0d58598809f0004027c25f14dd012e539804b8016012e53c804b876e012e001804b8002012e36d804b89a2012e290804b8776012e537804b82d211aa009c5dd0231002e000800b94de002e2bd800b8002002e0b4800b82c2002e194800b8006002e009800b94de002e005804b8002012e32b804b82c2012e12f804b80b2012e002804b8a1a1eaa009c6db0027000c009c0290027002c009ca63002729bc009c01300970004025c25f0097013c025ca0100972994025c67100971e0c025c55d00972824025c69700971914025c6a300971f2c02e402d94c600b62c5802d8b3e00b6381802d8352043a009c6db0027002c009ca0900272994009c67100270004009ca6f0027097c009c04f00270014009ca790027114c009c3bf00270dd4009c783002709f4009c8c7002700b4009c01300b900b6537802d888200b61ea828480271f2c009c9a30cc1002e000800b94de002e2bd800b94e6002e000800b94de002e12f800b8052002e531800b8006002e532800b8f06002e338800b809e002e016800b8db6002e4fb800b87f6002e009800b82be002e0dc800b9262002e42e800b90b6002e164800b85aa) (ReplayFast.packedGroup 6 0x654014c1bf00533064014c0250053064c014caff005328fc014c2df005310dc014ca3500531e0c014c62b00531334014c16900530584014c07700530134014c45d005329c4014c37b0053215c014ca1d0053011c014c79f00531d14014c9f3005327c4014c7d3005300a4024c43900930b0c07d4029800200a653b8029843600a60038029800600a636d8029805a00a62208029814200a634680299d6600a653c802988a600a61bd8029946a00a61fd80298f4600a601480499c8e0126132804980ba0126284804980ea01262f3834a806700cc024c50d16f900ce539803386f600ce03a80338cce00ce2f3803385f600ce0848048803729ec00dc00700371b6c00dc7830037006c019c1e70099006e531801b8002006e53b801b94f2006e539801b94de006e10d801b800e006e001801b8db6006e53d801b805a006e220801b90ae006e51a801b94d6006e298801b8d1a006e204801b8142006e23b801b86f6006e3c1801b803600ce13f803384fa00ce03c8033899a00ce17c803380ca22ca00dca79003729ec00dca6b00373acc00dca630037000400dca77003729cc00dca6f0037086c00dc0070037000c00dc6db003700b400dc4410037215c00dca35003714c400dc68d0037102400dc0a1003711dc00dca1d0037340c00dc453003705a400dcd2f003713f400dce9900370b7c00dc37b003736ec00dcc2f00370c5400dc19500371e0c00dce0f00373a2400dc1550037058400dc62b003706fc00dcc9f0037133400dcc19003703b400dc0270037009400dc2710037064c00dc01b00672ccc019c43700670c3c019cdc300671454019c03300f7385c03dc07700f727a403dc0e900f700ec03dc58f00f70bfc03dc99900f70f0403dc05d00b501de5398077801a01de233813480df215c037ca3500df178c037405b9c8e016a037c03d101101ae220838080bb298c02ec32100bb0c6c02ec31f00bb158c02ec82915e9013e39f804f9636013e20e80768097015c035402b8e7e00ae58d806e80531104014c4ad005303dc3d1402190e61eea007c00f05f10016076800590e60012007c065001f22cc007c525001f079c0144007801e001e001800794f6001e003802194ea0086000802194ee008636d802194320086421802193f20086468802187a600861fd8a6e800f29ec003c0070043055453240078f06001e010800794ea001e000800794ee001e53980078db6001e0158007800e012e511804b802629ea010ca7b004329d4010c001004329dc010ca7300430084025c44b14c900860018021805600865388021923e008600780218fca008653a80218002008653b802194e6008650c80218db600861b980218f060086010804b876a012e49e804b927e012e4d2804b8102012e26d804b809608f2010c00300430004010ca7b0043013c010c02b004301ec010c02100bb29d402eca7700bb29cc02ec2c100bb0c4c02ec08300bb217402ec85b00bb018402eca2300bb200402ec0b300b9020e539808394ea020e16080838006020e007808394f6020e000808394ee020e3bf80839446020e400808381660172025c5a500970b04025408194f60206349808194de02061fd8081850e02062798570804329dc010407b94f601ee53a807b84be29ba025c89b00971b84025c34109fd00ae53a802b80f600ae007802b8056012e0258a6e80db1d74036402b94e600ae53d802b8056298a03dca7500f7000403dca7700f72804537404f801e013e53d804f94ea013e000804f94ee013e001804f94d6013e040804f89e6013e511804f89d2013e02a804f94e6013e03d804f809e020e2258a6480f729ec03dca7500f7020403dc4e900f729ac03dc00300f7288c03dc05500f729cc03dc02b14c5013e3b7804f8c1e013e03d804f8baa013e49e804e8103003c040ca7501030004040ca7701030204041c083010f28045374083809629ba040c081010729ec041ca7501070004041ca77010729cc041c2c101072004041c0b3010702dc041c64901070fec537408194f6020653a808184be29ba02eca6f00bb048c143400f94ea003e007805d81020176511805c81030004040ca7b010329d4040ca77010329e4040c3a701030fec537401382ca004e13e8570801f29ec007ca75001f0004007ca77001f29e4007c453001f0e9c007c00f002501fe6dd8436801f20a40074013802601fe539807f94f601fe53a807f800601fe535807f80fe020653d808194ea0206000808194ee020653c8081874e02061fd8a6e80ff288c03fc4e900a9017624c805d94ca017653d805d82ca017613e860e8027004c02eca7b00bb29d402ec49900bb299402ec05d00ff01fc040c4f3010311e4307407f94f201fe53d807f94ea01fe000807f94ee01fe1d3807f87f629ba03dc78300f7155c03dc5d500c1017653d805d8056298a02dc05d00b738a402dc5ff00b7016c03bc75700ef25e403bc05700ef2964035c25100d73aac035406f8bfe01be4bc806f8eae01be52c806d80ae01b6755806d87ea01ae2f5805280d310b43ad4063885a3a7a02fc92d0eb50176716874080b738b47204059890a1c7a02bcedb0ed1014e76d84a480a32dc40a94021804229d2003c00714f5013e3b283e48097195c001404980b629aa023c6cd035d00fe07682fc806b19f45364031831e29a2016c3af04b1)) (q (ReplayFast.packedGroup 6 0x146c00ac621002b3acc00ac785002b1b6c00ace99002b29dc00ace87002b07a400ac0d1002b383c00ac3a3002b016c00acdbb002b035400ace17002b017400ac01500430084018c4170063144c018c05f00631fac018407594f601d65308075805e01d636d81be80e729ec037c3a707f501b6530806d805e01b6531806d8b8601b636d806d8f3a01b653d806d8d92299a014cdcf00531554014c3770051008e0118028802727e4009c6d3002500be533802f8faa29b2002c00514cd00b651c802d946a00b60178a7a804f299c013c027005b000c534402794da009e533802782ca29ea010c9790043115c010c02700430084016406194da01862e1806080d3305c034ca6100d3298c034cc2d00d322642144051996a0146533805194c20146531805191320142030c50300c3197c030c06100d32414034c93d0b2d019650c8065926201964fa806590860d92016c979005b115c016caa7005b01b4016c0470059018e0c58a6480430084743405f8e1a1d7a02ec51d1635016e28e873e80ab298c02ac9170fcd014660b8051985a014601d8594809f2984027c5c3009f1e243eb404d946a01361438a7480970a1c025c3a714f501260cc8a7a808f13dc0724043801a080a020ca7b0083095c101403d955a29ba018cc1700632984018ca63006330b4018403b982e00ee2da8a60806f181c53a4033947212d2015c02b006728e4027400f801e385a013ce8b004f018c013c0270067015c019c3f500672244029403191320bda016c069009500a66dd82f6804f017c013c75d004f15a474c402189fa25aa00dca750037097c1a340158a3a00aa009ca1d0027210c4f4400f83a229ba003c02106a500060008007800e003e2ee800f94f6003e51a800f8db61172000ca7b0003003c000c001002709d45384001800e00060018001801e000641f80018026000600a8001800229ba00aca350395000653d8001801e00060008015800e00560018015907e005600988d08003000c000c0070003003c000c0130003244c000c001002b29dc00aca01002b20fc00aca7b002b0ebc00ac43d002b005400dc68b007900560038a348027000c009c0010027001c009c00f002729ec009ca63002729e4009ca7700270e9c009c01b00270054009ca350027114c009c6db0027009c009c9f90027133c009c13b002720fc009c05100270fcc009c50500271a3c009c40b002711dc0094015802a00a600d8029800200a653b802994f200a6537802994c600a601c8029805200b60218a7a8053081424f401580360056000801594ee005653d8015801e0056001801594f200561d3801588a60056003801594c600563668015802a00a61df8029896e00a62058029881200a623b8029946a00a60138012803729ec00dc0290037001c00dca6b00371b3400dca7b00371e0c00dc01b005b079c026401b94c6006e53d801b94f2006e000801b94ee006e007801b8006006e535801b8d9a006e00d802d804e00b6003802d802a00b604f802d841a00b607e802d87c200b6074802d864600b60c0836e805305545324027800e009e53d80278bbe117200dc0071469005651a805480270c8c293400f801e004e532801382aa29ea007c007001f003c009c6db002728d4009c7830027004c53d400f8db6003e003800f8006003e42b800f946a003e3c1800f94e6003e000800f94ee003e00a800f8f4e003e00d800f94e2003e53d800f94ee003e016800f94ee003e537800f84ae003e220800f83ea003e531800f808a003e539800f8436003e1bd800f8142003e473800f84fa003e23b800f80f2003e266800e8037215c00dca73003728d400dca7700371b6c00dc7a7003729bc00dc21b00370dec00dca7b003700dc00dc02d0037110400dc06f0037099c00dc8e7003701e43f94015802a006e0b28a7a802b29e400ac001002b29dc00aca73002b29bc00ac21b002b0dec00ac6db002b001c00ac003002b215c00aca35002b1e0c00aca7b002b00b400ac453002b006c00ac4bb002b009c00ac257002b08b400ac695002b11d400ac041002b09fc00ac3590029009e75980279b9e009e538802794f2009e00d80278276009e36d8027800e009e51a80278f06009e25d802794f6009e229802794de009e531802782d2009e000802794ee009e22080278006009e01680279a5e009e27e80279d32009e53980278436009e16f802786f6009e6dd8027985e009e18a8027832a009e42b80279c1e009e744802782aa009e0b080278c56009e0df8027993e009e03b8027899a009e60c802781da009e0138029804a00a61388029832600a657f8029886e00a628a8029805200c625880318a6200c6267803180a200c66768031806200ce68280338d1e00ce2ca8033861e00ce6e18033881600ce238803388ee00ce70b803381d200ce01d80338b1e00ce17f803396de00ce039803389fe00ce02e803386ae016a014c007005328d4014c6db00531e0c014c003005329ec014c45d0053006c014c4bb005329e4014c001005329dc014ca6f00531104014c02d005329cc014c21b0053298c014c68d005300cc014c001005329dc014ca73005329bc014c21b0053001c014c00300531b6c014ca7b005300b4014c441005336ec014cdcf005334bc014cc2f00530c54014c1550053327c014c0ed005309c4014ca630053) (q (ReplayFast.packedGroup 6 0x19e1d98067819629f2031ca6f00c729ec031c25700c72984031c24900c7161c031c4650549016e001805b94c2016e0b382a080af000c02bca6100af059c174404d94ce01360b28a7a800729a4001ca7b0007299c001c003009b05945364035982e00d6616803580d201f2009cdbb002500c60aa8a7a805f2984017c535005f18cc249402b828e019a014c00500533414014ca6b00530b74014c063048d00966e7802595c200ba010c2f300430014010c271004300c4010c8730049004e014801385de004a00ac0c70979003e6e7800e800f29ec003c007002b003400ac02b002b29e400ac007002b29ec00ac3b7002b0054010ca63004329bc010ca610043299c010c45f0043114c010ca6d004318ac010c155004300d4010ca6500431e24010ca6900431b6c010c35f004315c4010ca6900430134010c02100af272c02bc9d900af067c00bca65002f29dc00bc43b002f1dcc00bcabb002d013e00f804f81460e2a01ac00314d100ae534802b80b600ae532802b802a00ae531802b805600d653a8035806a013e22f8a7a806b09f401a402b80b600ae532802b94c200ae3c9802b94e600ae4fc802b800e00ae067802b94f600ae006802b94f200ae1db802b80ae00ae535802b899200ae00a802b94c600ae537802b84be00ae036802b94da00ae06d802b84ee00ae2e1802b8db600ae13e802b809e00ae533802b8ada00ae538802b8ae200ae047802b88a600ae015806f938a01be001806f877e01be3d1806f923e01be4ec806f94ee01be11c806f8a2201be0d5886280db117c53d405b94f6016e0aa8a66805f36ec01740338a3a00ca02bca6700af29ec02bc15500af299402bca6100af005402bca6300af1f5402bca6d00af1e7402bc5c300af1e2402bc27d00af061c31340519d562e12021ceb300ad00fe75985f8806714e439f4025804a064a018cae9032500be37e85648047008c53a402b808629ea013c42b00fd00560038015802a009e537802794f6009e2a8802794c2009e533802788be009e5368027843e06fa011c9130047295c3454015802a008e53c802394de008e11b8a66802b299c00aca61002b29ec00ac023002b29bc00ac007002b059400aca6d002b0054013ca73004f0554013ca65004f1e24013c62b004f03cc013c413004f001c013ca79004f29bc013c205004f29ec013c169004f11bc013c165004f29b4013c453004f0edc013ca61004f076c013ca35004f097c013c62d004f294c013c43b004f0a043bc402394ce008e5398023800e008e53d802394c2008e275802394da008e0198023800629a200ac007002b29e400aca6b002b0054011ca6d00470684011c20114cd00565348015802a008e0018a66802b29a400aca79002b001c00aca67002b00e400ac015004729c4011ca6b004729cc011ca6f00472984011c78500471634011c02700470694011ca7b004700cc011c15500470994011c20300472994011c02314ed009e5338027840229e200aca73002b0054013ca65004f299c013c01114f5008e0d185ec802b29ac00ac28f14f1001e0038a688017295c00540139b9e004e0118a70800f0054003c047000f2984003c02f000f1e14003c6db000f009c003ce99000f29e4003ca6f000f305c003c2f3000f299c003ccb5000f001c009c27100270164009c031002729dc009ce89002713f4009c05100272994009cc9f0027106c009ca7b00273acc009c45300270e9c009c05b002729d4009ce4900270594009c4e70027138c009c27d0027184c009cd2f0027193c009c1d50027298c009cc2f0027079c009c03f0027064c009caff002710ac009c0130057299c015c05100572994015ca61005729ec015c0150057011c015c02f00571b6c015ca6f0057016c015ca750057184c015c25f005709f4015ca6300571e14015c1d50225004e53980139c1a004e30a8013802600ae1f9802b89ae00ae535802b9a0a00ae269802b9b9e00ae03f802b827600ae686802b889e00ae347802b929e00ae28a802b87e200ae086802b824a00ae015806d9c2e01b60e8806d8aaa01b61c7852280b729ec02dc1bf14c1014615f8a6680630054018c04700632984018c02f00631b6c018c027006327dc018ca7b00630b54018c939006324ec018c8af08b90056018801594ea005653c801594de0056533801580e6005653b8015805e005636d801594c2005600a805194e6014653380518b7601464be8a64802b29bc00aca7b002b00c400aca75002b097c00ac601002900c653d803194c200c601780318db600c6013803194f200c65378031946a00c62e8803189a200c61338031806201463ea8a66806329ec018c5c10063299c018c4530ee50086131802184be0b8200aca61002b00bc00ac785002b1b6c00aca79002b29bc00aca67002b0054010ca7300431c44010c58d004329d4010ca7b004316ec010ca65004317b4010c06f14ed0056533801594f20056537801594f6005603a801594ea0056037801594c60056533801580ea00567248015982e00565308015913200566168015800a0056179801580da005615c80159a0a0056676801599ee0056686801580a2005627c8015802a00863288a7a802b34bc00ac49d002b00bc00ac5bb002b327c00accb5002b29ac00aca65002b01f400acdc5002b146400ac271002b016400ac42b002b) (ReplayFast.packedGroup 6 0x1d5c006c043001b019c006c053001b0144006ca59001b25e4006c05d001b0554006400f94ce003e53d800f94de003e00a800f94ea003e12f800f89d2003e0078013840629da007c00f0027055453d400f94c2003e007801394e6004e2c6801394ca1032008c0030023298c008c91f0055003e533800f801e004653d801194de004600a801194ea004612f801189d2080a007ca77001f000c007c00b001f29c4007ca7b001f29bc007c015001f29d4007c25f001f0b34007c4e9001f0dc4007c9a1001f006c007c1d3001f1544007ca61001f1e14007c007001f003c008c3b70023114c008c93100231b6c008c15500230044009ca65002700ac009c35f002709f4009cabb002705ec009c67f002727dc009c59900271b7c009c8c50d09003e65a800f8062003e537800f94f6003e60b800f802a003e2a8800f8076003e530800f94c6003e44c800f985a003e001800f94ea003e274800f8036003e0e9800f9a5e003e005800f94e2003e12f800f859a003e1b8800f9342003e02d800f8052003e682800f94d6003e74b800f94f6003e537800f802a003e53a800f89d2003e00d800f83a6003e697800f982e003e530800f8aa2003e531800f9132003e616800f8076003e010800f95fe003e005800f9b9e003e5a0800f993e003e532800f99da003e01a800f804a003e179800f800a003e138800f80b2003e013800f95c2003e019800f86be003e003800f8ad2003e3c2800f9c92003e500800f9d0e003e2ff800f8eae003e00780139c1e0372007ce87001f327c007ca65001f0054007ce49001f002c007cc17001f003c009c05d002725e4009ca5900270144009c03f00273aa4009c81b0027004c02f4011802229b200ac04d002b299c00aca6d002b29ec00aca61002b1b6c0df401194f6004653080118ada1b22006c00b001b373c006c821001b327c006ca65001b2b7c006c015001b007c006c0a3001b16dc56a400b801600360268a6c801729ec005c02d0017299c005c00b001b29bc006c737001b28dc539400b80160036530800d801a00462c3801184920046016801194de004653d801184ae0046001801194e60046451801191f6004641f80118032004635580118b1200462bb80118dbe00462588011843a004653b8011875e05ca005c00b002316ec533400b806e002e53d800b94c2002e533800b80de002e006800b94ce002e02a800b94f6002e530800b8f0a002e2e8800b805a002e011800b960e002e031800b89d6002e01b800b94de002e005801184a6004634a80118cde00463668038801700dc005ca7b001700b4005c0230017000c005ca6100171744005c00d00170044005c4eb00172994005c06d00170674005ca6100171744005c00d00170534005c1470017053c005ca670017059c005c041001729ec005c02d0017008c005ca65001713a4005c4eb0017000c005c0110017161c005c785001700dc005c00b008b0114027c631009f124c027c533009f013c034c40100d30b4c034c02d00d329bc034ca7b00d30d7c034c00d00d32984034c58700d31744034c78500d3095c034c00300d3001c034c63100d31f44034c91700d301a4038c6e900e31dac038c8ff00e323dc038c17d00e31e84038c79b00e32314038c1f7044d011653d804594de0116533804583da0116022807188b601c6124807184ae01c62658071872e01c604680718b2201c6115807181360612037ca6b00df1b343214055829e01560a38055829a015653080558ba20156001805580aa01be2b6804080c700b4031ca7b00c729bc031ca7700c71104031c21b00c712a4031c0a100c501b6090806d828a1002020c00300832984020ca630083245c1b440238006008e003802394de008e016802394ce008e020802394ee0722008c85900e1003600680118b76299a006ca7b001b00b4006c0110019002e530800b8ba2002e005800280232994008ca7b002301b4008ca7300230044533400b8046002e42a800a80db2984036c5d100db01b4037c02d00df29ec037c3af00df29dc037c00300df001c0e4406d94ce01b6016806d94ca01b6537806d94f601b61af806d94f601b6537806d882a01b6532806d94c201b63c2806d806e01b6016806d84ae01b6003806d808201b622d806d8f4601b645f806d94ee01b655d806d8db201b64e8806d911a01b60bd806d8f6e15ca01bc03700db29cc036ca6700db1cdc036c04d14d900de01b806d805a01b6537806d946e29ea034c14f00d30534034c00300d32984034c5a10c5d013e001804f800e013e530804f9266013e49a804f8f6e013e51d804f85a60de201bc04d006f29b451a402b800600ae530802b829a00aa016c069005b01b4016c069005b013c016c007005b000c016ca19005b29bc016ca7b005b095c016c02d006f139401bca77006f172c01bca67006f00dc037c06900df1b6c037c04f00df29bc037c02d00df299c037ca7b00df190c530403782c200da036ca7300db1cdc5334069809a29b2027ca7b009f29bc027ca61009f298c027c04f00d301a4036c6db00db070c3094069809a29b2027ca73009f013c034c73714cd013e0268a6c8003013c000ca6d00030004533403f807e01a6248806787ea019e0238250809f019c533401595be0056027801480cf059453d404994de012653a804994f60126024806788a2)))) (q (q (ReplayFast.packedGroup 5 0xc006ca19001b2984006c785001b29ec006c25f001b294c006c2c9001b057c006ca77001b1104006c21b001b0e9c006c43b001b0f9c006c4c5001b2a54006c06b001b0214006c581001b0d94006c24303b1002636d800994f600265378009802a002653a800980961172002c015000b29d4002ca7b000b0014004ca6b00130024006c047001b13cc006c00d0027000c009ca610027003c009c35100271b6c009c007002724142b3400d82ae2992004c005001329ac004c009001b0034539400980160026538800980ae299a002ca7b000b0014004c0190013055c53240058026001600d800594de0016002800994f600262208009802a002653a800984be002600e8009800a002653d800987620026539800980160026538800994c2002600a800994ea0026533800982ce002602b80098012007e1678b7c80132984004ca7300130054004c003001329d4004ca6f00130dc4004ca7b0013097c004c36b0013002400fc30d0565002600a800994ea0026537800994e600261b8800994f6002612f800986d600262348009801e002636d8009800e0026001800994c60026530800980160026024800980c20026516800994e2002648f80098c6a00261d880098882002610d800992e6002628180098012007e50c801f8f0a007e017801f8a3e007e31b801f803e00864e4802190b60086351802186da008626c802194f600860018021800e0086005802194e200863f280218a9e00861f7802196fa00861928a12803f0ed400fca73003f29bc00fc21b003f001c00fc003003f286400fc8a7003f0c3411d401d8f46299a00dca650037299c00dc15514f50066539801994de006653d8019801e006600380198006006650c8019803a006653b80198436006622080198db60066023801994c200663c28019802a006653a801989e6006635880198c0a00660f3801986e2006612f8019920a00662af801980c200662cb8019812a00661da8019895600662c080198a3e006601e801981f60066083801986b600661aa86d0802729cc009c015002729d4009ca6f002729ec009c25f0c010036537800d94f6003600a800d94ea003612f8600800b30b4002cc17000b2984002ca63000b2264002c005001b000c006c00f001b140c006c00b001b3a5c006ce0f001b29cc006c007001b1e14006ca7b001b29bc006c015001b3924006cdcf001b0bcc006ca77001b3a1c006c569001b057c006c2c9001b216c006c469001b1a8c006c1d3001b34bc006cb91001b299c006ccb5001b3414006c2b9001b0d3c006c2dd001b2bfc006c51b001b0494006cb41001b36ec006c821001b00cc006c5ff001b) (ReplayFast.packedGroup 4 0x2984005c0050017298c005c5c300170134536400994c20026002800994de0026004800b802a002e53d800b94ea002e12f800b8b8e044a004ca6100130014004c5c7001329ec004ca6f00130054004ca750013298c004c5c3001329b4004c4f314f900160028009809a29b2002ca7b000b29bc002c015000b29d4002c003000b001c002c00f000b2864002c6db000b0014004c0650013210c004c9f9001329dc004c8d100130f4c004c3fb14cd001636d800594c200163c28005802a001653a800594f600160028009808e002627980098c561ac2002c005001329cc004c00f00131b6c004c00b001329c4004c0030013001c004c00d0013298c004c01300130064004c00500130044004c00914cd0046530801180060046007801194c600462818011800a004653980118f0a004653d801194de004600a801194ea004612f8011801600465388011800e004653b801182be004649880118ce200464fb80118592004642d801188d20046351801183a6004626f8011972200460f3801194ce004609d80118ada004622980118b7600460088017802e006e1f6801b8772006e5098b7c8033299400cc5bb14cd004e2a6801394d6004e533801385d2004e00480138a92004e30f8a76801b0054006ca75001b29bc006c371001b1b6c006c007001b)) (q (ReplayFast.packedGroup 2 0x1e00a800794f6001e537800794ea001e12f80078c82002a001c009000729cc001c015000729d4001c003000f29ec003c007001f011c007c4f3001f13a4007ca6d001f28641f9400d869200364fc800d801e0036003800d8006003650c800d94c200362e4800d8b9a0032007c04d14d9003625583648017) (q (ReplayFast.packedGroup 1 0xe53d800394de000e5308003802a000e53a800384be000e00280038b8e000e004800394e6000e00580038006001e006800794c2001e00280078b8e) (ReplayFast.packedGroup 0 0x53480018002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8040000001000000040000000000000000000008000000010080000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8040000001000000040000000000000000000008000000010080000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8040000001000000040000000000000000000008000000010080000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [43, 52, 87, 174, 204, 234, 243] 0x8040000001000000040000000000000000000008000000010080000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 21 ≠ false
    have hv : Q7.OrbitH7.ext p d 21 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
