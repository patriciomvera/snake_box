import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0xc6d8630a)) (leaf 0x3605c0a01322584a088)) (.fork (.fork (leaf 0xb61342580b) (leaf 0x11b62f26e)) (leaf 0x400708de1b836050060))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0xf0dda3b2)) (leaf 0x1822e450841)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x148860)) (leaf 0x3905a0ac15021012)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0xdc5b1360)) (leaf 0x17e2bc5588f)) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x13065927a)) (leaf 0x1fa3d45a875))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x105e04406)) (leaf 0x1be35c698c7)) (.fork (.fork (leaf 0x3105209411822042804) (leaf 0x2b5)) (leaf 0x1c237c6e8db))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x123896)) (leaf 0x1c23045089d)) (.fork (.fork (leaf 0xae14c23817) (leaf 0x126645274)) (leaf 0x1fa3c47686d))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xfa5ed25c)) (leaf 0x1131cb)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x150870)) (leaf 0x7e0ec1b833)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0xe65c5388)) (leaf 0x17e2dc59837)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x142854)) (leaf 0x1fe3ec7b8ef))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x134838)) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1a625c49883) (leaf 0xbad6e238))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(prev h 6 4 (by decide))⟩,(low h 76 [75, 74, 80, 68, 92, 108] (by decide))⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 30 5 (by decide))⟩,(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(prev h 18 4 (by decide))⟩,(up h 96 [92, 80, 32] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 47 0 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(prev h 12 5 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(inc h 36 5 (by decide))⟩,(up h 122 [126, 90, 58] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(prev h 24 4 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩,⟨⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(start h 2 (by decide))⟩,(cycle h [109, 110, 111, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 80 [78, 96, 112] (by decide))⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 33 6 (by decide))⟩,(up h 118 [120, 126, 54] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 21 2 (by decide))⟩,(bitC h 36 1 3 (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(pinD h 55 0 (by decide))⟩,(cycle h [25, 27, 29, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(prev h 15 4 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 127 [125, 123, 119] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 3 1 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0xcdd94242)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x139842)) (leaf 0x1f23c474869))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0xf5de4258)) (leaf 0x19231c43847)) (.fork (.fork (leaf 0x1021e43b875) (leaf 0x14c868)) (leaf 0x12223c0880f)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xe0dba24c)) (leaf 0x1ea2e45a895)) (.fork (.fork (leaf 0x1c220430821) (leaf 0x13f84e)) (leaf 0x110a1f))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x10a60d418)) (leaf 0x3b03e06c8d61a83204c058)) (.fork (leaf 0x15a27446885) (leaf 0xb55632c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0xd85a9248)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x13c848)) (leaf 0x1e23bc688b1))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xff5f725e)) (leaf 0x1e234466891)) (.fork (.fork (leaf 0x1021fc3e861) (leaf 0x1816fb2a8)) (leaf 0x13a25446885)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0xec5d1254)) (leaf 0x1fe3045f8b7)) (.fork (.fork (leaf 0x1da1f43682d) (leaf 0x1458da)) (leaf 0x4e01c))) (.fork (.fork (.fork (leaf 0x18a12422805) (leaf 0x114e2226a)) (leaf 0x1fe3846f8cf)) (.fork (leaf 0x1aa2d44e895) (leaf 0xc057923a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(inc h 8 4 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 116 [120, 124, 52] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(inc h 19 7 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩,⟨⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 51 0 (by decide))⟩,(cycle h [7, 8, 71, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 13 7 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨⟨(up h 48 [64, 16, 112] (by decide)),(pinD h 38 0 (by decide))⟩,(conC h 7 (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(prev h 25 6 (by decide))⟩,(low h 108 [107, 106, 100, 124, 76, 44] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(prev h 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(inc h 11 4 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 120 [119, 104, 88] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 22 5 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩,⟨⟨(up h 64 [63, 62, 48] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [66, 70, 74, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(inc h 17 2 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨⟨(up h 54 [62, 22, 118] (by decide)),(pinD h 44 1 (by decide))⟩,(filled h 13 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 28 6 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 4 5 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0xca58d240)) (leaf 0x13a26c4681d)) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x11e635270)) (leaf 0x1ee3bc738e3))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xf3de0258)) (leaf 0x19a32462885)) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x14a864)) (leaf 0x5a09406805)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c815) (leaf 0xdedb624c)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x13365f27c)) (leaf 0x1f23d46c879))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x108609264)) (leaf 0x1b235c64899)) (.fork (leaf 0x13222443885) (leaf 0xb2d5e2ba))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0xd5da4246)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0xf216424819) (leaf 0x128e4a276)) (leaf 0x1fe3c4778af))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0xfc5f13e0)) (leaf 0x1de33c6588f)) (.fork (.fork (leaf 0x1fa2043e86d) (leaf 0x1528f4)) (leaf 0x1021e430859)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xe8dca252)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x145e84286)) (leaf 0x1fe3bc6f8bf))) (.fork (.fork (.fork (leaf 0x18220420821) (leaf 0x1358ba)) (leaf 0x1fa3746a89d)) (.fork (leaf 0x16a25449885) (leaf 0xbd5732e4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(inc h 7 4 (by decide))⟩,(up h 78 [77, 70, 14] (by decide))⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 31 4 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 19 3 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 49 0 (by decide))⟩,(cycle h [2, 6, 18, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 44, 76] (by decide)),(inc h 13 3 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(inc h 37 4 (by decide))⟩,(up h 124 [122, 108, 60] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 25 2 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 10 6 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(inc h 34 4 (by decide))⟩,(up h 119 [120, 127, 87] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(prev h 21 6 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩,⟨⟨(up h 62 [64, 54, 126] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [44, 48, 60, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 16 2 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(inc h 42 6 (by decide))⟩,(up h 127 [119, 111, 95] (by decide))⟩⟩,⟨⟨⟨(up h 32 [16, 64, 96] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0xd159b244)) (leaf 0x1be27c4d88f)) (.fork (.fork (leaf 0xea1742a853) (leaf 0x13a8c4)) (leaf 0x1f63ac718cb))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0xf7de83ce)) (leaf 0x3a0680c918c31044048)) (.fork (.fork (leaf 0x1f22043c859) (leaf 0x14e86c)) (leaf 0x13a2540e815)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xe3dc024e)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x13a66d280)) (leaf 0x1fa3d4768dd))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x10ce12266)) (leaf 0x1f636c698cb)) (.fork (leaf 0x15e23c4580f) (leaf 0xb8569236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x12581a)) (leaf 0x1622b44682d)) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x12d6534a4)) (leaf 0x400788ee1d83a068070))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1035ff260)) (leaf 0x1ea3646a8d3)) (.fork (.fork (leaf 0x12622c42883) (leaf 0x188f0a2ac)) (leaf 0x1722dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xee5d53a8)) (leaf 0x1101bf)) (.fork (.fork (leaf 0x1de1fc3782f) (leaf 0x150e9a28c)) (leaf 0x6604c))) (.fork (.fork (.fork (leaf 0xce12423807) (leaf 0x117e2826c)) (leaf 0x1c237c6c861)) (.fork (leaf 0x16e27c4b817) (leaf 0xc357f2fc))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 9 4 (by decide))⟩,(up h 79 [77, 71, 111] (by decide))⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(prev h 20 4 (by decide))⟩,(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨⟨(up h 60 [64, 44, 124] (by decide)),(pinD h 53 0 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 14 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 39 4 (by decide))⟩,(up h 126 [122, 118, 110] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 26 4 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 71 [69, 87, 7] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(prev h 35 6 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 23 6 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩,⟨⟨(up h 65 [66, 69, 73] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [89, 90, 91, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(prev h 17 6 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩,⟨⟨(up h 55 [63, 23, 119] (by decide)),(inc h 45 7 (by decide))⟩,(filled h 37 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 51, 3] (by decide)),(inc h 29 5 (by decide))⟩,(up h 112 [111, 108, 48] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 5 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x120810)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0x1961342580b) (leaf 0x1388c0)) (leaf 0x1ea3b4728e3))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0xf25dd3b8)) (leaf 0x400608be1782c050040)) (.fork (.fork (leaf 0x10a175) (leaf 0x157ea8290)) (leaf 0x10a20c02803)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xdd5b3364)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x13165b27a)) (leaf 0x1fe3dc5b877))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x106e0640a)) (leaf 0x1ee35c69897)) (.fork (.fork (leaf 0x3104a08c11021441004) (leaf 0x2bd)) (leaf 0xb0d5a2b2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0xd4da2246)) (leaf 0x1c629c528a3)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x13b846)) (leaf 0x1e23bc7586f))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0xfb5ef3dc)) (leaf 0x3b0680cd1943104604c)) (.fork (.fork (leaf 0x1fa2043e87b) (leaf 0x151872)) (leaf 0x19a32c2684b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xe7dc8250)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1d21e434829) (leaf 0x142e7e284)) (leaf 0x1fe3ec7787f))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x110e1a268)) (leaf 0x1c23746689d)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0xbbd702de))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(pinD h 7 0 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(prev h 18 7 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨⟨(bitC h 57 0 4 (by decide)),(inc h 47 7 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(prev h 12 7 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(inc h 36 7 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(prev h 24 6 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(start h 6 (by decide))⟩,(prev h 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(inc h 10 4 (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 119 [120, 117, 55] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(prev h 21 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨⟨(up h 62 [61, 64, 126] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [37, 38, 101, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 15 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 52 [60, 20, 116] (by decide)),(inc h 41 7 (by decide))⟩,(up h 127 [125, 119, 63] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(inc h 27 5 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x122814)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x12263d272)) (leaf 0x1f63b4758e3))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xf6de625a)) (leaf 0x1d2364688c9)) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x14d86a)) (leaf 0x3205c0a813)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xe1dbc24e)) (leaf 0x1ea2d452835)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x137e6827e)) (leaf 0x1fa3ec7a8ed))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1338b6)) (leaf 0x1f63746d8d3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x11b806))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0xd95ab248)) (leaf 0x1622b45588d)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x12c6514a0)) (leaf 0x400788ec1d034058070))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1015fb260)) (leaf 0x1b635c69853)) (.fork (.fork (leaf 0x1021f43c841) (leaf 0x184f022aa)) (leaf 0x1722d44c895)))) (.fork (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0xed5d33a4)) (leaf 0x1fe3045f83f)) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x14685c)) (leaf 0x60040))) (.fork (.fork (.fork (leaf 0x18a13422805) (leaf 0x13683c)) (leaf 0x1c237c6e8d9)) (.fork (leaf 0x1ae2644b887) (leaf 0x11e88c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 32 5 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 20 2 (by decide))⟩,(up h 100 [104, 108, 116] (by decide))⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 52 0 (by decide))⟩,(cycle h [9, 10, 11, 12] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 14 2 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 38 6 (by decide))⟩,(up h 126 [125, 122, 118] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 11 6 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 35 4 (by decide))⟩,(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 23 2 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩,⟨⟨(up h 64 [62, 60, 32] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [74, 76, 90, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(prev h 17 4 (by decide))⟩,(up h 95 [96, 127, 31] (by decide))⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(pinD h 45 0 (by decide))⟩,(filled h 31 (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 2, 98] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 112 [111, 110, 108] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(pinD h 5 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x121812)) (leaf 0x1ba2744a81d)) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x11f637270)) (leaf 0x1e23a4738c9))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xf4de2258)) (leaf 0x19231442845)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x14b866)) (leaf 0xd212414809)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c809) (leaf 0xdfdb824c)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0x1c220430859) (leaf 0x13466127c)) (leaf 0x1fe3f47d8db))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x10960b414)) (leaf 0x1c236464899)) (.fork (leaf 0x19623c45883) (leaf 0xb3d60234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x124898)) (leaf 0x16a2b452885)) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x129e4c276)) (leaf 0x1e23bc768e9))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x12f8ae)) (leaf 0x1e2384688cf)) (.fork (.fork (leaf 0x1fe2043f877) (leaf 0x1538f6)) (leaf 0x1021f43c875)))) (.fork (.fork (.fork (.fork (leaf 0x420740c811) (leaf 0xeadce252)) (leaf 0x1f23045c8b7)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x148e8a288)) (leaf 0x4007f8fa1ec3785f07e))) (.fork (.fork (.fork (leaf 0x9a12422805) (leaf 0x113e2026a)) (leaf 0x1fe3846f8db)) (.fork (leaf 0x1aa2d44c895) (leaf 0xbe57523a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 31 6 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 19 5 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 50 0 (by decide))⟩,(cycle h [4, 20, 36, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 44, 76] (by decide)),(inc h 13 5 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(up h 48 [44, 64, 112] (by decide)),(inc h 37 6 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(prev h 25 4 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 82 [86, 90, 66] (by decide))⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 34 6 (by decide))⟩,(up h 120 [119, 118, 116] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 104 [103, 112, 120] (by decide))⟩,⟨⟨(up h 63 [64, 59, 127] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [58, 60, 62, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 8] (by decide)),(inc h 16 6 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 43 5 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 2] (by decide)),(inc h 28 4 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 4 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0xd259d338)) (leaf 0x1c23045089f)) (.fork (.fork (leaf 0xea15429815) (leaf 0x125643274)) (leaf 0x1fa3c4768e5))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xf8dea3d2)) (leaf 0x1b63346584b)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x14f86e)) (leaf 0x1422741081d)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0xe55c3250)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x13be704de)) (leaf 0x4007e8fa1d83705e07c))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x10de14266)) (leaf 0x1fa3846e8db)) (.fork (leaf 0x1a625c4a893) (leaf 0xb9d6c2d6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xdb5af35c)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x13d8ca)) (leaf 0x1f23d46a8b5))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x104e02262)) (leaf 0x3d06e0d81aa3104a054)) (.fork (.fork (leaf 0x12621441803) (leaf 0x18c7112ae)) (leaf 0x1c2364688c9)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xefdd8256)) (leaf 0x1822fc588a1)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x153ea028e)) (leaf 0x7e07c))) (.fork (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x1378be)) (leaf 0x1c236450861)) (.fork (leaf 0x1422644b819) (leaf 0xc4581300))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(prev h 9 6 (by decide))⟩,(up h 80 [79, 96, 112] (by decide))⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 33 4 (by decide))⟩,(up h 118 [120, 114, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(prev h 20 6 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(inc h 15 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(prev h 39 7 (by decide))⟩,(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 26 6 (by decide))⟩,(up h 110 [109, 112, 126] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(prev h 2 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(prev h 12 3 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(inc h 24 2 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨⟨(up h 65 [66, 73, 1] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [100, 104, 108, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(inc h 18 2 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(inc h 46 6 (by decide))⟩,(filled h 61 (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 112 [108, 80, 48] (by decide))⟩,⟨(up h 76 [75, 80, 12] (by decide)),(prev h 5 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0xc7d8830e)) (leaf 0x13a26c4981b)) (.fork (.fork (leaf 0xd61342580b) (leaf 0x11c63126e)) (leaf 0x400708de1b8360680a0))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0xf15db3b4)) (leaf 0x400608bc1702c050040)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x1576a7290)) (leaf 0x3906a0cc19021022)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xdcdb2362)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x10815d) (leaf 0x130e5a27a)) (leaf 0x1fe3dc738b7))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x106605408)) (leaf 0x1be35c69897)) (.fork (.fork (leaf 0x3105209411021441004) (leaf 0x2b9)) (leaf 0x119882))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0xd45a1246)) (leaf 0x1c230450899)) (.fork (.fork (leaf 0xb215c24819) (leaf 0x126e46274)) (leaf 0x1fa3b4668ad))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0xfadee3da)) (leaf 0x3b06e0d019a3104604c)) (.fork (.fork (leaf 0x1021f43d86d) (leaf 0x173ee02a0)) (leaf 0xa213424845)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0xe75c7250)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xd219424829) (leaf 0x141e7c284)) (leaf 0x1fe3ec778df))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x10fe18268)) (leaf 0x1c23746a89d)) (.fork (leaf 0x1a626c49883) (leaf 0xbb56f2dc))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(prev h 6 6 (by decide))⟩,(up h 77 [78, 73, 13] (by decide))⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 30 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(prev h 18 5 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 47 6 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(prev h 12 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(bitC h 45 0 3 (by decide)),(inc h 36 6 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(prev h 24 5 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩,⟨⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(start h 4 (by decide))⟩,(pinD h 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(inc h 10 3 (by decide))⟩,(up h 80 [76, 96, 112] (by decide))⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(inc h 33 7 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(prev h 21 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 62 [61, 64, 54] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [34, 36, 38, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(inc h 15 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(inc h 41 5 (by decide))⟩,(up h 127 [125, 119, 111] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 27 3 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 3 2 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0xced96242)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0xa213424811) (leaf 0x12163b272)) (leaf 0x3d03e0748e61c832054068))) (.fork (.fork (.fork (leaf 0x24c2983303605c09c11006) (leaf 0x12d82a)) (leaf 0x1b2344648c5)) (.fork (.fork (leaf 0x1021e43b859) (leaf 0x1656c3298)) (leaf 0x15e23c1780f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x12781e)) (leaf 0x1ea2e45a835)) (.fork (.fork (leaf 0x1c619431823) (leaf 0x136e6627e)) (leaf 0x1141fb))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x10ae0e41a)) (leaf 0x1151d9)) (.fork (leaf 0x13a2344280d) (leaf 0xb65652c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0xd8daa248)) (leaf 0x16e29c51827)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x12be50278)) (leaf 0x1e23b4688b1))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1005f925e)) (leaf 0x1e238468851)) (.fork (.fork (leaf 0x1021fc3c841) (leaf 0x15587a)) (leaf 0x16a2944a885)))) (.fork (.fork (.fork (.fork (leaf 0x820840c811) (leaf 0xecdd23a2)) (leaf 0x1fe3045f8af)) (.fork (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0x14ce9228a)) (leaf 0x5b036))) (.fork (.fork (.fork (leaf 0xaa13422805) (leaf 0x11562326a)) (leaf 0x1fe3846f85f)) (.fork (leaf 0x13225c49887) (leaf 0xc157b2f4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(inc h 8 6 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 40 [38, 36, 8] (by decide)),(inc h 32 3 (by decide))⟩,(low h 116 [115, 114, 124, 100, 84, 52] (by decide))⟩⟩,⟨⟨⟨(low h 19 [17, 23, 27, 3, 51, 83] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 100 [98, 104, 108] (by decide))⟩,⟨⟨(up h 60 [59, 64, 44] (by decide)),(inc h 51 6 (by decide))⟩,(cycle h [7, 23, 71, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(inc h 38 4 (by decide))⟩,(bitC h 60 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(prev h 25 7 (by decide))⟩,(bitC h 43 1 4 (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(prev h 1 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(inc h 11 5 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 35 3 (by decide))⟩,(up h 120 [118, 104, 88] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(inc h 22 7 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩,⟨⟨(up h 64 [63, 60, 32] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [66, 74, 82, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 8, 32] (by decide)),(prev h 17 3 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩,⟨⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(inc h 44 6 (by decide))⟩,(filled h 26 (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 2] (by decide)),(inc h 28 7 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(prev h 4 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0xcb58f240)) (leaf 0x1422744681d)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x11ee36270)) (leaf 0x1de39c718a7))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0xf45e1258)) (leaf 0x1aa32462885)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x15e6b5294)) (leaf 0xb21240c809)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c809) (leaf 0xdf5b724c)) (leaf 0x16e2cc51893)) (.fork (.fork (leaf 0x10aa13) (leaf 0x133e6027c)) (leaf 0x4007c8f61e83a06c0b8))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x108e0a412)) (leaf 0x1f23846c8d5)) (.fork (leaf 0x19226444885) (leaf 0x11a804))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0xd65a5246)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x1b216424819) (leaf 0x12964b276)) (leaf 0x1e23bc5786f))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0xfcdf23e2)) (leaf 0x1c2344678c9)) (.fork (.fork (leaf 0x1fa1f43a85d) (leaf 0x17aeee2a4)) (leaf 0x1ce38c33863)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xe9dcc252)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x144858)) (leaf 0x4007f8f61dc3785f07e))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x11361f26a)) (leaf 0x1ba3344e85d)) (.fork (leaf 0x16a2744c895) (leaf 0x11d80a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(inc h 7 6 (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 31 5 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(inc h 19 4 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(inc h 49 6 (by decide))⟩,(cycle h [4, 12, 36, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 76] (by decide)),(inc h 13 4 (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 37 5 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 25 3 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(inc h 10 7 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(inc h 34 5 (by decide))⟩,(up h 119 [120, 87, 55] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(prev h 21 7 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩,⟨⟨(up h 62 [58, 46, 126] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [49, 51, 113, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(inc h 16 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 43 0 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 28 3 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0xd1d9c336)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xea15429845) (leaf 0x124e42274)) (leaf 0x1fa3c4768eb))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xf85e93d0)) (leaf 0x3a06c0d019231862048)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x16c6d129c)) (leaf 0x14226410819)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x128820)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x13b66f280)) (leaf 0x1fa3b46e87d))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x10d613266)) (leaf 0x1f636c6989b)) (.fork (leaf 0x1422444788d) (leaf 0xb8d6a2d2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xdadae24a)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x12de544a6)) (leaf 0x1fa3e47a8b5))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x131832)) (leaf 0x1ea354698c5)) (.fork (.fork (leaf 0x11621441803) (leaf 0x15787e)) (leaf 0x1822fc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x12b826)) (leaf 0x1822fc5c8b1)) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0x1478de)) (leaf 0x73))) (.fork (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x118e2a26c)) (leaf 0x1c23746c8a1)) (.fork (leaf 0x1ae2dc4b817) (leaf 0xc3d802fe))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(prev h 9 5 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 33 3 (by decide))⟩,(up h 118 [117, 120, 126] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(prev h 20 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(inc h 53 6 (by decide))⟩,(cycle h [12, 16, 76, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 39 6 (by decide))⟩,(up h 126 [118, 110, 62] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 26 5 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 72 [71, 70, 80] (by decide)),(prev h 2 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 12 2 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 35 7 (by decide))⟩,(up h 122 [124, 126, 90] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩,⟨⟨(up h 65 [66, 69, 1] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [91, 92, 95, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 96 [95, 92, 88] (by decide))⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(pinD h 46 1 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩,⟨⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(inc h 29 7 (by decide))⟩,(up h 112 [110, 108, 80] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 5 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0xc958b240)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0x1961ac2580b) (leaf 0x11de34270)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x12c8a8)) (leaf 0x400608be1782e058040)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x15aeae55a)) (leaf 0x5209404805)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x12689c)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x13e84c)) (leaf 0x1111f7))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x10760740c)) (leaf 0x1f23846c8d7)) (.fork (.fork (leaf 0x12e23c44887) (leaf 0x63e)) (leaf 0xb1d5c2b6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0xd55a3246)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x128649276)) (leaf 0x1e23bc7386f))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0xfbdf03de)) (leaf 0x3b06e0d019a3286204c)) (.fork (.fork (leaf 0x1fa2043e875) (leaf 0x1776e72a2)) (leaf 0x1ae34c2b853)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x129822)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x1438d6)) (leaf 0x1fe3ec6f87f))) (.fork (.fork (.fork (leaf 0x1821041f821) (leaf 0x111e1c268)) (leaf 0x1fa3846e85d)) (.fork (leaf 0x13a25449885) (leaf 0xbc5712e0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(inc h 7 2 (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 37 [53, 5, 101] (by decide)),(inc h 31 3 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(prev h 48 6 (by decide))⟩,(cycle h [2, 4, 18, 20] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(pinD h 37 0 (by decide))⟩,(bitC h 58 1 2 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 24 7 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩,⟨⟨(up h 67 [68, 71, 75] (by decide)),(finish h)⟩,(prev h 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(inc h 10 5 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 34 3 (by decide))⟩,(up h 119 [120, 115, 55] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(prev h 21 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨⟨(up h 62 [64, 58, 126] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [41, 43, 105, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 127 [125, 111, 63] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 96] (by decide)),(inc h 27 7 (by decide))⟩,(up h 110 [112, 126, 46] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0xd0599244)) (leaf 0x1be2844f88f)) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x12363f272)) (leaf 0x1f63bc758e3))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xf75e73cc)) (leaf 0x3a06c0d019231044048)) (.fork (.fork (leaf 0x1021e434859) (leaf 0x168eca29a)) (leaf 0x420740c815)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0xe2dbe24e)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0xda19431825) (leaf 0x140850)) (leaf 0x1fa3ec7a87d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x10c611266)) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x11318d) (leaf 0xb7567236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403805409004) (leaf 0xd9dac248)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x12ce524a2)) (leaf 0x400788ee1d834058070))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1025fd260)) (leaf 0x1b634c49853)) (.fork (.fork (leaf 0x12621c42883) (leaf 0x15687c)) (leaf 0x1c236450899)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xeddd43a6)) (leaf 0x1fe2fc5b83f)) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x14fe9828c)) (leaf 0xc3))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x116e2626c)) (leaf 0x1c237c6c8d1)) (.fork (leaf 0x16e25c49887) (leaf 0xc257d23c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(inc h 9 2 (by decide))⟩,(up h 79 [80, 71, 111] (by decide))⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(inc h 32 7 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(prev h 20 3 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 60 [64, 52, 44] (by decide)),(inc h 52 6 (by decide))⟩,(cycle h [10, 12, 14, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(inc h 14 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 126 [125, 122, 62] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 26 3 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(inc h 2 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 14, 2, 26, 42, 74] (by decide)),(inc h 11 7 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(prev h 35 5 (by decide))⟩,(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 23 4 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩,⟨⟨(up h 65 [66, 67, 73] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [76, 80, 108, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(prev h 17 5 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(inc h 45 5 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 29 3 (by decide))⟩,(up h 112 [111, 108, 104] (by decide))⟩,⟨(up h 75 [73, 67, 91] (by decide)),(inc h 5 2 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0xccd92242)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x11fe38270)) (leaf 0x1e23a4728c9))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xf55e3258)) (leaf 0x19e32463847)) (.fork (.fork (leaf 0x108177) (leaf 0x161ebc296)) (leaf 0xba1340e80d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0xe05b924c)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0x1c220430851) (leaf 0x134e6227c)) (leaf 0x3f43f87d8f21d43685d07a))) (.fork (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x109e0c416)) (leaf 0x1f23846c899)) (.fork (leaf 0x19a23445885) (leaf 0xb45612c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xd7da8248)) (leaf 0x1ca2d452885)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x12a64d276)) (leaf 0x1e23bc768b1))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xfe5f525e)) (leaf 0x1e2344668c9)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x17e6f52a6)) (leaf 0x1021fc3e87b)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x12a824)) (leaf 0x1f23045c8b5)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x149e8c288)) (leaf 0x4007f8fa1ec3b86f07e))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x11462126a)) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x1aa2744a885) (leaf 0xbf57723a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(inc h 8 2 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 31 7 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 19 6 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩,⟨⟨(bitC h 58 0 3 (by decide)),(inc h 50 6 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(inc h 13 6 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(up h 48 [40, 64, 112] (by decide)),(inc h 37 7 (by decide))⟩,(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 61] (by decide)),(prev h 25 5 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩,⟨(up h 70 [69, 66, 102] (by decide)),(prev h 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 11 3 (by decide))⟩,(up h 82 [90, 66, 114] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 34 7 (by decide))⟩,(up h 120 [119, 118, 88] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 22 3 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [61, 62, 63, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 43 7 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 28 5 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(inc h 4 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0xd2d9e33a)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xee1642b853) (leaf 0x125e44274)) (leaf 0x1fa3c4768cd))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xf95eb3d4)) (leaf 0x3943a86d0ce1963084504a)) (.fork (.fork (leaf 0x1f61f43d83b) (leaf 0x16fed829e)) (leaf 0x1c628c31823)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0xe5dc4386)) (leaf 0x1722dc53897)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x13ee764ea)) (leaf 0x4007e8fa1e83b05e07c))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x10e615266)) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1a62cc4a893) (leaf 0x11c808))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0xdbdb035e)) (leaf 0x1622bc5588f)) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x12fe5827a)) (leaf 0x1fa3d4728b5))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x105603404)) (leaf 0x1b235c698c7)) (.fork (.fork (leaf 0x12a23444885) (leaf 0x18ff182b0)) (leaf 0x1c2374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0xf05d93b0)) (leaf 0x1822e4588a1)) (.fork (.fork (leaf 0xf21d432855) (leaf 0x1546a128e)) (leaf 0x2702e03c04005006))) (.fork (.fork (.fork (leaf 0x19613c2684b) (leaf 0x11a62d26e)) (leaf 0x400708de1b034050060)) (.fork (leaf 0x1b22844c819) (leaf 0xc5d84306))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(prev h 9 7 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 33 5 (by decide))⟩,(up h 118 [120, 126, 102] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(prev h 20 7 (by decide))⟩,(low h 101 [103, 97, 109, 117, 69, 37] (by decide))⟩,⟨⟨(up h 61 [62, 29, 125] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [17, 49, 81, 113] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(prev h 15 3 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(prev h 40 6 (by decide))⟩,(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(inc h 26 7 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(pinD h 3 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(prev h 12 4 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(inc h 36 4 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(prev h 24 3 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩,⟨⟨(up h 66 [68, 70, 74] (by decide)),(inc h 63 7 (by decide))⟩,(cycle h [102, 104, 110, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(prev h 18 3 (by decide))⟩,(up h 96 [92, 88, 80] (by decide))⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(inc h 46 7 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 101] (by decide)),(inc h 30 3 (by decide))⟩,(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(prev h 6 2 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0xc758730c)) (leaf 0x13a26c4988b)) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x11be3026e)) (leaf 0x400708de1b836068060))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0xf15db256)) (leaf 0x1822c450841)) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0x156ea6290)) (leaf 0x790da1ac35061092)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0xdcdb224a)) (leaf 0x1de2fc5788f)) (.fork (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0x1306594b0)) (leaf 0x1fe3e47b8b7))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x106605262)) (leaf 0x1ee37c6b8d3)) (.fork (.fork (leaf 0x3105209411821441004) (leaf 0x2b7)) (leaf 0x119802))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0xd3da0246)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xee15c29817) (leaf 0x126645488)) (leaf 0x1e23b4668ad))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xfadee25c)) (leaf 0x1151cb)) (.fork (.fork (leaf 0xf61ac2d83b) (leaf 0x1736df2a0)) (leaf 0x1021fc2083f)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0xe6dc6250)) (leaf 0x1ee2dc59837)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x1428d4)) (leaf 0x1fe3ec7b8df))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x10f617268)) (leaf 0x1fa3846e8d5)) (.fork (leaf 0x1a62cc4b893) (leaf 0xbb56f238))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(prev h 6 5 (by decide))⟩,(up h 77 [78, 73, 69] (by decide))⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 30 6 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(inc h 18 5 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(inc h 47 5 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(inc h 12 6 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(prev h 36 5 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(inc h 24 5 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩,⟨⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(start h 3 (by decide))⟩,(pinD h 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 10 2 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(prev h 33 6 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 21 3 (by decide))⟩,(bitC h 36 1 4 (by decide))⟩,⟨⟨(up h 61 [53, 45, 29] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [31, 32, 63, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(inc h 15 5 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 127 [125, 123, 111] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 27 2 (by decide))⟩,(up h 110 [112, 106, 126] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 3 2 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0xce595242)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xc214426849) (leaf 0x120e3a272)) (leaf 0x1e23a464869))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0xf5de43c6)) (leaf 0x1d2364648c7)) (.fork (.fork (leaf 0x1021e43b869) (leaf 0x14c8e8)) (leaf 0x13e23c0f80f)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0xe0dba372)) (leaf 0x1722d44a835)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x13f8ce)) (leaf 0x1121fb))) (.fork (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x10ae0e264)) (leaf 0x1141d9)) (.fork (leaf 0x19a27446885) (leaf 0xb5d642c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0xd85a9350)) (leaf 0x16e29c51887)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x13c8c8)) (leaf 0x1e23b4748b1))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0xffdf825e)) (leaf 0x1e2384688c9)) (.fork (.fork (leaf 0x1021fc3c861) (leaf 0x181efc2a8)) (leaf 0x19a31446885)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xecdd2254)) (leaf 0x1822fc5b83f)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x14c69128a)) (leaf 0x54028))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x114e22442)) (leaf 0x1fe3846f89f)) (.fork (leaf 0x1aa2d44a885) (leaf 0xc0d7a2f2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(inc h 8 5 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 32 2 (by decide))⟩,(up h 116 [120, 100, 52] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(prev h 19 7 (by decide))⟩,(up h 100 [99, 108, 116] (by decide))⟩,⟨⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 51 1 (by decide))⟩,(cycle h [7, 15, 71, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(prev h 13 7 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(pinD h 38 1 (by decide))⟩,(bitC h 60 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 61] (by decide)),(inc h 25 7 (by decide))⟩,(bitC h 43 1 3 (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(prev h 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(prev h 11 4 (by decide))⟩,(up h 83 [81, 91, 67] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 120 [118, 116, 88] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩,⟨⟨(up h 64 [63, 60, 48] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [66, 70, 98, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(inc h 17 3 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 44 5 (by decide))⟩,(filled h 19 (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 28 6 (by decide))⟩,(up h 111 [112, 127, 79] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(prev h 4 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0xcad8e240)) (leaf 0x1422744a81d)) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x11e635468)) (leaf 0x1de39c718c7))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0xf3de03be)) (leaf 0x19a32462845)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x14a8e4)) (leaf 0x11e21c07807)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0xdedb636a)) (leaf 0x16a2cc51893)) (.fork (.fork (leaf 0x1be1fc2f84f) (leaf 0x13365f4bc)) (leaf 0x1f23a46c879))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x108e0a264)) (leaf 0x1c23646a8c9)) (.fork (leaf 0x19222443885) (leaf 0xb355f2bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0xd5da4346)) (leaf 0x2c8550a614828c41022)) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x128e4a492)) (leaf 0x1fe3c47786f))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0xfcdf225c)) (leaf 0x1de37c6788f)) (.fork (.fork (leaf 0x1fa2043e85d) (leaf 0x17a6ed2a4)) (leaf 0x1ca38c32863)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0xe95cb252)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x146685286)) (leaf 0x1fe3bc5f87f))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x112e1e26a)) (leaf 0x1fa3746689d)) (.fork (leaf 0x13a2644a885) (leaf 0xbdd742e6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(inc h 7 5 (by decide))⟩,(up h 78 [80, 74, 14] (by decide))⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 31 4 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(prev h 19 3 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 49 1 (by decide))⟩,(cycle h [3, 7, 67, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(prev h 13 3 (by decide))⟩,(up h 89 [90, 81, 73] (by decide))⟩,⟨⟨(up h 47 [39, 63, 111] (by decide)),(prev h 37 4 (by decide))⟩,(up h 124 [116, 108, 60] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 25 3 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 68 [67, 66, 100] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(prev h 10 6 (by decide))⟩,(low h 81 [82, 83, 85, 89, 65, 17] (by decide))⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(prev h 34 4 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(inc h 21 7 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩,⟨⟨(up h 62 [64, 46, 126] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [49, 50, 113, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(inc h 16 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(inc h 42 7 (by decide))⟩,(up h 127 [119, 95, 63] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 28 2 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0xd1d9c244)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0xba15429815) (leaf 0x124641274)) (leaf 0x1f63ac718ab))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0xf85e925a)) (leaf 0x360680c918c31044048)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x14e8ec)) (leaf 0x13225c0c817)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xe45c124e)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x13ae6e280)) (leaf 0x1fa3d46e87d))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x10ce12422)) (leaf 0x1b634c6589b)) (.fork (leaf 0x19e2bc4780f) (leaf 0xb85692d0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x12589a)) (leaf 0x1da2c45682d)) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0x12de54278)) (leaf 0x400788ee1d83a0680b0))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x103e00260)) (leaf 0x1ba35469895)) (.fork (.fork (leaf 0x14622c42883) (leaf 0x188f0a612)) (leaf 0x1f23d45c8b5)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xeedd63aa)) (leaf 0x1141bf)) (.fork (.fork (leaf 0x108a0f) (leaf 0x14785e)) (leaf 0x78070))) (.fork (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x11862926c)) (leaf 0x1c237c688a1)) (.fork (leaf 0x16e25c43817) (leaf 0xc3d8023c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 9 5 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 33 2 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(inc h 20 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 53 1 (by decide))⟩,(cycle h [11, 12, 75, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(inc h 14 7 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 39 5 (by decide))⟩,(up h 126 [122, 110, 62] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 26 4 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 2 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(inc h 35 7 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 23 7 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩,⟨⟨(up h 65 [66, 69, 81] (by decide)),(prev h 61 7 (by decide))⟩,(cycle h [90, 92, 122, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(prev h 17 7 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩,⟨⟨(conC h 3 (by decide)),(pinD h 46 0 (by decide))⟩,(filled h 55 (by decide))⟩⟩,⟨⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 29 6 (by decide))⟩,(up h 112 [111, 104, 80] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(inc h 5 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x120890)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0x19616c2580b) (leaf 0x11d633270)) (leaf 0x1ea394718a5))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x12c828)) (leaf 0x400608be1782e050040)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x157ea854e)) (leaf 0x3205404805)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x12681c)) (leaf 0x1e230458891)) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x13165b4b4)) (leaf 0x3ec3f87c0f71e43986b076))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x107607262)) (leaf 0x1c23646b8c9)) (.fork (.fork (leaf 0x2904a08c11021441004) (leaf 0x2bf)) (leaf 0xb155b2b4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0xd4da2342)) (leaf 0x1c62cc528a3)) (.fork (.fork (leaf 0xb215424819) (leaf 0x13b8c6)) (leaf 0x1fe3c4778e7))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0xfbdf025c)) (leaf 0x370680cd1943104604c)) (.fork (.fork (leaf 0x1fa1f43d875) (leaf 0x176ee62a2)) (leaf 0x1aa34c2a853)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xe7dc838e)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x143856)) (leaf 0x1fe3ec6f8bf))) (.fork (.fork (.fork (leaf 0x1021041f821) (leaf 0x11161b268)) (leaf 0x1fa3846e89d)) (.fork (leaf 0x16a2644a893) (leaf 0xbc571238))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(pinD h 7 1 (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(up h 37 [45, 5, 101] (by decide)),(inc h 31 2 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(prev h 47 7 (by decide))⟩,(cycle h [2, 4, 10, 12] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 88 [96, 72, 120] (by decide))⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(prev h 36 7 (by decide))⟩,(low h 123 [124, 121, 127, 115, 107, 59] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(inc h 24 7 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(start h 7 (by decide))⟩,(prev h 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(prev h 10 4 (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(inc h 21 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨⟨(up h 62 [61, 58, 126] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [41, 42, 105, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(prev h 15 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 127 [125, 111, 95] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 64] (by decide)),(inc h 27 6 (by decide))⟩,(up h 110 [112, 126, 78] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 3 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x122894)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0x1a615429813) (leaf 0x122e3e272)) (leaf 0x1da3ac718cb))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0xf75e725a)) (leaf 0x1d236464889)) (.fork (.fork (leaf 0x1f22043c875) (leaf 0x14d8ea)) (leaf 0x1a624c29813)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xe25bd24e)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0xd219431825) (leaf 0x13866927e)) (leaf 0x1fa3ec7a8dd))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x10be10266)) (leaf 0x1ba36c6989b)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x11b886))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0xd95ab354)) (leaf 0x15a2ac4682d)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x12ce52278)) (leaf 0x400788ee1d034058070))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x101dfc260)) (leaf 0x1ae34c49853)) (.fork (.fork (leaf 0x1021e430841) (leaf 0x1857032aa)) (leaf 0x1822e450899)))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0xeddd4254)) (leaf 0x1fe2fc5b8af)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x1468dc)) (leaf 0x43))) (.fork (.fork (.fork (leaf 0xca15422805) (leaf 0x11662526c)) (leaf 0x1c237c6e8a1)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xc1d7c23c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(inc h 32 6 (by decide))⟩,(up h 117 [118, 113, 101] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(inc h 20 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨⟨(up h 60 [58, 64, 124] (by decide)),(pinD h 52 1 (by decide))⟩,(cycle h [9, 41, 73, 105] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(inc h 14 3 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 38 7 (by decide))⟩,(up h 126 [125, 122, 110] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 26 2 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(pinD h 2 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(prev h 11 6 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 35 5 (by decide))⟩,(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 23 3 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩,⟨⟨(up h 64 [60, 48, 32] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [76, 80, 92, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(inc h 17 5 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 45 1 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 2] (by decide)),(inc h 29 2 (by decide))⟩,(up h 112 [111, 110, 80] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 5 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x121892)) (leaf 0x1ba2744681d)) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x11f63746c)) (leaf 0x1f23c4748e5))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0xf4de23c2)) (leaf 0x19a31442845)) (.fork (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x14b8e6)) (leaf 0x11e22c0780b)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0xdfdb836e)) (leaf 0x1722d452895)) (.fork (.fork (leaf 0x1c21842c821) (leaf 0x1346614c0)) (leaf 0x1fe3f47d87b))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x109e0c264)) (leaf 0x1c236464859)) (.fork (leaf 0x13a23445885) (leaf 0xb4561234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xd75a7248)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x129e4c496)) (leaf 0x1e23bc768d1))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xfddf425e)) (leaf 0x1c2344668c9)) (.fork (.fork (leaf 0xfe1ec3b83f) (leaf 0x17def42a6)) (leaf 0x1021fc3c877)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xeb5cf252)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x14968b288)) (leaf 0x4007f8fa1ec3b85f07e))) (.fork (.fork (.fork (leaf 0x18a13424845) (leaf 0x113e2043e)) (leaf 0x1c237c6d85f)) (.fork (leaf 0x16a2744a885) (leaf 0xbed7623a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 31 6 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(prev h 19 5 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(pinD h 50 1 (by decide))⟩,(cycle h [5, 7, 69, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(prev h 13 5 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨⟨(up h 48 [44, 16, 112] (by decide)),(prev h 37 6 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(inc h 25 5 (by decide))⟩,(up h 108 [112, 100, 44] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(inc h 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 11 2 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 34 6 (by decide))⟩,(up h 120 [119, 118, 104] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 22 2 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩,⟨⟨(up h 63 [61, 59, 31] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [59, 60, 63, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(inc h 16 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 43 6 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 98] (by decide)),(prev h 28 4 (by decide))⟩,(up h 111 [112, 109, 47] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 4 2 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0xd2d9e244)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x125643484)) (leaf 0x1e23b4728ad))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xf95eb25a)) (leaf 0x19a32c4584b)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x14f8ee)) (leaf 0x10218420821)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0xe5dc4250)) (leaf 0x17e2e45b8a7)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x13e6754e8)) (leaf 0x4007e8fa1e83705e07c))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x10de14426)) (leaf 0x1c23746d89d)) (.fork (leaf 0x1a626c4a893) (leaf 0xba56d2d8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0xdbdb024a)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x12f65727a)) (leaf 0x1f23d45a875))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x105603262)) (leaf 0x1be3646b8d3)) (.fork (.fork (leaf 0x14621441803) (leaf 0x158900)) (leaf 0x1e23a4688c9)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xf05d9256)) (leaf 0x1822fc58841)) (.fork (.fork (leaf 0x1ea1f43c875) (leaf 0x153ea053e)) (leaf 0x7f07e))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0x119e2c26e)) (leaf 0x400708dc1b034050060)) (.fork (leaf 0x1b22844c895) (leaf 0xc4d82302))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(inc h 9 7 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 33 4 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 20 7 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [16, 32, 48, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(inc h 15 3 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(prev h 40 5 (by decide))⟩,(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(prev h 26 6 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(prev h 2 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(inc h 12 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 36 3 (by decide))⟩,(up h 122 [124, 90, 58] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 24 3 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩,⟨⟨(up h 65 [66, 81, 1] (by decide)),(pinD h 63 1 (by decide))⟩,(cycle h [100, 104, 116, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(inc h 18 3 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩,⟨⟨(up h 58 [60, 62, 122] (by decide)),(prev h 46 6 (by decide))⟩,(filled h 62 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 30 2 (by decide))⟩,(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(prev h 5 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0xc8589310)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x138840)) (leaf 0x1ea3a4728e3))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0xf1ddc3b6)) (leaf 0x400608be1702c050040)) (.fork (.fork (leaf 0x2e83d03e0750e41902a034) (leaf 0x1576a754c)) (leaf 0x790ea1cc390610a2)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b815) (leaf 0xdd5b324a)) (leaf 0x1e2304588af)) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x130e5a4b2)) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x106e06262)) (leaf 0x1ee35c698c7)) (.fork (.fork (leaf 0x3105208c11021441004) (leaf 0x2bb)) (leaf 0xb0559232))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0xd45a1340)) (leaf 0x1c230450891)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x126e4648a)) (leaf 0x1fe3c4778eb))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0xfb5ef25c)) (leaf 0x3b06e0d019a3284604c)) (.fork (.fork (leaf 0x1021f43d85d) (leaf 0x173ee05be)) (leaf 0x19231c24847)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xe75c738c)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x14267d284)) (leaf 0x1fe3ec778bf))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x110619268)) (leaf 0x1fa3846e8cd)) (.fork (leaf 0x1a62cc4d893) (leaf 0xbbd70238))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(prev h 6 7 (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 114 [113, 116, 122] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(prev h 18 6 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(low h 58 [57, 62, 50, 42, 26, 122] (by decide)),(prev h 47 6 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 44] (by decide)),(inc h 12 7 (by decide))⟩,(up h 88 [87, 96, 120] (by decide))⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(prev h 36 6 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(inc h 24 6 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(start h 5 (by decide))⟩,(inc h 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(prev h 10 3 (by decide))⟩,(up h 80 [72, 96, 112] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 33 7 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(inc h 21 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 62 [61, 64, 46] (by decide)),(prev h 55 7 (by decide))⟩,(cycle h [35, 36, 99, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(prev h 15 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(inc h 41 6 (by decide))⟩,(up h 127 [125, 119, 95] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(inc h 27 4 (by decide))⟩,(up h 110 [112, 102, 126] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 3 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0xcf597242)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x121e3c272)) (leaf 0x1131e9))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x12d8aa)) (leaf 0x1d2364648c5)) (.fork (.fork (leaf 0x1f22043c877) (leaf 0x165ec4298)) (leaf 0x19e23c2780f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x12789e)) (leaf 0x1ea2d452895)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x13766727e)) (leaf 0x1161fb))) (.fork (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x133836)) (leaf 0x1ba36c698cb)) (.fork (leaf 0x19a2b446885) (leaf 0xb6d662ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0xd8daa352)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x12c651278)) (leaf 0x1e23a4688b1))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x130830)) (leaf 0x1b635469853)) (.fork (.fork (leaf 0x1021f43c861) (leaf 0x1558fa)) (leaf 0x1ba3344e88d)))) (.fork (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0xed5d3254)) (leaf 0x1fe3045f89f)) (.fork (.fork (leaf 0x10716d) (leaf 0x14d69328a)) (leaf 0x5d03a))) (.fork (.fork (.fork (leaf 0xca13422805) (leaf 0x115623444)) (leaf 0x116a2b)) (.fork (leaf 0x16e2644b893) (leaf 0x11e80c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(inc h 8 7 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 32 4 (by decide))⟩,(bitC h 51 1 3 (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(pinD h 20 1 (by decide))⟩,(up h 100 [98, 108, 116] (by decide))⟩,⟨⟨(up h 60 [59, 64, 124] (by decide)),(inc h 51 7 (by decide))⟩,(cycle h [7, 39, 71, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 38 5 (by decide))⟩,(bitC h 60 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 61] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(prev h 1 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(prev h 11 5 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 35 4 (by decide))⟩,(up h 120 [116, 104, 88] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩,⟨⟨(up h 64 [62, 60, 48] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [70, 78, 102, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(inc h 17 4 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩,⟨⟨(bitC h 53 0 3 (by decide)),(inc h 44 7 (by decide))⟩,(filled h 28 (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 2] (by decide)),(prev h 28 7 (by decide))⟩,(conC h 10 (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 5 0 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0xcbd90240)) (leaf 0x1ba2844e81d)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x11ee3646a)) (leaf 0x1f23c4748e7))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xf45e13c0)) (leaf 0x1ca32462885)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x15eeb6294)) (leaf 0x1322240c809)))) (.fork (.fork (.fork (.fork (leaf 0x13216410819) (leaf 0xdf5b736c)) (leaf 0x16e2cc49833)) (.fork (.fork (leaf 0x1c22043085d) (leaf 0x133e604be)) (leaf 0x1fe3f47d8eb))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x10960b264)) (leaf 0x1f23846c8c9)) (.fork (leaf 0x13623c4688b) (leaf 0x11a884))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xd65a5348)) (leaf 0x16a29451885)) (.fork (.fork (leaf 0x1b21e42c819) (leaf 0x12964b494)) (leaf 0x114a27))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x12f82e)) (leaf 0x1e2344678c9)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x153876)) (leaf 0x1d638c35863)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0xea5cd252)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x1448d8)) (leaf 0x4007f8fa1dc3785f07e))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x11361f43c)) (leaf 0x1fa3744e85d)) (.fork (leaf 0x16a2644a885) (leaf 0x11d88a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(inc h 7 7 (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 31 5 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(prev h 19 4 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(inc h 49 7 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 44, 76] (by decide)),(prev h 13 4 (by decide))⟩,(up h 89 [91, 73, 25] (by decide))⟩,⟨⟨(up h 48 [46, 64, 112] (by decide)),(prev h 37 5 (by decide))⟩,(up h 125 [126, 127, 117] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(inc h 25 4 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(pinD h 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(prev h 10 7 (by decide))⟩,(up h 82 [81, 90, 66] (by decide))⟩,⟨⟨(up h 44 [60, 12, 108] (by decide)),(prev h 34 5 (by decide))⟩,(conC h 9 (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [49, 53, 113, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(inc h 16 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 43 1 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 28 3 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0xd259d244)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x124e42482)) (leaf 0x1e23b4758cd))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0xf8dea25a)) (leaf 0x19e3346584b)) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x16ced229c)) (leaf 0x13a26c0e81b)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1288a0)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x13be70280)) (leaf 0x4007e8f41d83705e07c))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x10d613424)) (leaf 0x1c23746d8cd)) (.fork (leaf 0x340580a012223044010) (leaf 0xb956b2d4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0xdb5af24a)) (leaf 0x1da2b45282d)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x13d84a)) (leaf 0x1f23d4728b5))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1318b2)) (leaf 0x1ea35469895)) (.fork (.fork (leaf 0x14624c42883) (leaf 0x1578fe)) (leaf 0x1fe3dc5f8b7)))) (.fork (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x12b8a6)) (leaf 0x1822fc5c8a1)) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x15369f28e)) (leaf 0xf3))) (.fork (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x13783e)) (leaf 0x1c237450861)) (.fork (leaf 0x13225c4a819) (leaf 0xc458123c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 9 6 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 33 3 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(inc h 20 6 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 39 7 (by decide))⟩,(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(prev h 26 5 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(prev h 2 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(inc h 12 3 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩,⟨⟨(up h 65 [66, 73, 81] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [91, 95, 123, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 96 [95, 92, 80] (by decide))⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(inc h 46 5 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 112 [110, 80, 48] (by decide))⟩,⟨(up h 76 [75, 74, 12] (by decide)),(inc h 5 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0xc9d8c240)) (leaf 0x1ba2744d88d)) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x11de34466)) (leaf 0x1d239c718a7))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xf35df258)) (leaf 0x400608be1782e0580a0)) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x15b6af55c)) (leaf 0x11221404805)))) (.fork (.fork (.fork (.fork (leaf 0x1320640a809) (leaf 0xde5b524c)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x13e8cc)) (leaf 0x112a23))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x132834)) (leaf 0x1c23646b899)) (.fork (leaf 0x18e23c43883) (leaf 0xb255d2b8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0xd55a3344)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0xf21842c819) (leaf 0x128649490)) (leaf 0x1fe3c4778cf))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0xfc5f125c)) (leaf 0x1be33c6588f)) (.fork (.fork (leaf 0x1021f43685d) (leaf 0x152874)) (leaf 0x1b634c2d853)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1298a2)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x145683286)) (leaf 0x1fe3ec5f87f))) (.fork (.fork (.fork (leaf 0x1822042083f) (leaf 0x13583a)) (leaf 0x1ba3546689d)) (.fork (leaf 0x16a2744a893) (leaf 0xbcd722e2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(inc h 7 3 (by decide))⟩,(up h 78 [77, 70, 110] (by decide))⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(prev h 31 3 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(inc h 19 2 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(prev h 48 7 (by decide))⟩,(cycle h [2, 4, 66, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 76] (by decide)),(inc h 13 2 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 37 1 (by decide))⟩,(conC h 8 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(prev h 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(prev h 10 5 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(prev h 34 3 (by decide))⟩,(up h 119 [120, 127, 103] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(inc h 21 6 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩,⟨⟨(up h 62 [64, 54, 46] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [41, 45, 105, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 42 5 (by decide))⟩,(up h 127 [125, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 64, 96] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0xd0d9a244)) (leaf 0x17e27c4d88f)) (.fork (.fork (leaf 0xba15429845) (leaf 0x13a844)) (leaf 0x1de3ac718cb))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xf7de825a)) (leaf 0x3a06c0d019231844048)) (.fork (.fork (leaf 0x1f22043c869) (leaf 0x1696cb29a)) (leaf 0x1322540c815)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0xe35bf24e)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0xea19431845) (leaf 0x1408d0)) (leaf 0x1fa3ec768dd))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x10c611420)) (leaf 0x1be36c6989b)) (.fork (leaf 0x15e2444780f) (leaf 0xb7d68236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0xd9dac356)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x12d653278)) (leaf 0x400788ee1d83a058070))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x102dfe260)) (leaf 0x1ba3646a8d3)) (.fork (.fork (leaf 0x14621c42883) (leaf 0x1568fc)) (leaf 0x1e23b4588ad)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0xee5d5254)) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (.fork (leaf 0x1de1fc3784f) (leaf 0x15069928c)) (leaf 0x64048))) (.fork (.fork (.fork (leaf 0x18e15c24847) (leaf 0x11762726c)) (leaf 0x1c237c6c8a1)) (.fork (leaf 0x16e25c49817) (leaf 0xc2d7e23c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(inc h 9 3 (by decide))⟩,(up h 79 [77, 71, 95] (by decide))⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 20 4 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 60 [64, 52, 124] (by decide)),(inc h 52 7 (by decide))⟩,(cycle h [10, 12, 74, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(inc h 14 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 126 [125, 118, 110] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 26 3 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 71 [72, 87, 7] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(prev h 11 7 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 35 6 (by decide))⟩,(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 23 5 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩,⟨⟨(up h 65 [66, 67, 81] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [86, 88, 118, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(inc h 17 6 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨⟨(up h 55 [63, 39, 119] (by decide)),(inc h 45 6 (by decide))⟩,(filled h 35 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 99] (by decide)),(inc h 29 4 (by decide))⟩,(up h 112 [111, 108, 80] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(inc h 5 3 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0xcd593242)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x11fe3846e)) (leaf 0x1f23c4748c9))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0xf55e33c4)) (leaf 0x1ae32463847)) (.fork (.fork (leaf 0x10c177) (leaf 0x1626bd296)) (leaf 0xda1341680d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0xe05b9370)) (leaf 0x1722d452835)) (.fork (.fork (leaf 0x1c218428821) (leaf 0x134e624c2)) (leaf 0x10f1fb))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x10a60d264)) (leaf 0x1f23846c859)) (.fork (leaf 0x13a24446885) (leaf 0xb4d622c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0xd7da834e)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x12a64d498)) (leaf 0x1e23bc748b1))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xfedf625e)) (leaf 0x1e2384688cd)) (.fork (.fork (leaf 0x1021fc3e879) (leaf 0x1548f8)) (leaf 0x19231444885)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x12a8a4)) (leaf 0x1f23045c899)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x14585a)) (leaf 0x42004))) (.fork (.fork (.fork (leaf 0xca12422805) (leaf 0x114621440)) (leaf 0x1c237c6b85f)) (.fork (leaf 0x13a25442815) (leaf 0xbfd7823a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(inc h 8 3 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(prev h 31 7 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(prev h 19 6 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩,⟨⟨(bitC h 58 0 5 (by decide)),(inc h 50 7 (by decide))⟩,(cycle h [6, 22, 38, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(prev h 13 6 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩,⟨⟨(up h 48 [40, 16, 112] (by decide)),(prev h 37 7 (by decide))⟩,(bitC h 60 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(inc h 25 6 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩,⟨(up h 70 [72, 66, 78] (by decide)),(prev h 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(prev h 11 3 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 34 7 (by decide))⟩,(up h 120 [119, 116, 88] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩,⟨⟨(up h 64 [63, 62, 60] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [66, 68, 98, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 44 0 (by decide))⟩,(filled h 1 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 50, 2] (by decide)),(prev h 28 5 (by decide))⟩,(up h 111 [112, 107, 47] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(inc h 4 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x123816)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0xb215c29817) (leaf 0x125e44486)) (leaf 0x1fa3c4768ad))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x12e8ac)) (leaf 0x3943a86d0ce19832c6108a)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x1706d929e)) (leaf 0x15a2ac1682b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0xe65c5250)) (leaf 0x1ee2e45b8a7)) (.fork (.fork (leaf 0xd219c24829) (leaf 0x13f6774ec)) (leaf 0x4007e8fa1e83b06e0bc))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0x10e615428)) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1a626c4b893) (leaf 0x11c888))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0xdc5b124a)) (leaf 0x17e2c45788f)) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0x12fe584ae)) (leaf 0x1fa3d46a8b5))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x105e04262)) (leaf 0x1ee3646b8d3)) (.fork (.fork (leaf 0x18a25446885) (leaf 0x2b3)) (leaf 0x1e23b4688cd)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xf0dda256)) (leaf 0x1822e458841)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x1546a1540)) (leaf 0x670ae13c24045086))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0x11ae2e26e)) (leaf 0x400708de1b834050060)) (.fork (leaf 0x1b22e44c819) (leaf 0xc6585308))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(prev h 33 5 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 101 [102, 103, 97, 109, 117, 69] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [21, 22, 85, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(inc h 15 4 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(prev h 40 7 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(prev h 26 7 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(pinD h 3 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(inc h 12 5 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(prev h 36 4 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(inc h 24 4 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩,⟨⟨(up h 66 [70, 74, 98] (by decide)),(start h 1 (by decide))⟩,(cycle h [102, 104, 118, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 18 4 (by decide))⟩,(up h 96 [92, 88, 32] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(prev h 46 7 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 30 4 (by decide))⟩,(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(up h 76 [92, 108, 12] (by decide)),(prev h 6 3 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x333e6658ccf10a5331e6708cc71061332e6638ccb10693386414882b19bf017c37083df00ca1b7a66ec84f10ca219c5fe8848998f331c6608820998f331c5ca8810998f330c66388009987336c66187ee99b71f9c3f48cd580861b841d2803f0dbd33466698cd111b5334e4668ca1119d33466688ccf1996232445a8cd919a621a44288853107e20cc041882899a733246688cc3198e2e546658cc11192336446588b119ae22744418cd30fde200466a8811104220d266cc8b7116a1cd442c4cd7916e22d44458739111933566618cc7172a330445b88b511062214438887310ca213c66987ef100220444108831105220ac05884090dc1334e4398871116e22d43f387e90166102c3704cd1999233444594cc9914a32644534cd199a2332c66788a11146222c4468cc91066214c5c98883199b21c439b887297272e4c4344cc9911a222c41487311055333e6658ccf1071332e6658cc11045332e6658b951025332e6638ccb100533466618cd0998f330c66387f09987330c64a87dc9987330c6498cbf0f8e1f243de87bf0f5e1e6c3ca870f0f2d33466688cc71996333c6608b9511122e4c434888710e621c43f888031026208c41c8853106620d4414882b1042204440087ef0fce1fa405b840d0dc12e4e6678cc3192a331c6658b9519822ff45c98cc5106e1f1c42887dd10d61fc442688031066204c4114ccf999e33044124ccf999e2e5440a4ccf9996333c4024ccb998e332c3fa4cc7998e32543ef4cc79986331c3e64cc39926330c3d84c938f52324c3d54cc5998a2162668ccd119822e546678ccb192a331c436886f10b22ff44288b93106e209440a88050fea1f7c3e58cc58f7a1c5c3df4b9390b220a4397882a97fb216441f8733108133466688ccb199e33045ca8c951986215442b883f10822ff43ef87f5100a20544128837107220a4411881310061fc43ee8b930f621f1c04287bc97271ea45c987aa97fb331c66187cb0f9a1efc3d88bfd0f5533466688cc1172a333c6658c95198e330c65f883b107a20a44128815100a1fcc3fa87e70fbe1f2c3e687bd0f66003c3ca879a9997325466587e0992b1f5464a87d699a3330466888269983206464f881a99a32e546688816972b202464b880a99a3333c6688806999f333c66587f70ff21f9c3f087d5172a1f5a668ccd1199e1fea668ccd119821f92668ccd1198a1f4a668ccd119921eea668ccd1199a1e9a668cb8b17121e4a667ccc119961f8a660ccc519821f42662ccc9198a1ee2664cccd19921e92666cb89170e1e42665ccc1198e1f3a660ccc519821eda662ccc9198a1e8a664cb87170a1e3a663ccc119861ed2660ccc519821e82662cb8517061e32661ccc1197e1e7a660cb8317021e2a65fcb8116fe1e2265dccbb169932f65a58cbb8dea2d22657ccaf145932e66578a2a996f32bc5144cb5995e289a659ccaf144932c65118caf8dd62882656c0090eae002a655c0090eaa002a654c0090ea6002a653c0050e9e001a652c0050e9a001a651c0050e96001a650c0090e7a002a64fc0050e56001a64ec0010e4e000a64dc0010e4a000a64cc0010e46000a64bc0010e42000a64ac0010e36000a649c0010e26000a648c6f70dda1c1a647c6f50dd61c12646c6ed0dee1c0a645c6eb0dea1c02644c6330015321e318800a990b18bc0054c838c5a002a640c62b001531fe314800a98fb18540054c7b8c26002a63cc611001531de307800a98eb182c0054c738c12002a638c607001531be2da800698db16cc0034c6b8b62001a634c5af000d319e2d6800698cb16ac0034c638b52001a630c5a7000d317e2c4800698bb161c0034c5b8b0a001a62cc583000d315e2c0800698ab15fc0034c538afa001a628c57b000d313e2bb8006989b15d40034c4b8ae6001a624c571000d311e2b78006988b001c2b680049887001c2b580049883001c2b48004987f001c2b38004987b154c0014c3b8aa2000a61cc54f000530de2418002986b12040014c3388fe000a618c47d000530be228800a985b113c0054c2b889a002a614c44b0015309e224800a984b10cc0014c238862000a610c42f0005307e2168002983b10ac0014c1b878e001a60cc3c5000d305e1e18006982b0f040034c13877e001a608c3bd000d303e1dd8006981b0ee40034c0b876a000a604c00307660002603c00307620002602c003075e0002601c399000530061cb800297ff0e3c0014bfd871a000a5fdc2d300112fe6168800897ef0b3c0044bf5859a00225f9c2cb00112fc615c800897df0adc0044bed856a00225f5c2b300112fa6157800897cf0ab40044be5855600225f1c2a900112f8600482a700152f7e00482a500152f7600482a300152f6e12e800497b3096c0024bd784b200125eac24300092f4e120800497a308fc0024bcf847a00125e6c23900092f2e11b8004979308d40024bc7846600125e2c23100092f0e1178004978300141168006977f00141158006977b001411480069777001411380069773087c0004bb7843a00025dac21b00012ece10c8000976305940004baf82c600025d6c0f100112eae0778008975303b40044ba781d600225d2c0d300012e8e0278004974301340024b9f809600125cec04900092e6e0238004973300bc0004b97805a00025cac02b00012e4e00c80009723005c0004b8f802a) (q (ReplayFast.packedGroup 6 0x3a0e3418e7a9d031bec71a8e7a9cff325466d4e7d8cde1bca73dc6db0df539e6517851b146139de3788cd500721524734c5110dbd38a671486f29cdf39bc7344e758dc237dc06580691cb139ce1f383eb191939c636e86fa9cdf1bc43b1854c9cdb19b43794e6b8d721be2734c5470de1399e0dd81bd1c9b1b5c37d4e519ca23932732c6bb0df1398e2b185fa9cc31c440ad4e5f89c21b9c0b386e49c3f387c03c809c9cbb155472dc5e10bfd396605280a91915395e321855f0cd9395608e8111191d387e70a809b0e52387a729c16702e612da728c1c50dcd393e0e081c70dd2393627186e49c9701040634e4980e2014c0514e478c7e1ada722c0ad1b62322a721c5ff18a217ea720c4e909c21b94088816f1b6d38fe08b811b0df938f63728e13032601dc08b86fc9c771b84064872d019538e636f838b0ebe0e0a71bc01d00a6027a71ac3170d121b92719c6710ede19aa718c6e100760322717c6e502e6064a716c55f0aca38ae10986f09c5319bc3bd866c9a93172c6a44e27884e1b82712c24d1915388e17082df1c0a19a2710ccd5007200f46e986f09c3f018c6454e1d9c3a0d0437d4e1d8d361be419e86e69c371be434b86350d79386610a86f0973b033c3704bc7978e2f645ce8c8a9c2f1b9470981730dcd385604e870b0141384e0c886e49c23138437286e702e60642707c1af0dcd383607e81569c17122437180fd02ad382637881e50425381e140827104f617ec702c55f0de1380e244850e9c031bec34184e10db537fe37080cb0336056a6fec5930b1632326fdc6e108461d842104df982ae057c5d48bf5191d37de06386e09b0304c407f8d809beb01740288c8a9be70da4379863f0df137c60fa86ee9bdf1b842118767084d37b63258647192137ae2fd85fd0b8a17746464de985f20bec2564de7831e1b926f2c6e9091214126f1c6df074614441c04de18c9a19246484ddf8c42376a6eec1010dc5376607d8dd89bb704cc3714dd981fa040436f83db0959375e12a86ee9bab06343724dd38dc21724220841c9b97372c5674dc99b922c726e8cdcb15a1373e6e58ad29b9b372458f4dcb959632945664dc9963232ac58d4dc79b7232346e2c48f096d365e6cb8ae29b87365c5724dc19b2e2b9a6dfcaf305162bd26dec6e1083a10846278c0f191936ee65482b09b730f3c1f08c8c9b6f06543724db58bae175437c827d0de136ce65182f7047536c605786e69b5f1ba421d85049b5b1ba422085049b57156c2fd4da983f21bba6d3c24b048a322a6d2c4e10a19368e33a867b1b430d5c37c4d9f887614126cec14105b205626cdcca905ba0ac26ccc5b90b8632326cbcadf194e2b826cac16702f5364e16486e29b231b7c03081070021363e37c85c70c8a1ada6c6c5df1919362e2de85cf1919362637180f7022233ba6c3c6d90df5361666f83d707aa031c6c1c0390dbd35a637d86d518ce1b6a6b2c1bb036a06f46b28d689b031b8c0988133174e2fb65f68c8e9aff0e8c2a24d7d8dc635ee1638d79804e04c26bbc39b084d35d633586f29ae71b9426684c7091e316e62d8c8c9ae317646464d6f8dca123423284cc9a8b337c0808177095935b6646848f07ce132a6b4c1cb1ad21bec33a86e50d060cbc3798d6d0d2a185c30f86e30dde351434b8c91091a133423280270265351637186fb0dca1b6c3238c91091a35142664d6d8de60cc419786fb0dca1a0c2ce85970b2a16343778d6d0db21b6c2ec86470c963234648848f099a1b8c6a2c0271a8935b63728699191a123c26583ef013a009c3714d698dc635a43724d6b87de132a6b4c6fb0cea1a0c19786f30c361a542cb85950b1a1bbc6a5802719be04c422f81770962123c64685d91acf1a6436c4d6589ba135437481b50dc9358e0da81c519e935861c486de9abf17642dd86009abb1bcc31185630cd1356e00e80610135356635e86f89aaf093c12b85fc9aab042c0ab4d5382ba354609e8141191d353e09182bd0269353605b819b02bd352e2cf859d0b2e026c01386ee9a931b842e685c70196351e02086f09a8b1b8c23281329a871ba406f85049a8303840718d3f8a0a1ba269ecb7d1719327664e8aaa9a7732745544d39993a2a9a69bcc9d15492e4e5c989649a6b2e4c4b14d3397262582698cb9312bd34be5c9895c9a5b2e4c4ad4cd199a223ca669ccd311b134ae66988d69a53334c46a4d2799a6234a692ccd311a1332666488b09a4733244574d21999222b268fccc91155347666488a8999f333c44f4d1b999e2272665cccb11013466665887e998f331c4254d17998e2122670cce1105d3456670882c9983330440f4d13998220725cacb95101d34465ca880c9987330c3ff4cdb99b61fb2687ccdb0fd5325664a87da9a1b32543ec4c9399261eba685cc930f5932fe65f879c9a1332fc3cd4d0796fe1e1a682c6f70d39340e37b868a9a031bb429f4cff8dda14f267ec6f5063533ee37a830699f3312c2db8c8c99ef17ec2fe8c4b0f02323267ac50d0dd133ce00986de99e3064c3724cef826e1b8a676c5570c9e19c2675c07900b6091c0504ce98dde157c2b286f103b207d2673c6f90b961ada672c6f30abe190c3344ce38c7e190407d8156993b2a8464e8aa29727255c64d8958999f332c4428ccf1725337603d807d0dca322c1fa8ca31919332e6638ccb19b9) (ReplayFast.packedGroup 6 0x3a8e42f8d119a22210a73fcd11108d324e6498e7e9e7f3cfc73f4d3d96f634f2685c7831a153bf63c28d0a997732ec77e4cbd997a3a8a65dccbb1dfd32f665e8e9e9e173c2c7834ec19d823af2785cf0b1e113b067608ebe9e173c2c6e64ec19d823722785cb0f1e153b065868ec09e233c447864f139e263c3a761cec31d893c467888dc09e273c4c6e14ec39d86365a788cf1115b93c4e7898ada9d873b0c56c4f119e22373a789cf131ba13b0e7618dca9e232afc7884f13957a3c4a761cabb1d8532c65058cb09e333c647814f1b9e363c5278ecf1d1e2d3cbe7978f2a9e633cc47634f299e52274c7964f3393563cca5c9cb931e0934d669a8f249a6734cc7934d319a623ce2697cd2f1e753cf679e89411a59349645c8d249a3b223c68e4cc399863382688cd111a29330e6618cc09a2334446894cc399862e52688cd110ffa343c3e08d0c9a17342c68387989f9b38743734fcb8b361bba7e4c2fb0df13b6e0208eda9da33b443704eed82fa3bb26c0cd810dc537ae6af8dea9df33be43714ee587aa3b926a3c63f1a8d325664a86f89caf395c3794e119ca238427e3c3690dd133b667686f29f8b33541d54d4f9a9e1b8a674c56319d13f0e66f806c9f83364c3124e339c661bca7dfc50d0dd13ef6653825e9f7732b416a4fb983661b9a7dbc1ad0dcd3ed60d486e69f67142c3744c9b993612127d8c6710de53ebe28486e89f5b141c3744c99993210d27d5c1f70ddd3ea636a86fa9f4f108c3704fa5826a1b8a7d1c1310dc53e8626386e49f3f13143724f9d899e1b927cdc4cd0dc93e6626486e49f2f107c3704f958d6e1be267eceb919f93e4e2a586f09f2332842294f8f993e0f2266ec07319b93e360d586e69f170d7437d4f898a921bc27c3c5350ddd3e16654860c9a073ae46814c97992e01127c1c1d30dd13e0621086e09eff10743704f7d884a1b827bdc38b0dbd3de61c386de9eef032c3704f75819a1b827b9c2170de13dc6651823a9edf03243704f6d80221b7a7b5cc97076d3da629986ee9ecf14bc3774f658a621bba7b1c52d0ddd3d8637085cb1ebf11042114f5d820e055a5f2c15b02ae050409e8be5191d3d6e73586c50c053d66370827b1c753d5e37484410a153d566508c8f05861b8a7a9c5450de13d462b186729e9f38743734f4d8df219d435b4f4b80e201e46454f49994615e27a3c1b50dcd3d160da86e69e87193c32886fe9d730c3c75c4f41883a389c6238c651da5324e64987c49e7f324c3e14f3d92ce25a279dc96712d53ce64b3896c9e6f27044e24f359382271a799c9c113853cc64f489ec9e5f27a44f74f2d93d227aa763cec713f93cae76389fe9e533b1c4fd4ec39d862b12762cec515d93b067608b149d7f3afc5924ebd9d7a2cb274fce9f16a53a8e7518b5a9d773aec5b44f2792ce25ba792c96712e13c8e4e089c89e4327044e54f1f9382273278ec9e913e13c6e4f489f29e3327a44fa4f179d8e280278acec714053c4e7618ac69e233b0c5644f0f9d8a2bba786cec515e13c2e7608b169e133afc5934f079d7a2cba782c96712e53c0e7638a049e033aec5b54cd399a623ba77fce9f16a93bf67518b5c9df7334c4784cd199a2242277cc2bd023a04d25e7cbd5179e028277bc2e905da323a77accd5008200e437886df0a22171c2a24d478c8218f46a381569de70dcc1b786fe9de3009c014852c9ddf010416f81569ddb1b9c03c81831dd739640d74ee98dc2099c05480cc9dcf1bcc31f84890cd13b9666f83db0136315600e86de98a31bec6288c550db13b8e22e845719213b8602c809a9dbf19a43794edd896a30442564edb99aa3b5c71385bf1da53b662df8e729daf3354020841c9dab019c6454ed398363232768c5ff1d9f10742108c691b713b366558c909d9717642ff4ec9891a12c268dc6fb066a1b9a754c48f1d51333e06d8d0980b6026a71ac35b0df638d466486d8997f157c71681d90de133661c286de999306fc27686e4992b171c7354cdb83f6080437e4cd7896e1dcc2574cc5998a2182668ccd119a7334c66b8cc719c233045ca8cc319b6325464987c30f7a332446288b51a2e022441f4cd799ae332c66488c519b2218266bccc9118e348c4628cd7113133166628bfd1a2e218a662ccc519261f0c64a8cdb19862e546608ce117fa2112649cc93197e341c3c287831a121e543848796999333246678d1910e621c468d888b0e6e2232763c6e71d8e1ba44fc81bd13ed3b1e4fc8e5113ed3b0e5608ca315853b1676286f11d861be42e38aea9d873b0c3708ae905022baa762cec30dc22bac13f8ae89d872bac6da8ae89d832c446548b129d7f2c8c6c98b209d7b2ca46568b2a9d771b9c5b38e1d16c93a7e5a78e9f0df21a045a84ea396ae2d647518eb99c6a1bea75bc27104e639aa749c0411d253ad6379861f0ce13ace09081190df93ac6517851314613abe5248a4b0a42147437f4ead803a04c2755ce551bb53aa61e584b29d4f132c3724ea5892205cc3724ea396ae0c3c5ac4ea196ee2de274fcb4f05f62d4274ec6f90ba639aa74dc31306653a660d886e69d0f016c7434e9786d61ba274ac113021e1bf2749c2df02b53a460f886fc9d1f04540918c8e9d1b0b6c6474e839d061bea745c55d0ce13a260af871f02b93986730815c9cef010473b4e87804e026a742c3810dbd))) (q (ReplayFast.packedGroup 6 0x1b841e68f7d18323dea60bcfa1182e3e6a82bc7431f0541566898d0ca0a728bc0ed8a30a0a3249c0a18924a09f30446068ea69c5f38bc373504d838a38ba825c6e11cb23dd26c2cd8507aa1b82824ce5f0dce0714678504781fe03cc72a8fd11bb541160ea8f70a05735c481550438dc20e841e98f7ea08335c43004e179c2e384472786fa9d571c340828eaa97372e6c5ea8c8aa07f2cec59c82f105de1bf26c1c3d507ae360c370503d8f7a00a43df503b92ea3a944bb503994f229dc81685370dfd378659d8de1167140de47b811f11e940d6373813d02de3ee2819c6df19aa0104742851b0de140c618281dd1b753a460f68e909ae317746b8502f90e602ac438502d94f214ec53b502b8c021df42fe50299852309c7cd4c5b9826316a813ce551ba9409636f8cd90ec63dea805ccd52015408e2888f62a04337b47d8501f98061bfa809ccd5008200e48094c9b81f6055a809ce850a221bc2661c3910dbd37065ea8db69fb303ec0bd4fd1858a0afc6474f079676194c59c4c939d7a324c68f8d2711ce3c1c69489151e1234bc7e88d2b11d6240c48d8cd31a46241c48e8fd3126e3c3c7ec8dc112663c344c489851986267c4cd89971e563c8479190011e4a3c5c78a8f311fba3c147968cb3148228f451c8a5914aa29445378a6b14ce33845438a83202530b66158373185a0dbc7798f43193540760f38dbaa03715743784eb39bda39b274ace951d66323a80cc3e51919405e53c853914ed405652d8a571fc229bc5358a851502404e69690119e762ad45598fe51a1e2c146604d1b89c2346a623cc470dc5403e1ce86fea01b0ce4373500b88ea055a623ce551f493e267a98f89188e3184646500980421b7a5ffc6ef07263da45ff8cd8a00f2f3c802c247066531662fe8c5919ed400e5328a7e9e6b299453d4cb1946a2932688cd1114a532d651a8a529e073c0c65a4f299e5232c26e1cdc31e6940064c98f349e67370c7994fff93263cca6e4cdc912f53cf679e897a998737244c04fe7922224aa75fcebf12613c2648889309a4b238c47d4d2991c6240268ecd1d1a513bfe77f8d249d8f34746924f279e4e34466888ec71e073c0c6cbcd971b87370c6e0cdc11b9337246e6cdcd1d7f3afc75ecebd1e113b467218ed09d7b3af4783cf071dff331477f4e479c8e1be2649cc931fcd3cfe79f8cc29a2f3cfc68b4cc79e7e331a74fcf3f1d3d3ff679f8fe69e4f3cfc7934d119e7e3442763cf3f1d8d3c0e79f8f029b2f3cfc6cb4dc39e7e370a6e0cf3f1b81372679f8dc89b9b3cfc6e64ebf9e7e3afa784cf3f1e113af679f8ebc9e0f3cfc7834eff9e7e3bfa73fcf3f1cfd3a8e79f8ea2998b3cfc6624ffb8bce16927fcc5e70a853fde32b86269feb195c2a04ff38cae0eb27f8c68f0d193fbe350869e9fdb072418f4feb852a01ba7f4c2f3024d332e17982e6998f331c6654e9f998e3a7a7f3ccc710f5345e68b8fe69cff39fc43b4ea39d4621da661ccc310ed3f9e661887c998b330c6624f019e022dca686cf0116e132ee59f8cba9a272cfc6894f0b9e162cda660ccc1166d3c467888d0c9a2b34546864fe59e222bf27f1cd1515f932765458c9c99c32a2c6704fe1951233827efca5f14e53f7652e8a729fb7297c53a4caf995e291a78cccaf14893c967928a449e3f3c7c78c4f2b9e3e3caa6e5cdcb1e553f664c689a29faf262c4d14fd5931626925c9c93b17253f4e49e8b929d8b24f47624cd199a2248a691ccd11241332e6658d229a3334646914e9f99963a7a7e8cd191d3d39fe73f885c9987330c42e4ea399863a8a7e7cb7516f1342e3ca8d0a9a0f1e5c6854efd8f2a3bf25cac7971df93b067608b349e273c4c5ca4d0d9e262bfa687cf1315f13b0e7618af6972b3b0c57d4cc399862112663ccc3198d39fe6618e7e9e032d8c7804ebb96c23aea65dcb471975344e5a28cba997b2d0c65e4f0b96163c2a660cb091e153c4655c8f109a2b2adc7884c9d953e3272670ca9d193934ee54d8d3a9a5b2a6469d4d39952e34e279dca951a7134de5498d369e732a4469b4f279e4e293a688cd11146d3c9e6888a32995f287c6574f25943a32ba65cca1b19713c1650c8cb8996f285c65b4f2d942a32da65aca13196932ce5088cb49d8f3b1c6594cb1941a32ca688cd1119613b1e6888a0e9e33279c78c4f2b93ca3c6278dc9e31e353c5e4f08f1a9e3b277c78e4f1593ba3c72797c9db1e5d3cc64ec8f2e9e073c0c7984f2993aa3cc2688cd111e513c0e68889d69e3f26fc78f4dcb937a3c7a790c9bb1e4137464dc8f209e4726dc7914dcf936a3c8a79ac9b31e693cde4d88f349b2f365c79b4f33935a3cda688cd111e65365e4d78d119a2226426e1c9951a2334444bc4dc19a2225f25c9c95317253b164aa8b929a6b254469a4f0f929e34d2699c94d1a653c364a58d329a6325246984d2f928e34c26e4cdc91a5d3cf64a18d2e9a23344479e4dc9928a344668889289b9b24b4688cd11121d3afe4898d119a2223e2784c8fd1a2334444704ebd9a222392695c8c31a5534a64608d289a4f22fc6944f079e0e349a692c8bb1a4d34466888d249e0f344445e4d239136348a74fc8991a45348644b8d209a3f22546904eff9dfe347a68ec8911a3d34466888d1c9dff224c688cd1110e933166888878998f331c6624d179a2e3312688cd1110b5) (q (ReplayFast.packedGroup 6 0x2c146878ab31e762a0c5338a5114922f4c6fa8e5917ae3dda7a4cdfd1e923642866c0590dbe1bc473c805b131e40f47fe8cc71a563bec68f8d2711da241c48e89371e1e261c4cf8dd11e2e3c145208cd117263f5c6e58f2511ce241448c89331e1a260c4cd8dcf1e2a3cb451e8a5b1fb62a348788859004e008c00d80850252298441f88f514de3cfc47f8ce11d8e2454692892f1fce34bc79e897f1ffe265c7948f371e6232cc51c8a57219a405480886fd14ee292c524820b041a37d45dac1f3191d2e4637885c719aa00d40188ef51ea61bbc28d82c7004e09446f88da9013a2e445da86fca18f1ba406d86f306ca1bec7838e97213e3e0c6648d3d1f9e2d045048b6d0df2432486286ef0ac63bd47ca8e6b0d023d1c83386990dca269c37389d1037206dc863867f20762d7c6868d1321ee263c8658d91193e434c123824d218643b2869c6e50df243247ca86810df6431437786f30ac639ac34c867f1b22123c33e86e71dea028404d80290036007436f83d121a6364c15e812f1aba3ec48538ded1eb6309c7aa902108e23672869c0a10dca0fbc64f90070666430c03f90d301023e3c7f683771d9a33f26c8cd711bfa180a5dbca7914ee08240fe86fca1974314377856314c22c0437890cb048e095c12685fb1cb22e7420a907d1ea61b7c289801d01fa3db2865c6f120a240bc599809b003a1b7c83e83a7074624fc44690cb173a37dc052819b0152057c5db815aa1ef431437780fb02f6065c0cc816902d6057c0b08b9d01a243dc37883a920fa3d4c36f8513003a364287bd0c305b20b7480390f5857a323a5dbc8b5207a3a7c6958efb1ffa347c69388ed120e040446f88e7120a247c49b8f0f130e267c6e88f1719a22e4c7eb8dcb1e0a32bc07e86df01e62f9c878885915aa028404d8023003604a437e890d11ea246447f8933122a3c3449789831a5e266c4bf8dcf132e3c5479b8f2d1e62290c6598fdf147e296c5378cdd10823cfc7638d251fce3cf47ff8f291476295c5358a87193a433416c821104ee323c5479084a19b296c5378a5714d62a1c64e90f1151a433480a8a49176e29da862c02721892ebe37480db0dc63e0c1b286fb19923a5c37986f9218218fc31c86410c6a351c378810101e603f407f80410dbe056c5d790f500ba014487b86810cea19fc35486b10dce06e40da81430282066c3728c8f19560af46488fbd0666094412b808d0dde376c2b1907f215e180a7dec2bd0df63ae41888bef1b0e430c6458ddb0bca3ef4011801b19b543c65578565155943d637480db0de61be4320863f21821bc4020815b1a8e03fc0798f8306ca1bec6648e972192431c87a90f10cb61a0433f86a90dce05040cd8c8f01a20af480390c3193e35c46c386031d72095c19950f799be1be46a380fb020235142578f470ee21b9287ac6e901b61bcc37c86410c7e4304378804102b6351c07f80f31f060d9437d8cc9218e43c4340867f0d5239346b88c9f0dce05040cd8c8f01a243ce15e9007218543c607d80fd0dbe04047a386e50dce066c8688dd907b643be3b884aea1db396406850eb862a384a874ca4b03de2922873d0c31cb23dda872cd491b32329472c50e386da1bfa870c4a91f29437e7988ab319663cec51c8a8314a2299a66ec3ef19b943761808e58a1b73bf41bd8d0aa1b3396486850d7883637da86ac6c50c05434e6fb873701a13eee7dd8c8ea1a32e7438e8f74a14f1b9437c86991f623d6c3608c49214d433e6c98e81066543363788a8d0abe39e45579010a19700c40538b9c9933178c64c50c98b9a171c2e58e4b0de1431e37c86e91f06359437350c584a2026a861c26504ee322a833c69720cd430631e86f2992f089464b50bf83422e7285eccd51efd42ee53c820714ed42e67a580a0a16f1a0c7cd50b5907e0fbc42050b3978a3962858c6e51e96384c18c8c8aa157101c85550afa11635c283ec6f10ab641f2834d0690dc9404665a8a6d150e34b46588a6915064042856c4590dbd42ae7228405194a3232854c43f0dfd429e7cf83ef07ea3232810c6f31d0a3dec2928c2b20413ab60818eaca14b14547a450a3804e369c04d50a1806600dc37e509f95e6179457a4e879b4e3a1a845c495211542766fd86dea13701f464550998dc2337c0308f7f07421b7a84bcd711b0d42567228e0ea127332437d507f88ce41fa840cffd1a3e349c4739080a123006c04e8b8f19dd423e6c98fa4a11b29e41018a76a1170ddc7c84f9799aa01047cb5089879a0f7464650738de241cc5d987451c31421e47b8e8f11e9421652b8a6b150e34b455a8fe519822c146878ab31e762a045418a7914ee299c1018a511916292c0f98a4898b731a462d508395e62bd4143828919153f460138fd11f45420647f8d2911ee3b1c25e88411e7d41fe2328c90a0fb14447a9507b9832323283ccdfb1f021b7c66a8e0ca0ef40ac2c68c8c97671bc47b98e2b03aa41ca5ccce191c562e645d986fca0eb0b743784f6b873e3daa839c07700ea336c7a54ef796763bdc59c507185b2323a837cef31f2141b631e86410de2055c01e8ed720d70f6c36f5069892e35aa833c6fb03761b9a832c5971cc5418e05087150145418660d8fa6a0bf06d4373505d8dce32340b384051c1d416e20384051919416609e8e989efb1b7c3708f7d07360e7c37f4f7d8dbe) (ReplayFast.packedGroup 6 0x428428a8d911826306c7cf84af0d0a3b8a877c10121de37626ffc6df07b606d437286f90df633242b185cb1cca433c33f84571bfd2ec637c86e90dc63e0c1b286fb19921bcc31a8639174a3a5c2b18baf0dc2172c86086f105c603ec6718f5d19aa1b7c1ed8f970dce06d43728bb10d521a6487e8fa31f4a00a483f90a10a2a36446098c1b18323e7424f8e38a1433d246b0cc191ac143f616182bd1aa52ec60da86e50dbe0f6c37d8cc90ac61be42e58e65219e19fc2548dff9cce38e25d2c6f90dd21b8c5d786e10dde0b1c0138251174a03a406b80e50b961bcc31e86410de241b407980fd01fe1b7c1ed8ed702b61b9c6ff81410276323c748ce911b512e9637782510dc6009c16386f921823e0c04e86f1174a0b8c6ed8fa317622e3c07980ff21fa00cc01b8145214208846f88fab041e3a445dc8fbaa1fb1bbc64b815b0dce37fc0a086fd191e08840f68faaa1f70d9437d50f9827a03e40af4cdb8bfe1de4300505fa0be1b92607cf7f1f02303c6348dfc9ebb00f47ae50af8dc20e841ed8f7e9f7b39b436285fe9fdb17fc7218c671b714166373816f20b140868388be49eab17fc3628fb0a0232c0480850ed82823a62869ca4b0e8e29227b5c43f1ed5432e51781e91461324e7fe887310e2101c6494d1d862634727f2c97f132d3fa65798af505220a346455085a13e43c45808a5b14de3384840908514f23fa453b5081960243c4808d09f20293fa61038c8e999720fc03d88409a3b0aec19950918286057a649c8591a2e324c41f4c97804a325a5daca790e9229da854c5e3086e17fa733c37306de0ddc6b88e670bfe1944327843721512f9e6b885fe9927216468b8ffd108221c46d88cdca19f1bec6488ded0d0a39ea6ffc13f0066056a628cc511c9a196c3014c0b8a4e14ac66c4cfd804e0b1c67e4bd59dfa0de46854ba79be61ba267ecd7b19fa2e9c6ed4cc787de2e466ed907f1f3d431e37883a720f92ebe371903d0dd2036c69e8a0910b22db437c8f831d2e1bcc5a0836516021bec7e78cc9213e3c1c8788baf1666431c66f805b00ba016402886df1722010466385cd0b96171c6a48a8f0dce06dc0da90e51aca439c372848f16be091c5e98d0d15aa158c6898bd50d0219f4355890d181629846ff8ded219e3ec26ffc6df1862274485a848f01564144817888d0082263c66f88b51942115c86d837711be12dc71c8f8f097a23dc7c8846b127e37fc6a68c9317ce0b645258bb51491302e37d82c718160ccc3238e8097ab1be46ac84af20ce115c22e8c1e986328bc28c8a30998f010486380590dbe014402e8cdf0dd2036c1b286fb1d2e1bcc7c186f90dce331c123825104ae439c37785631f2a39ac2fd86030cfe19f483384151ae2307c1bb84571c71331e37480db116a40f41b286fb218e016c373902f1ffa331c6958efb16821bcc7838d3d1f9e2db47c186f91aca2d7c6868d13036a269c372903b036e06e482889d10082016436f898f00a2017466f8b331d2e43c484f8b011412216456a8f951cd61a0433f867d20ce1a644868d2318161bbc53085631b22307c24790b506ee328422b90db096e3cfc77f8e3911be34844758d27120e23a448e89051a5224dc48c89151d8a24cc4978fd71a6a34cc6e589871306267c4cd8dd11b9e3c5c78a8f051e5a32bc5218fdf186222348738ebd1fce34c44bf89971e6e3cc46598a3f219a02745ea8333057a35742388be5058641c2866c6df0052008c00d902519b22edc5478519202a28bc51c4c3186ee1bcc2b1841507360e7c20885ff1cba3e3c36285e307da12f47148c310dfd302e6bd80f319f9307e3798c911bda18647d84f858c3a145c7c24bd38dde0b1c013809d17a636a67d587451b512e463718baf218e016436f8cdf0dd2036c1b286fb1d2e1bcc7c18a090df21bc42e3855f0dce06e40db81b51aca1b947ca8e6b0cfe19f483386991722094412b832d011a1bbc7ad85fb0c063e8c6ed907d0a2236447148fb1183e302c2f0810120fe0e745ff86190dfe3244618cc3121152e4645a903d0df6016c37c86f10b8e1b9c8178ffd198e34ac77d890d1a4639ac34c8f950cfa19fc34080590dbe1bcc2af8b9116823c1c69e8fcf16da2d7c6868d13134e1b9481d905113a239e4546898f00ba2ccc878909f1602216456a90cd11ba42444758907123a24dc7628fd71b963c946bd86ef14c241f46c883a7074642d449f8d4d02be055c4468f3f1e1e3ddc09e81411a3e3b1c68e898711d234a44cf8905122a374448c892f1e2e24cc6978f051e1a25fc5208983132e3f7c4cd8f371b9e3cc478a8cb31e5a28e451e901514ee2f5c141828519963fa480882e4a19b2b5445a903d205e3ff46638d2b1df6243469189a70dca016c81d905100b21b7c378855f1cde39e4546898f00ba337c59990f10df6427c5808859020203cc07f88df11d6241c48e89371d8a3f5c6e58f2519fa1bbc530907d1b220e9c1d1848f216a24fc44684b71e7e43347878d1f21023b1c68e809d130e2454474899f125e24146e88d2f12323c5c4bf89331e0a265c7868a411e6e260c7ef8f31133632cc6e78a391e2a3cb451e8a5b14ae40545378a6b14ee33847f24cfd8dca0b1c0138333013a376c5f78bd5171e41fc67e81251fd20c7287bcff519fd40465ee82c31f4a41fc0924fe5950e34b455a8fe51982)))) (q (q (ReplayFast.packedGroup 6 0x34565c98d149e0730c481e8f029a2330c481e8d109b8730c481e8dc29e232e4c7884f0b99a23c2a692cc311a4933066688cc09d8333447604fe397263f8a687cb931a1d3b0e5c98ec29e6730c481e8f329b9340f46188dc89ccf30c44734f97986223aa669ccd3120d3df65fa8bab191d304e6098c65191941e637883a320f936ae2e38daaa0d339cc7534d5b8c7e425c0ab4d7b8dc6162c6bd86eea1c300a43714cc79c9e1bec27086e51ac61b9a842cee9191535ae6b586e4a19b00f47064e9799aa0e9c74b8df6998b3d2c04f4bed8df61a0c7d44bf797ee2fb2878d0c70dbd3cd607980ff191d34de79c8d37176a3cd268cc6e10b963e9c62d8600999b05b43734d2399a624346914e9fa07a3a7c446888b199a34625daca8d176a2a3a5c9cad517261bbc1298ad697272b542cd8ad699a31bcc59990971661334e6698c3191ba377446f503da07a1b8a68ccffd1a31414e8298c310ddd435e66a90d69df73e9438c8cee974b41443734b9980ee01d47a58bc917313de62888f78a1230e847bb4c0b945e078451850a7821a36ea775ceeb0dcd422e04d80a317a22e846454c4d9dfa0dd46854f7b9ef63a1460a8c4d1ae133f636f81d91ed9419e22285faa12f0b8432086f8982f1bec60b90969f830da43718fc10df13e7e02081609f831bcc7c8c0fb1a8d2e4683f8f9aa16b03ec7774ff7993e17646fe4e9784f61bc2849ce4f21252e9e13382791e95392e13d8e4aa1530c4c6784baf975e1b8437c85cb175e1b8437c90a9174e1b8c3748f951cd61a0433f86750cfa3a5c07480e7215e1b7c00e8ff719b642d46338db9191a36f47d38c1b18321bcc2b18cdb06ca1bec34b86c30d963ef47aa8c1f172211b42348d931f22047c6ed4ff78dc203a485786df003a039c37782c704a20ccc1b281cb1d721bec379869919d217ec2ff8e431eaa35c436585a11b72168c7d38ddb1fee304c60d84051f82383c63b817f1f3d3a5e37086f91f2a19f433a867f0dce1a0473586e91f063a5c7a29067036e06ec0de86e50df61bcc34c8cfd0dde158c6c88c1f079e123c22a908b214e1b7a5c8c6f30ac61b9466d8f551f4e316c6c98b90a1171bcc2b18c1f0dc239ac7ca83a106ee38e4853c01d0dca03f46778fa320fe364c19690a71c2942d672185630de542a65d386e3175e222c37086e9215242d4074908b0dde302c1b286fa98171b8437c86e901ce172c73580e919b6319c7ca86811e9a17743738dbd19aa302c0af8141027a43d437985630bf6095c7d18fa5066600745f790750dbd43d616190f498171ba407480e70dc21be42e58cdb1f2a19fc6b88e6b18ce17746dc8fa71832040407e86f30ac617ec6058f54a1171be437085cb1f2a1a047a682c7004e0944373908b1af541d637083db1efe33541d1815720ea37e2845c3330dc203cc07e80ff0dbe0f6c7bf8cd507461bc46648c8f17de376a664c2d90282056a85ac6f90dd234f45b68f831d2e0d943798b410df63f3c2e58f4d1e0e3e547358f4516be1b9c4e886810cfe19f483386990dca34340db8d1319fa1bbc5308563183e364424690b51992422c36f801d1f45422e1e7837708ae3e8c7d28029003a41fc7bd908b19aa4242664c6e906ca1bec37c8f8320ce1bcc74b8563183e32842e58f450dca1b9c6648d93065a41c45d286df003a3854677907f214d42d61e786e5216a327c2468ca1134e263c81d9051127e40f474f88b51a563bec6498d1f1a4e23b44838cd117263f5c6e586e91f0606dc0dc83650df6332474b909f0de643c45808b331412216408080fd01fe237c36f90db11ce30c45d28377198a24144868f251c723b1c48f891919aa0e8c694893712662a3c48a8f0f1e1a24bc4c389831a5e267c4cd897f1ba2373c4cb8f171e2a3cdc7828f2d1e62290451e8cb31fbe28e481090cd04ae093456b9084a19b1b9456a8333219a3ae4663809ca0430af48104cfd84a233f2854c6e30dd22e9c5d786e10df203ec85480e901ce172c7ca8e6b0d020d9437986fb0d32438466d90650ac617742fd8f551b7a095c6c98cd51d5a3e9419981570dbe2fbc5d28bb185ba37e2870c0fb1af61bba838c2c3057a41c487e50a981f61ba437086f91f063a5c1b286f30df6172c6648f450dce3e5473586810d32419c854856321c219fc25284990cfa12ac6c88bb10dbe00746ad806104ae05ec05186030d8641a25d8c6f30ac6307c6508d9101f62e941bb8bb10e3e0b7416c815f191e050c6a78f909763055c7ae8cd51c7142a607d8d7b0ddd2e9637883a320f92e9e5d386f90dd21b8c5d786e1174a42a407480e70b96336c5d886f30ac618e4320863520ca41b42fd8e431da241e408080f301fa03fc12b859319aa10346348c230dbe32340ad86e7183605040a184af191e1a0465582bd1d360ccc64886e506162fbc84586fb1bb611842318e5d00523df25d8c6e9215203a45d786e10df2172c37180fb20da1bca854cba50df21ba43718baf0dc243047c18e970de20d9437982e30df6172c2b186390c6a33248548bb10dce06d43728f9702ae38340ad810101e603fc36f81410286323c1ed8cab21de3244354867f1cce12346ff84b71f220e7c1cd84bf08c63d0c73d4f978df21bec66486e7036a1b9431a86390ac6172c1718cd5007a1b7c1ed8f971bfe1aa434c90ef21fa3e8c7d2802920fe) (q (ReplayFast.packedGroup 6 0x453c33f8cc70de21264252804105ba0b646a78d49219205dc6a686e69a9f39ac7e68f470dce2ebc37290f91ce6323c6ff86e301f6353a834c6f320d20c0c66386f10dc245443718f9d1f0603ec3708f9d00b63e3e868817b03321b9a8a8c4890dc6010464d50698de60c0c25284ab228e331c85f86f90cfa19fc24c90690de21b8402090bf1f3a45448688df704ca09dc63b86fb06ca1ba42228bd1227e39d68038e750dcd31de3708f9d008237dc8a086f91cd609dc13290d1229e1b9c73a80ab194a323463b8bd1200e44fe6ae913f0ddd31de34b8f9d088a31dc3728e731f1e30ac6ff4c778dd23d1c7c14c2b8de630ac6f68c9118ee39f28a8c05b0dc1453e37c85b90d3239aa834ccc7217e1be43708f910dc542fe37086f11f3a016c72550d98dc2016c126904a9ceb1b8473a90c304ee015c86c4ccf81f643f2860c1851f49331e8a384ab095212642528303198e19fc8604ceb9f9a383a845c2c71f4543067ce90c1088a11048458353052e33ac66786e100b642fc37d8e5f1fb21b8a85fc6e100b61d6c379855f0c7a3b7c6c990070666093412886ef1dea2e743718bd901f6322c5d1817a999f110437085c719ea0d947e086f30df6157c76f8e6d1eb6364c6678d790ddd33ae8608441088a3e7437986e100b6122437186e719d603ec66a817b217e057a860c5c71f3a1ba41b4836b06ca430437986e70df632542af8fcd0d322ebc3b686030d861b2c7c181b520d21b92845cf9d088a1104370805b1bee1bcc02d855f0c7a3bd437790c50dc5331e7ce84ab0952129418186f906d21ba422284410dc2016c6638df719aa33ae37180fb1cd2026c5d0c32d1f45331e1af86fb06d20d3c1a3826704f2331c5d086e2998f1ba467a8cc709c2397c37286e71c1e33ac72c4e69804e39a43774ba180b603ec0bd8ba10dde422c7348cd508e2055a741c3351d053a1e19d86e69cd3438400e8e691d09451e8a386e2a29b320c6c35147a28e1ba422084451f3a453437950b78246047485b514d8cea1be4370805b1c961bc48a686ef004e3a1a8a6c55f1a96187c743914b803a4522743c33101352e8602d906317423a1a8a4ce691de13a5e1d08e96a28f19d41b486f89e871bec7a186ff0bc23ea28a2c61f1dbd406e80d8ede973f0b7c3784bd181462f445cf5097a12e1bca83ad0af20e9334e669891e9f2f334c48e4e9f9d3e3e5a66ec83f1082332c66e86e4a28705cc0b384aea283173414086f89f3b037c370844301d21ba2810c2c3204141b631f906ca1cf439c3705047a08e1b8a63acc751f393a5e74b86e0a1df03ec8774c0f8bd2303a824c4e120913aae75586e29fa33f443714bff97fe1b7a759ceb30de53d067a086e09bc700746f1513ba2761b8289ad1350dc142b602d90aca133016c84c513f804e1b8a819c03920654136260904c9df73bec37150d1a1a21b82805cddd2015436e86d86dea27b3a9474c4f638626323a86fc63d1f2944460c38332a23b299c534911d14c5378e87080271bc61bba733c63d0aba35fa693cffd1a3e349c73386e51352332c6e78f3f1e2a3b1c7968d29222228f44978a551a5e29ac4bf8a87132e34b479b90df1981314e37c863d1cd53d967b28c531ec536362ed8d8ca2770f6c89cc3a31efd44de07e86de9d63432c75886f0a26b10ec1ea8f7ea2671bc4898c4410b9217ea6bcc6e301f635e2897ccdf00b63c42896c5631a8e3bd2895c68106963f346ac51298dc210f47bf50e58b96439437051279d862c1a892cfcd1cc9448e37484d7224313847d950c78de2171c863511f8df236647ca4ead9d5a1b8a86cd0d90dc12f4604d8bd10145440e37281672205409e81386e4a15b337c02c90ad0959447653090d319613e766488c2718523e7288dcab3198142de85b86e4a23334ec6608ab3222f3cec69c8bb514f9445639f847aa227327c6454ef39f9a3a626bfc6f10a2235fa667c59b07fa1b8466785031f824384371801d0dbe14a429386f31c5218741b286fb1d66193c3288439088e17d47798f95095633625cfcb9f1915444648a8917121640dc6924c2798ea309c648510f8df2172c7354f118dc211047884da79e96369c04e510d8dc237dc5ce82791cb1442e2e586009b7f172c3704f118b963dfa7f0cfe1150a34b455a8a811e762acc7888a7d1e722ac47898f0b160a2c1c5808dbf1d85442643988711c8a1b9a6d8c8731b6221c2760cec11679341e36f8d07001a2e52883c83f00e62102882cd271ccd440e7a58e12a14f079c853510183d21b7a660cab51e22343c66050ff8c7e1bca829c58d0b2a3232865d0cb20a61b7a7ddcf111e2633065828cc0977323dc83f88f49f5731547d14ee1803a3b82850c5cb088217ea81dd03b0dcd37fe3728f9d0eee3e62695ca4b0a3e292280dc2df20361bca7e9cb9d04d63962793c30305f23e52808c5650de5334637d84e10dc93a3616b8e8c97ef0f4c3704c139efe304c7134ba997522fda649c4890de53df60af8f7d02ad40f681e8c9297272e4c6689010a1032e4c6689080a02b33445c990149e272e4c7894c31986240f47934d97986240f46cb4dcda07a30c46e64ebd986240f475e4d239a463f4a762cd231d893cfe81e8f3e9a2f40f468b4e7fa07a39fa751d03d1d453afe81e8c311d7d34a66188d289dff40f477f4e9f9d3e34aa7fed03d1ff9) (ReplayFast.packedGroup 6 0x24dc7878987133e3ff468f9105120a24644998f0d1306266c7908f171e0a290447f8915125e34bc4bf89971e463c547968a3d21a63f5c7958f191fbe1b7c79f8ec71a4a3f9c79e90011e6232cc51c8a5714d62a1c64e911914ce294465a8eaf1e5231346cb519b94a246665339119a2f244628cbc04102b54656220850e9a6f400c69b4d399d3e462481d8eb122f2240c48c89331e1a260c4cd8dcf1a2e347c88288ff122a24bc697897f132e3cdc78e8f2d147a1b9c4e8902f1e623cfc6598ec71472349452b8fe714d63cf45438fff193a3ca465a8a6722332a0c88c4fdd8dce029470750cb9d3e3b147cb903b1d6245e449b8f0f130e267c7ea8f2b1e4a2434482891912663c344c1899b1e423c5c7828a411fbe34a448a892f1a5e25fc4cb8f231e2a3cb451e8a5b14de1b8c8658f31196628e452b8a6b150e32747ee8a51176a299c69c50cba076432a8c9c63f221d39e68848f3e9fbb3a7c7cb8ec522f23ac481d8fd7126e3c3c4c3899f1e563c947ee890d120a24644998f0d1306266c7908f171e0a290452c8a6f19c21b8c6948915125e34bc4bf89971e463c547968a3d14aa29ac5438d2d19822acc79d8a8314ce294451c8cb31e62432e79b9001134e3cf481b8d251fcd36a66d486ee9d8b1b9c7cb90511d893e5e74f890d1f2d3ac675886ef219639e43784ec5926e3b128c8cfa31b1243d28c7c5dd19ed46360148fa2a3170d9473e86c70df5355601e8d549d3f3a7c8c4c8b71f3a22d2605cd171a3e3484445902f1e7d3f968bc903b131e24bc69989831336373c78a8f2d147a405451c8cb31e623f9c79b8d311fc939e673c8c0b0dbd407680e8c8e990b321c6428e7aa30f03841378d84a30b2bcc6c68af4a30734cc8c0d051125d434e52d8a6f14e229848698a549b5716646d55055968241528bfc2dd1aa145f60ab815b17f63cd27c2c67d08ba3e127c4c5111f1145ee379855d0c7a3b7a880c5192201446e1d386f09a732a0453e8d3b1a72446a8bccaaf20222ab28bbcfcd175d45ce1639172a2eb156c3775173a2e21bca5cfc3a3173d45c62b186eea2df1b947a59026a08b092c13b9044a2db3e5463f8e6497d72fac0ab8be31bf145ae87a82f51b7545a6834850ea2cf187c37780270dc545965288f3b14da2a026ebc59b1bad458e244850e9737026c5cd809c9f931a047e44cfd8df243fc6735009a01233f28b0cf9d22bf157c2fd515d8dca06d47c1515b8b2e1bba8acc6e31caa3bea845c6e30042422a8abc01d0135455606d8d4298ef31dc7474d2787b6007436f4caf9f3a07347d94d2399aa010401e86e120d63c425fbccd500822fdc7bf4cd393523a7c4818cd3123224e47878987133e374478b8d231fae372c7828caf14823ff468f910511fe245449a8f0d1306266c6e78f151e5a28f452d8fdb1e7e3b1c6928f091a5e25fc4cb8f371e6232cc51c8a5714e2338469351538b8e39aa878c01d004e43c43774c2b804e027a8a0c6fb1f9e3c1c82a501ba12e406a6f4c4ad1bd21a0437c4db59b6a4504370515181ea05a40bd4f8f8b96398a63bccad20fd3ee672a8e8f1f352e8e83484a5214e19d437c8e21174541e624486f29c430da46f286f29747429c33a86f90dc612ac25484a5060603ec197835f06d23e8c37d8f57003a378c27086f10dce2e8c3724ccf99aa333a853d0a71c421b8c83484a5060603ec37c832d06be0da47d186fb1f66023472f817a9c43429c371906901f6388437785cb20f1388637182c7004e3e8a83cc59b0ea2398c3794b9197221b92667cdb5018a3dfa6a7c6e721e735440af4cc799b61b4437d50a78dc641a425584a50606429c66386f31bca380c1b48365039e37cc37c86fb221e03ec8a7867f0b96138472f8fcd0d9605ec3728e0f0c0202ec6bd905d1ec1331e83484ab095212941818cc721e6172c6da86f906d20d7c16f8fb30df6368468d8d4f0dca333c37350f38dc603ec76b815721e61b9a663c6f10b921b8c07d84ab09520c0c66386fb06be1d6c37c86f3066618f416182c7057a1bbc83c86df1c42378c6fc8cee998f1b8c07d90a7198e17243719069095612a42528fb306d21be4379863d0abe314c7aa8d931bc63e8a663c6e301f60c0c72f817b0b9241a403086df00b644ea853c6e320d212ac25484a506060d9c1b583630df21bec379867f1a7e3ecc373848909c2397c6a786e51fb2071466786f10ba6314c7e68e0f017637bc89d90ab00d61b7a667c6e301f643cc6678d53214e2e8a834d0690882331a5edce9917b63ee26a7c4e10dca0c4c1998beb20913df674d8c8ea1e71b8c07d82dd05b21c7c87c90211ceb323c1998bef1f492e8e37180fb1df22e8c16e82d90e3e43e4647513f94c6434c5304ba38dbe1b8c07d8ef9199e35f40ab815d1aa23e8c3778cd51b36438485fc5191d09331e83486e906d21be4379843d1f3a2ebc7e6910f212e18fc37386e301f63e0c0ce815ca28f3f347355069a0d20c0c8a38cc70dc21bc47ce90bf0dd2111402086e100b6434437486f3212e37dc132827717a22e8c89f8e749747016c24486e305ba03ec0bd8ba321e63df285fc303094a12ac8a38cc7217e1be483490970cfa19fc37086f109320d9437d8d4f00b631da6a7c303198e42fc83486e10de2353c7ce85031f061b840a9805b1f1d353e7ce85031f06425c37c83650df6))) (q (q (ReplayFast.packedGroup 6 0x1bbc374836b06ca1bec606901521263e0a606c6e319be0f4436f9157003a0cb40518ddb1f4606240828c0ca02b158c37d8d71202a3642902c6f3240a0d941b586fb24123b347238c4b240d48263798cdf23c61b8c86286ef0ac61bec27086f91f92313c33a8ba121921b7c1e88d7123fa364475c86991b0d481e3798cdf23c61b8c86286ef0ac61be431f914f23f72e8486486df07a23642902c6f9240a19d48fd520599be1be43798ecd0c7e391c6c78ce71b6a1bc40208df69d9b1bcc8f186e319be2e8436f87650dce1be48648f9522da425c31e86391f22351c37884b501fe465c2468ecd1aa147ee8fd86fb0eb61be47e48cdf23c61b8c86286ef0de61b9c5d086df07b6480c90084890c7e47a46ae8332a40743143778563240247a404d8333025e0af41618d471aa23bd40af52018ac643445ce91ff8de218f477a4c4d94c21bbc42c890d0dc6332c81b8c4ca3f7313c7e486f319be478c37190c50dde47dc270841319ea2e8436f83d123f60d641b191fd9ae2431437785630df243246c88603229e375c6a3809b025e0cca5d0c6e322ae007407e8ba0a3f7158c37c91fb1ae2197477a901523fa0a5c6fb50159b321aac80a51fd8ac61be46c891fb0cba453a8fdc6fb23f335c48f65063a0c601c485151f78dd213842688fb29bab37543a08de69b6f02246db51f59ae2366466d5005862a40128f9c6e30036046c6ed51f19e6a3e92756c4131d5947be1e886de9823394470981710dcd303637286e3181a304476e8dff0cfa31da8f6c6fb1c9a3ea434c8687191947ae62b8c8ca10b36d4138860298ab337c62a8c9f079e421262ad1e319be463c209904b1dd236d47a58603014631546b84ead879e0f8420c8d7119b53e2637883d11f113b761e88edd1d5a1b7a5c7c6e30036027c5c78ddaa3d3091c1268e5897a3455c00e824d17a13eae3718ddd0eca3eaa8c7d18f0bf9479e7f48c9f230945967639164a3cb3a547d2503ba0763ca262ac3e318a945967948d25207740ec7ff5149a2ae452404d4f3b9e7646d28c3cec71a4946960108ce89b6707946d94c598c3e158c62c8694a27b44f437351e3a3c60da48f186f90dc64694378918707ae1b7c379803b07b20f2c66f80fd20121bbc2cc856306ca1bec6b891650bfa3e748644cbf997e1bba6a7cdb51edd38c68b98d82a2471ba42229122a35f46bc3794cf78eb236828e7d1cf0dd1350616c82dd188d478e37483d70dbe4694378803b07aa1da41e58cdf0dce478c2228d3f1a821bcc705902b0dc6051c80486ef0ac6166400e85fb19ee3db46da8ca503ca39647184d418dd2111469f84890de5478e37483d70dbe4694378803b0ed20f5466f826f1bee3e748f18d431a821bcc705902b05ba051c6a74d419a821bca8f1c3630df546968d286f2a3c31b9c77581711915477e5e48df0a3bb32cc8e191db94ae44628ecd1c51a6241447f35119996a29b488e8a87193a44628ebcd5102c147567288fb29e733ce48e051d39e5a46e28cdc6ef14c23abc8cd51d18b32156c30251cf888a34fa8cdca6b2335473637484451a7d472e37c85c71f29472669791c4a38f3cfc7634fd79966470a865c301131e432a669cd51227946264c78d171a3e441474f8919237e23fc48a89351a6a46ec4cf8ec51ba23c7c79286e713a240bc8288f171e7e3c1476391b71a4a3f7c7584f2f9e1234bc8e289971e6e3c7479691b91982470c6598f311e5e273c7ff905120773f9c79e4fe594f233026c1cd931dbd45ee8bd86eea34b46941b58d82a34b46943748e5107ae1b7c3b483d519be32bc67a848900722e74815819b0dcd393e59d8d12a057057c07e86e29b07360c8d2876907aa0f641e5902b0df6393c7f281bb0dcd3f9637484451f653ac67588fe4a2f345e481d91891d62334a88eceb1223944168c491049fc345e47f04b93a2f22e4a618d03b23123ac46184dcda312373275ed1891d793afe8c48ebe9dff462477f4ec7a3123b1a78cceb11e3132c67588cb09a2b45e468a4f03a07646247814d11a07646246884cb59d6232d26e1d03b2312370a7f1d1791fc53cce8c4903b1e653c967588f249b93462481d8dc89e7b40ec79e4ec59d8a40ec7eb4fd5a0763b147ea51c5a07625fa8e1ceb1147147068bc8ab09f2f3e5c49b4e9f9d3e24128dfcf97127146f681d8982a37740ec4c351b99d6228f28dbceb1148146d68bc8ab2a36745e455a51b19d3e240a8d7cb412281350607086e909123502815c55f19be45948158db51f3a37da8ccca6b14a22a1c8cc51ad8df2171c37c8fcd0c7a39aa8d5c2f50582077c16d81091b7540ae2af8be719f2163c8154d4fa246353c77c86e4a34306846784fd39fa637da8d2d1a51b6a46841ea8cdf1b060a846fb51a18796469467c858f0b8e468422283d920561bec1af86f8a35303f47d14ce59b2633928d3c5ff1c86319c64651a5a34a46826c2cd510dcd46961ec83cb234a0a8414b8d84a34b11142af85ff1c862f9c64686fb18ce0d7c8d1c6f90c7a454a8d0d1a10dd2171c1b486f8a3431ba41ec83cb06d6157c7c18f9d17ce43ea8b2cd7117ce0fec30150158d0e361a76ac0551da933068bc8a5b14ae29c45428d2d193a330480a8ab3227e45926e0ce551b81467e72a86e2a33b35a46464dc19b8233c26cbcb01213e4462626cec51d3e3e5c75891892076) (ReplayFast.packedGroup 6 0x319c6fe83d10dbe03f46a351ef981a036c3748c1d09a21b94251898f135213745af84a101ba281c06a80d91f3a2db46ac8f952396318c6da8c4b08321bc402091ef23e71b8c37391f31992480a8f9d1e323e624343719037236224648df88591996345c4468d1f220a23fc48a89351a6a46ec4cf8ec51ba23c7c7928a61127e3c348de899b1b9e3c6c78291b71fbe1bcc3778563160234f466f86e713a241446648f151ede3cb405391b921a6447c00e86df07a246146fe8d39231e1bec750903f20a9447e3718ddb1f4603fc72a51ef8de6303406d86e901ba307425086ef0ac6134424d8f9d0dc612247188faf23de447c36f80fd1f45447e7288f951ab2318c7e686ef07a2447c6fe8c890bfa11ec62b837f06fa3da28f7ce511f2a35646318fcd0dde00748f786df08f60f44644cc89186a37f42fe918f184a3fba8f7c6ef21c2007436f83d106fe447c6fe8f6918ae17f260ec6e3183a009c8f78c0d01b63e743798de51f661be412882c71afa376c7d58da919ba1b9a6d4d1cb0de21b9c0208da919922fc479a4faba3de303406d8f9d0de637943718fb30df23eac66e86e69f571bcc60680dd0ac61b8c06d8f9d0dd2379460e8d7d01fa1b7c1f191ef058e3eac76e80271f66394437c8d591f2a3bd48e58fcd18c61bc46688dfd0dce1bec2fe8cc90eb636346c08f8a983b47bc60680dd0de61bbc2b18c1d0de630347ce80dd01b647bc3778c590dc637947d986f9171e1b9c66ec63d0de2010431a86391992351c7c88ddd01fe3cd425a8cab192212343728e550626413262cc32f0b2e3eac76e8c58971f1bcc8f78c0d01ba1bbc37c8f9d01b637942b18d591dea3e5463191cb0de2334437d8b410eb634f47508c4b1b6a29845b68b5f1a1a1b9c44686e323c624fc06e8b0101b6281c06a80d910b2337c817905119923ff47b7920313a2347c05391e901523eac5c79105207e0ccc66e8edd1a263cfc64691851d8e329469590cb1cb133463718fb30d961b9c2fe8cc91bfa480c7d58edca3df30347ce91e301b63ecc37486f90dc6337c7e4867523de009c12882c71856376c199875b030e33428f7cc0d01b63e7437480dd0de637948aa86f90dc61bbc8f786b119b6398c6eb863d0de2010484b8675189e3f246a38e0b01e61b7c1e88d710df61d6c19990210dcd47be3798c0d01ba1bbc2b191ef083247ec88751ef8dce1be437991e3181a0374377856301b63e746f28ef50dc619d4255898f1f92216466f91ef0df61d6c8a983331bae47a42fd91fd9b6a38ea8a9c6f9189e0af416192031aa2332481586f10dbe171c8a983d1234d480e15e82c31b073cd487951ef940e1ba46f2893f20a23e5c78791bb133e3b14486888d205e3ff468f91051d3e24644998f0d237a266c7908f1f1e4a1be437785631dea298437186751f923ecc5808b6d213e138437289a913a2332c81b8dcf1e2e3c547828f2d236e46e47ef90d31a7248147358db51ede47a4836cb5f1a7a2d048a0875b0da60ccc80acd931f61481635586cb19b5303637c86f323c61b8c66f90c50dde3034250920506ca0dac37d85631742432436f8e6507a20f8c34c8d90a40b481420c86f90b8e1bc46da8cdf008237da902c6f319be478c37190c50dde158c60686e909a21b9425086f91cca3e5431e86f10082481437d836323f6405437351fb879e0f8420991a6a40b01048f18cdf0dce40541e783e108263b946b88d56981b303490286e50dc61be437991fb20da1b9a60ec3cf07c2106420991a71cc941b631e86f10082478c66f90150832104c6ec906ca3f730347ca84191b6a337c8e586f1008237da606d2050dca337c8f186e3218a1bbc37c86f3181a0d941b586fb1d5a47ec31e86f10082405437351fb86d60d9437d914f0de6337c8f186e3218a1bbc2b18c4f23f61be2606c6e90df2478c90286e319be431437786f30ac6303437d8363183a18f48f78ee51bae42828f7c6e90de2348c66f91e30dca40543734c1d981a1bec1b186f319be478c37190c50dde158c6278c1d079e106420991a7221d307637c8cdf23c61b8c86286ef0de6158c77a8c1d1b6a37da60ec6e3240a337c8f190c50dd230747288c0d0df60d8c37c86750eb61bcc3778563189e3f247358fcd23de34fc6c18e6d08720ccc61b8c831bae180c6338feea3df337c27c8ba123de469a60ec6f9183a337c8f186e30de619d460686fb0eb63f247ab92030dcd303637492050dca1b8c37c86f319be303431e86f11a4647f414c82971dca37da8fec6e90de618f43788d2319be478c37190c50dde3ab437390159bee09dc1328b9d23d242e2606c6f319be478c37190c50dde158c37c8ef5181a0a6414b8ee51bed30368a786f919be478c37190c50dde1bcc2b18ef5189e3ab45d086df07a236446da8df6983b1bcc66f91e30dc6431437785630dd21be490284890c7e379467a8413183a394460690151f92360c37c86750df61d6c1998dd71cda30dc1b18e6b0c063f346418c671fdf13bc6828fef09e1303667a8cdf23c6431437786f9202a39ac3638e28a02b36d42e38df700821bc2902c6f923c6337c9029015175e3f348648e64a02b4814374836b06ca1bec37191e30df21bcc66f8fc9094e313c33a90150d5230346b891fd175e38d47c15015a40a1ba41b286fb0df2453c62784a70de6337c8f186e3218a)) (q (ReplayFast.packedGroup 6 0x3cb48dc90d31a7242144c751498072382a62ec6e909ba34fa842c0fb1b29393637484dd19e9405e7999097181a1bcc80b8f9d01b603747d786e9091219743328ba106be1b7c37d83d107c62f9c6b88db50d6a39347a78cf6a02f30347998d3d0de6478c3718cdf06d20d9c1af90c50eb22d0437d86ef1d5a392c378863d16de352c5af9141202e1b7c01c8df7173a099c5e8501799be1bec8f186e3218a1bbc7568e4b0de218f42b18b01212e0f441f185111ae2405c301908519f233dc7a78d871c9a317432c8f86a02f1bec1e88cdf1c961bc43218a8d111a427c8f186e3218a29843778a070dd221644868dd71bfa026c80b914919ea128c26886e51352332c81b9188a293425c32e8d691d720ccc373812f21f9352e86286ef0ac60cc46a5861f22913cce6068f3306d21ba2799cc0d19be478c79986e31b3243143718027183a137426886e50eb20944163903e974300e45d94d999ca2478c3718f33004e303466f835f04a20b1c37d8c2b09c21b943738ddb02fa447c876c33921d93cce6068f3306d21ba25d9c6e301fa00748d48beb19dd46a6371801d235130767ce80db1f653cce37986ef0ac63ccc60691e30dc6337c1b4836706be1bec7568c1d0662137430f85971f663e7472591490de1307660e86ef181a0d9c1af86fb1d5a1d6437191e306d21bcc2b18f331766337c6cc86e523ee3e747258ba10de21b7c8038d93065a0af4161809b229204bc2c58f8919aa43cc373500787a21bec1f18d711f3a1b9475691e319be401c37386f11f3a1bec2b18cdf221a335483e8db50bea33e47ba868723d23ea432f91489b3330743778c0d06ce0d7c37d8ead0eb21bcc2b18f3323c61b8c66f8d991c962e8437886df07a247bc6c9832d2292162c6fe8f89194e335485c82791bed47be37786e723c61b8c80286fb19be3ab472586f107a20f8c75a8d710a22158c88691ef19aa0ccc81f907d1d7217d47d4865f1de13ad62b18eb49b3330341af86fb06ce0da437986ef1e662ecc3718f9d1f6647dc25189a9131e366415e82c318c235443734c618ac63a4c378902b0dbe0f441f18eb597ce463c2c58cf89b331bbc1b3835f0df63ab48f186f31a7a216466f8369140e24fc48686e3206e46c448c91bf1e1e46ec4468ccb1a2e347c88288ff122a24d478691bd13423f546e88f1f1e4a29844cd8dcf1e363c148db8fdf16be0d7c37d909f06ce2c045a087590dde158c37389d120a23c5479691b921a634e48a08b6f06a20d4c77a815702b63dbc07f91e91d36354260ec6ef181a0d9c1af86fb1d5a2c041b48a0716821d6437191e30de6158c7998bb3127e34f466f8e311dbe39b467a8faf0c3e194425184d11f3a10e42238b5f200e263c372888d0df6427c37785630dce27448179051221a3bd401c8b6f189a4502799c6f30dde158c7288bb3127e298460691e310b22434371836906ce0d7c50386fb09c23ab437289a90dce27444468ccb206e40bc8288c0b23623cfc7cb910512323b1c78788ff126634948dd89151e1a3c247f38fd5237a34bc79e8dcb134247144cc8f251ba226747918f371e2e3c547988f051e5a32cc8db91b923863f7c79984f9183a36642cb8eb50da217f26ccc35f0df61d6437191e306ce1bcc377856314c2337c6cc801d0dbe0f441f18be7231e37f46eb85b90b6e31845b78a8f14f242048364c1d89f21b9c2b18d93057a0b0c7d88d510da2336c2fe858b1d261bc467c83d10dbe40ae01c902a9b331b9c81f911f23d20ce40a08fb69e6730341b48a0713a224fc3739051121a1b8c81b91b1123224cc78691bd23c6332c42c8c0b220a23fc48a86ef06ce0d7c37d8ead111a40bc79f8ec71a4a3c2469791c5133a3f9c79e89991e463c5479691b91e6e3cc465991c314ae3e5c78791bb1342374478b8f05236e434c7ea8dcb1e4a29847ef909f16022d043ac86f30ac634f466f8e311c523b7c323864b0da2187c30e8b5f200a32448f7903f003a1b7c86d83d11e663664794910d22323bd460e4bb38dde1bcc60684890ac60d9c1af86fb1d5a2ecc8f186e319be0da43ac8e311c523b7c67a8faf0c8e192c327861f0c3a126c2688f9d0872111c8038c910dca392c3788c55207e455c87090f10dbe36d486b8c2d1ef131566eb824d18aa1b9a5d9c6f3091230341af86fb09c21b944d48c0d0dce1b8c81b91e319961bbc379856306ce0d7c37d8ead121a337c1b487591c6238a476f8a070da2187c80291ef066640fc00e86df07a2366488680a102a2061c7d24d998dde158c76f861f1c521b44756888d213e2c0453091e310b23e748aa8cdb0bfa128c2c58dfd19f236646308a8f16de29e48c4906ca07f44446ed51ef9bae09346ab8f9d18a94446888809e983b2dbc8a04c0d8de6478c3718cdf0df2303406d80d901aa1ba460e84d10dca47bc0138251013e01e4038903f0c7a1bc469190c3176540fe60e91e3181a036c37491ef04a2337c3718027013e134437284a101aa03647ca91cb1b6a1bc40208bb38dc60b1c5d94e1985ba0b6472a4bb38de201dc37180271bb6447c08b82d920e62ecc0ea82211c32081437e51ef981a036c5038c1d0946263c37484d10dca1bcc37c91ef0c7e26a406e863d0de2348c37784dd16be128406a80d91f3a2db481f8e651b6a312c20c85b923e540fe37980dd1f3a1b8c3578cdb1cc6) (ReplayFast.packedGroup 6 0xc40af8b971edd46be8d78d3ca283450469e4ea19d4234f27e7cfcf1a793b7e379856109163b7a882c26f008203426bfc6f10ba635fa8dec933237d46ee47f8e9e9c47388c37951b9a32e1bc284dc29b22bd441e41f8841220e426a8dbcfa90be639b28d9cfcb1c0d408e00e90229fc33f8488eccb522393d4637786191ea1470e6498e309e1f11047d74d359f3a110469b809a9e1742ec8544fcb84a63f2a859cb9d216637da7f1cd0f1e72449e8938fe29a2b34547854fe39fc63c2a8dfd1bf1a693e5e7cb8f0e9a4b46fc7874e9f9d3e246a694ce9f123146c68d889189d8f3b1c6944eff9dfe3492781cf03238534ee69d91b2997332e48db4cb7996e46e269acd3523753c3e78791ba9a6734cc8de4f0d9e1a46f2690cd21220942c685886e4a40348043704c1198221b928b5cbdf22d5436612390d899e733cc3715175849e45d27acc3a11eb140ae244902aa2d312948b44c0f8bde303a6eacdd50dc93cce79986e899ef33dc37c4f858c723e128c9d1930df1411602e9044995f39446574e4b9c961b8267dcfc919f5437e37c85d321bd347e4e88f971e1e46ec4cf86e7205e3ff468f91051d3e23fc48d89331e1a46f44cd8f211e2e3c148db8915125e34bc8e289971e463c5479691b914b629bc79b8f311966470c52b8a6b150e445c7628f2b1e4a3f7c6708d391a222f548c251998b3235f437750e98dde298c87491989c7f0d0c7c64f9994de434c5314d319a624712871ce310dc5300e37885c71d9617fc7378c8d0bc6178460190e29da7316c6348ed31f31453637d8683229a2fb26b3c6fb07ce39cc6b88d669c7b3a743784d2d9a5a46ca755cf05236d331615e8cc4a3231bbc163833297ab2f5436f51458de6158c8a24d899b12464487a8eaa99e7040c8455155a0fe3e928d0c599087a3e3a5fec4d717f942a63728e552152323a8cfc0a91be92ed67e68fb69d473f347754bfd89c2143a73fce7f17fa3a8a661ccc30dfd43ae03c90ea9b4f1bbc2b18fbca0c72efc013906300a2369a64ec05d1e9542962c990a499c3338464e8bb515093d6666a83a71eb21bc2851c72d22212efe5de8bbf00ba428a6e0c6e51d323bac5fa8dc0a307171c2af8fbc9ddb1bcc6f68e289d5b138475686e4a2071ba422284db1bc941263738e5f1ca21b94190830105fe412470991031caa0d0c7764da58dd213446d24cc586220cca756c313023a41227c3c6f30ac63e1a7b6ce5119163a1c775501987d240627ddc4590cea12b26f0c5b70b82323277bcef719423782852c5c321493d467a886ee98bf317c73851c183aa1bba8dac55f234d34de12891e924021bba81ccf971e1e46ec4cf8ec51ba23c7c79291b11ffa347c88288ff123624cc78691bd1336373c78a8f2d2372296c7ed8915125e34bc8e289971e6e3cc465991c314ae330453891191e523ffc79e8fe71a4a3b1c79f883f10820fc41f99038a2cb3cfc8b250099f9a0d246ac4bbb97764022681cf71209545d66eb825122ea180a7f8cff11a05370e7cb8f0f237646c47fe8d1f220a23fc48d89331e1a46f44d088591cfe3b1c6928917125e34bc8e2899d1e423c5c78291b71fce3cf44cc8f231e2a3cb48dc8cc1238632cc7988f371b86332c4d351179a5a34ec5da8a80a2f3292c8bc4d11a36630c46888a691506445c69b91b523823eea8afc5c722bd402612390b89817163c8204eb59c323e7a799ccf50ed63eba7b3c5991cc52ede3788a8f176e330274aca7914ee42ec10481fd1d293e1e30c8d7498f7347c8824f518ac63d4463d8f870ebe3d9a8e5c6f90c7a472a80bce5f0df5431e3788645218d42c637381c31c1e3f7405490b09dd33ba4851516fa11a45ba606c75d1b41408e36f802721c2459c81186eea38f471c6924f099e123e7460683690dd2405c1af86fb0dce138437283670eb21b8c8f18f330de6337c75a86f104f6010460586df003a03f48048f6d0dde07947568e3b015247a46624c0b8de63034799836906ce1d641af86fb202e1ba427086e50dce3c247ce8eb50de2010413d8a8f121a1b8c81b91e319962164605910511fe2454828892f01aa036450389d1135246c448c91bf126a34d48dd9183237a26846e88f171e0a46dc7ea8f2b1e4a40bc79f909f1ca22c045a090971a7a337c1ed83d107c6223471d8d711d8e029c8f48d251fce34c48e2899d1b9e3c5479691b914b63f6c8cf8b5f23424554251898f132e3cdc7988cb3238633cc35a8b6f1b4245040d28cc114f229dc0fe8e3d1c7e0c8c6db8dda99e71b8c2ff8cdb22e61bbc013903ea34309ec84b84890cca465c5f381a70d6a33da8cfc0410dca0da4374832709ba38847778e93199203fc8cf91a09d6b1ba437191e3212e337c321877f1d6a1b7c00e803901fa45240ac8cf318ba2eb40a090f5207e375c8f485fb1c0e10647b74eb58dc6337c1e883e31ae23ad48c78be71aae1bbc67c8027058e163481f4f09981a0da4374901706be1bec27089a90dca0d9c37191e31e6634f43798cdf218a1bbc756890d0dc640dc66588590dce302c88288ff122a40bc79f888d1d8e34947848369140e27448d88919237e24d469a91bb1faa460c8de89a11e563c946e88f171e0a46dc8628a611fbe1bbc1b3835f0df6427c5808b410eb241447258fe70de234c431e86431a9647145b7893f16be26748a08dcf1e2a))))) (q (q (q (ReplayFast.packedGroup 6 0x37a422c86e30dbe470c8d44de99bd233e437284d11f763c2424481d106ca0da486486fb1c8e138433e867f22d212dc900c48d1ac7123c8fc4de999f21b942688fbb0c7e122469f8d431b4a432437d835f1c8e3d348348de899f333e47dd8f090c7e12243738e531ac648040e8836506d243241b586fb1cd6391c8a38e99222a05340a591cd1bee11048ca83a1240a3ef465f86dea39b1b9c31f8cf90912358c7848e53240207448e680a51f7643241b48e6b06ca1bec1b58d3522c6460c27086f121d6430a69accf91e1248043738e531f76074486484891ac618fc8e680a9014a111469a8bbb218643c4371520199f212243738d631e12394c7dd863f220634fc6a18441219248048e69147014202a482c8e9900f242e40a4814d0282052c87190b3221a37dc7a68bc3066636ec7b14cf99f7633e437184db0c7e12240e8836506d243241b58501218a1bec6d38e6a99f31b9c31f86e32386137467c84f71ede1bec3ad836306be32cc6738fc906663f2c1288f8f0ddd32ce7b786fb06c61b9c67c84f71f7632cc7e58d4e99673dbc37d835f0eb61b9c67c8e510c7e1b8c8e184d109ba3c24659833301b23f24895919b2286363c8588e991c1e384c5de813b029a052c5cc4f6f8dce33e427b8e510c7e1b8c8e18f0909123dbc2e591471f6e0e848d486de9f6f1b9c88a842901563eda7b7cfbb0dce33e482484f71ede3f2c1278d4f84a247a48af86ef0de2398c0208d4ea0931b8c268904902ce3f627b7c4db0dce32cc06e8cf909ee3944503863f0dc6470c26884dd1f7612247b78e571f920ccc6f386ef19b61b447144de78dc6136c0138d111855395e8a386e71e12450c35f8e0f0d8e02a472b8de70de13dbe446909f0dce2d7c31f8db50b8e1bc40208f6f0152379c7e4867d1d3640141998e59208a3dc43778a6103c646f43598b6ca37b1b9c3ad8a8f0de203745808859199640bc79f86e3206e461c4868d171a4223fc48a9051135246f40b78c8f217646248d751bd951e1bc44e889a90dc640dc48691b1237a24cc4978d331342374478b8eab1faa372c78c8fe71a6226746e78f1523a6296c7ed89a91dda46bc6508f0b1d61379e3738f09201212bc8a19059227a43ac0a4814123c23be464782fd03c6366a659c6e309b63eec784863f013643148648bd9196533e637184db1f763c2431f84891e1e3ebc7ce8d35218a43245ec8d371967438487886ef0dbe0284809807900e2430c6fb51cd9a92451c7074fbb80b21b7c31f84890dce3eec37291cd0b960e8405d91151966451e1a491469f77016436f805b0e5a3c2426890ad096e3eec33e867f091a123c6f4836519f21bea8fccded23f137a63738f0909a237a431f84891b4a480437d875b0dc6470c19951cd8dce016436f805b00a23c2431f8489239a1bec0e1835f06ca379c7518db501723d347238e6b1f923f347db9115074e1b8c37891c3200a430a6f3c4d119ea130425b51cd8dce1cb48e692011bcd47360e791cd1d4613848db51cd86d2073c37391cd1e1218fc2448db5017239ac7e68e0f1f6e394c0a485011afa369a8dbc36500b63c2431f848909a242b425b850f0cfa130c2468ded236d379e37391cd1e1218fc2448da51bce39447518db506a602e47238e6b1f9a383c7db8e53029213dc6be92050ddd3a8e373805b00ba1cb4784863f09123a8c752914319ae3f243718bb52386401472c4de7a2061b9c02e80510e5a3c2431f84891c9a1b8c8e18de722863f2480283331cb205fc6a48bb51bb6430c8784de78c7e1b8c8e180511bce36d41a980b91c8e39ac7e48fcd200a0ccc70790c3030a43c46ed4de78dc61b9c02c86df00ba1cb431f84891d462ed40548e5903363d2c8318315013a379c37781291d6a431a5dac63f0dc6470c6a48e3b008205448788fa2a39b0d9c1b580590dbe18fc24491cd074202ec7879193222a39445da51cd8dce18fc8e686e32386134437284dd05321cb47848eb722863f2480283331b3205fc0a88fa49d6f18fc8e686e32386134437284dd06ce0dac02e84891d6e3ebc2fb8e471cd63f247e690050dce037472c8d9902963e3275bc3630df6394406e848906d6369431f90eb1d6e2f6a751d0eb17b547368e6848906d60d8c37d8da50dca03741b387511e1218fc69f8cf51ca21b9c72990eb1d462f6c04d90e11de6412c81983011bd13bce20b84151cd64454779503381ba3c246cc90331a0543ae87586e497b7016436f805d0dce37d472c8bdb222a052c8484eb79d6e02e46754ea39d6e09ac75151cd8912136c1b591cc97a33d9c3774bd9807201645ce8df717b22f426cccd991bea3f4a6ccc261210b02a47bb52018c7e0944377859b049e093412391e9220a48042b1805100b23bd487390c70dbd35b66b686e49a9700a46ed4beb97d633ba67ccd7109c237b48f64cd98dbe149c295861919223b8c2578c2f19b1463e02082d902ad2eb6378804101522e6409d91969b6f007c6744d1189a2376c0c386e4a22f37747d14cb39f6e1d047c651c58d324712796c4410c0947168528c8d1dc6324424984aea20b158c85050d1a1a244142b190a09a5f3a943735053891e414a782c0270135466e6da83551f2947968f286e29d6f09bc378863d1d6d40b637790d319c2298452b8cc114d640b4543919aa2f7364c163917a9a7b344c6868ea0972f) (q (ReplayFast.packedGroup 6 0x35f43778563225a351c5d0815f02ae402436f835117ea426c8e58f950de216e437382dd1d4a04f48bf920321523e948fb848f17522fbc6fe8f8b1b1a17f26e0cdc100b6370486286e31f2244f407d8cbf219205ec7ca836906be405c7d9513d9e4e05e48644dc19bd21b8c65f8f09096612b46ee8d47201237041b481cf23963e5437890c90dce44f48c7805d1d4a45fc09e90e517ba123c8544dc1997e37a486286e31e1212b46ee8d47201212cc7d98e511afa1bbc896815706a2472c7ca86f121920b7402e86e71d4a43942478dc09a9b2fac7d150c5888a110465f86e3218a1bbc6a680fb00b62eec7c8912d1a8a3e526a6ccbf088a1b8c86286ef1bd21b9c7848441096612b47528ddd1a8e44b40ab835123963e5437890c91a923a648738d4d21ca123c8754d9b83ae366a6a2c3531bed43168628d451af9426e1f190a4997f37a47e486750dce32fc7ce909b008233240e88fb30dc62e7490191fd1d361b9427086fb0eb60cca8fec6e72136010465f8f9d05423f2c12891e90dde398c88291fca13732fc6578f9d1bd219d433f867d1f921bc431e85c721363c240e882a1228e34fc371848709162e8475d86ef058e009c6be83331bb62fbc6694ebb8de2157c2e3863d0dbe39bc37191471e1237a477a907d073a321c75d8e5ca1373e747e5909a997f37a437386750cfe19f47e486e31e1232fc69b804119922e7490190151dc23a6c19986df0dca1d6c5f786fb09c23e9407d8d351e02358a80ac0411f960a64128824d048e1bbc88290e69a6f37a43718d37197e3c24373867f0cfa1bc431e855f0b8e369c8a38ee1202a1bec85984870916300c16382bd05861bbc6a88ef52056057c72e8cd306d64752601c6751a6e1bc480a86fb2166122c2438cbf0dc6369c77086e70cfe19f47e48c030dde35e471f4c038de21b7c2e3855f0c7a3c246bf8ef520fa300c75d8e5c98070dac6cc91f7200a1b9272ec6f10dbe171c83e839d1c8617fc72e8c030bc632b437f4ebb8abe18f422b900b183e0d4434b91a2a16742cc69f50158b8e18f48a38d371b4e157c6f486e30cea3c243738fc906ca1d6c7d983331ca20b1c15e82c319a61bbc77a90f29a6f1b8c33a8de90dce3f242208d37202a010474c90e7198a2e7274cc05d04ee37da80acd3720d21b8c33a8cbf1f92405471fc027058e3c243739117096e3a9471f4cad8726409280acde91f9219d437386e3197e34dc378863d0b8e451c2af8ee10dbe39bc3778ef520fa0e746439069088e10e4784867d202a364c718902b19da121c25b86ff072632b280acfc90cea1b8c65f8d370de218f46f485c7228e157c77086df1cde1bbc77a907d073a321c80a90691e1219f41998eb91d3213846428c1f1e03123422b84b69d333f2433a86e3197e34dc378863d1bd21b9c2e391470abe3b8436f8e6f0dde3bd483e839d190e40547e7909f1e0e2984546893f20a23e5c834898f133e40bc7fe8441111a31ec223843910b23c244e88b5f0cfe19f437289a9206e332c8028e9b1ba246ec47f8f3f1b323c5c499918716023c3448b899b125e373c8e48f15132e32e479b8f31196e434c74c84870a0624347578a071a3e3f9c52a8fd71e7a29ac5288fff150e299c7948d2d150632c479d90031a1e3ce45828ec316063b0465d8f011d762d0465e4e9993a224fc37390511ffa31ec8dd89331e1a266c6e78f1511fe3cfc8c38917125e47244cb8f371e6232dc5308f971faa267c7958dd11e2e3c6465c8fdf0dde18f474c8cd302ae0d445a08e291d662db48a0890d0ca2436c781902ca02b157c1af875b23460ccc3649014990f157c37386fb06be1d6c8d1833318d6321c6c982bd1a0a3ec45f286a5240630ec5f990f69a6f1104373824d048e34dc02090e69a6f1b9c8f48d4905323f2c12886ef0ac6180c12384411a6e37d465380590dbe02340438325065a41a422384391e1219fc378863d0a22451c77a907d1cde38ec1ce8c3906a62f5c8d18c8719fe3fe43538d050d9a364487186c3222e1bbc2b184b717fe3a942478f431c26121c74c4cbf8dc637a437386750cfe19f47e48cbf0082332490190d106663ae43ad86fb173a3a6c37284e11ace48047534b9d808233245ce50d19f9609448f4809121a21bba65fcde90dc6111478486750cfe3f24378863d0b8e451c6d38cbf090e122c5d086df1b561bec8e886ef058e35f401383331bb646445f786e519a6073c89151919d36445466951d18de216648e8839520fa17642f185e108020e7480c86fe9b570d8c3ad8dab232132fe2228cbf239e1bea6d3cfcb0532457a5e1c48f1a69334e37380ff19a634d28e7d1cf21670dac1b49182973b3cd48bf50e7a1ce39640288b9ca1c718f42af85c7192a1b2c30151838c7a460c64a50f18eb60cca5ddc05b219134d66ee80fb096d32fe1b291cea32b055c16d8df8a39b37d485c508b8dc603f4845502b9bba364c15e902a985f0ccc0c58fa4a1834304199502b85863544815815f0dbe010422b86f11bda3a2a656d203195a33246175115866606146ed4c2f985e1bc271fc6e7058e35f45df8027066603fc0798ddb17362fbc6a88c8f015238fa74cce51039e33d28bfc04102be45fc0ab4c2f8aba40946178c1ea2d312b425c805b01f633340bd4fbba1ea401267cc4dd0dc6136c16380270666344404e4de98c7e) (ReplayFast.packedGroup 6 0x354488f8e5506263a6c861c08b1ba92e9684d86e31bd213443728ba50dde009c8518ddb1f9204748e586f1173a1b9a5d2d09b0dc637a426886e5174a009c8518ddb1f9204748e586f1173a1b9a5d2cde923fe426c37184d10dca13743738ba523961bc45ce8cc9023a0c4c88f8dd500460224042808b00e201e4864833321863e54068909717592e9684d84d11352263c6f4893f121a1b8c372903723623d4407f80fd0dbe3e145d289331e1a266c6e789d11e2a136c42c8ccb1a2e1b9c8178f3f1a4223fc48a892f2392265c79b8f31196e34944cf8dd11e3632e453091ff0ac6325c5b684dd16be3f248028da71cf2479c8ca8e9b1e6a2e746a886f1235e056c5f98a770c7a2a348d88d25133e3f546e88f1f12663c344cd8dcf1e363c647ef902f0dbe39ac34b8d7f183e223486d8f031726366606e8d98a3cf36d42e385cb1c761bc48f48e9b173939e61868e79066636d42e591e91c75369e33f8fc92136243437184d10dca40dc26d88591996345c373902f1e7e348447f891514c237a449f91b11a4a263c4cf8fd51352374478f8ba512663c344cd8dcf1e363c644e88f1519723f7c6d391ff8ac601048ff51959f96465273cc30d06c60ccc7e585fa9b4f426c26886e509b6137480289a91bd224fc48686e3206e46c4692898f133e37447a880ff01fa1b7c7c28ba512663c344cd8dcf1e3624bc8e489971e6e3c7465c8c9716da332c5af88590df63a841b2830d1dee0d8c6868a0706662d045808fcb1b4e09346898e63220a1bc45478e7923ce36d444691871e5e42ec846911f1bea024c6fb4c97a136325c02086f10c7a157c8e58ef51f9232bc3774c97a136325c3778de921361b8c7a884411f3a03fc26886e50dce347c8e586f11d32332418a80791caa375268fd09b0a02281c26889a91bd224fc48686e30dca40dc8d88d25131e267c6e884db10b2332c68b8441111a31ec47f8915126a3c344cd8dcf1e363aac7a880fd0dbe2e9449791c9132e3cdc78e91d321a6325c53089d11e623f5c52b8a6b150e1b9c8178f3f230e3f9c79e8fff1e5244745418d3b1f3a158c27e8b6d09ba2d7c7e4867f200a3a646cc86f1151a2c0431e85c723463cec68f8e6f18d6321c783909f1b22343c5ea8b051862400c79c8ec316063b0465d8d0d1f9e1b247364c879bd2426c7ce84410dc63d4464b86e709a21b9426e8fc9200a3a6437880fd0dbe171c31e907d073a158c73791470cfe14045038447087213f46ee898f190e3f2c5ec4c979f3a134437286e309b609440138caf20c6376c7e4811723961bc464b82651c3241ca7a8c6e31ea20b1c37782c3057a37a489690f30dcd2ffe6508deca32b093c7314f519afa37a47a8909b09a21b943778ef91f4a44b48ca4cc786ce0d7c6634f519afa3d42851c6e309b6009c6ed84dd04a2134437290a319f141ce0138bbf20e602727a8cf51213613443728de917fe472c378804121cd351e3258f8697ff1bbc84d84dd1f9219fc5ff8fcb0b160ccc75c875b0df6351c06e91f50df6426c24e84a109a21b943718de917423e8c89690e70dbe00a437890252346460c1b68371183230549028487091632647a14d47a13613743778bff1f963f2426886e509b637a46a350c19cda1b1c8874d47866640146a38fa5225a439c860818702fe1bc405085c700ba451c7754bffa13613443728de917fe03748af86f10082439a5ffd09b09a21b9426e8fc9200a37a42b18ba11a8e44b487386df0de235fc8af8d990dcd3d4684d86e309fa3d446a38e309ea33e7484d84db1e1213dc26e86e31ea23f2c2f78ee10dbe2ffc1af834d0df632bc19986ef1d72162c7c28fa91b0e191c32586ad23892ffe6be909b09b63e7426e86e31ea23f2c77085f9160217d46f48501140e13444d4890d0dca263c42c8ccb088222343778a610b262ffc6a38f9497ff2db481b8b5f127e3f2419986e70eb6414468f91ae9ea335f47a88f9d2136110427e84d10dca1374377856317fe0d9c1af834d0df6401486a86f100823a6437350d58c7a171c35f90d51cd92ffe7a88de92136134437291cb0de20104873cd4102ad3d467ce909b088213f426886e509ba3f2433e867f093a32bc8028f509d333a648734bd996da2d0484d84d1135237a449f890d0dc61b9481b84db10b2332c4468a610dde158c26e8bd90dbe40147848b5f0c7a171c2888ef51cda2ffc37390511b322c047ad86031a3e1bec7508c3d061a34341998d13202a2ce483e8655201d3d4637785632136136c3718bd90dbe37a478484d10dca3be46a38fa51f4644b48ca8f511bf200a40ab82dd1cda1bc42e391a30dce40942888e6f190631ac6cc8f6923d63242657cf9d04a233e26e0c75b0df547ae1bb91eb0c05426e6f4909b1b8232bc65f872d183a035406c86e301f63e446be86ef225a35340af81570126006c5fa8d590b2e45fc7d2900906a2472c7ca86f11b6a172c16e8e3b172e2ea46fc91e51d5a2fbc37d8f8b06661b9c14790dca2ff057c0ab8bf524061b9a6acd09b1bd237047ce86e301f635f4377912d02be055c5fa8d4d0036158c7c880d901aa307439680dd195e32fc8af91051cc617f43788db5216a0b745cb8d591f9a1b2c37d91e505261d6c7c582eb22fe1b9a8f2c6e323ca1bf409c90f4a13737046578f9d197e37a478481d1054212cc2568ddd0dc6))) (q (ReplayFast.packedGroup 6 0x192c3238ee3202645f26abc56309a21b941268d57232a024c64585dd223e327c6f08bfb237132be72a8f3519dd3cce74f909b0df21bcc1af86fb06ce3c2467a8faf1e6636946578f9d08821b9437186ef0ac6351c88186e71dc236d4133827b04f22e9c3788ce51c913b8684d86f919ee3d3c19d8cb91dc2327436f90e108b247fc80982c3057a04bc8eb5103a1361be41af86fb0de63a7c7d78cf5195e1bbc6a385630dc6369437284411f3a3ccc1b38f090dce440c67b8db504ce09ec13c8ba70de239241239005062a32740968dd49c931b8c84d86f91bea392464591cd221a028c36f8c9f22ea335428885d91cd212747a45103a1361be4379835f1e123d3c1a3833b067232e47708c9d0dbe43846cc91ff8df6426c37c9005066637d48868e8123fe404a74fd09b0df23a7c88184f509f23882881d09b0df21d6474f8e5121361be41af86fb1b4a1b948818cf71fba099c13d827919161bc4672cce52009440e84d86f906be1bec6d286e50dce3a7c37991031e120d1c743900d0dc63ddc69f8df71f761cb46158f712236364c8e1917321ea38cc31d8bfea2371cb437186e50dce394481f90a321c2007404486ef0dbe3d8c28c845903c6446c7424c2b8dca1b9c728909b0df23d2c7208f631856027c87a80ff0dde438400e900522d61b7c72c851908b23d647424fbba1361be48318ee1193a1bbc36f90e108b23eec02e8f711d2e42fa7ddc6e71e9647347208fba9bef1b941928247049a3d2c6088c8a9eef1b947288f9d088213dc83186ef19723b8464e86df21c211648098e531eee37dc875919e997347a41238cb89d3f426c37c8e9f09c20d7c37d4e9fa1361be437287591d3e30cc27c84f51ca22d7c84d8b6f0df21b9c4e88f0906ce0d7c37991af0df6122c8a486e323e2099c13c83471c0e47847e59005198a334c87e51f18dc6139c84f8b0120a240bc49f8a0721361be467b8e87201a3664802911f1bea009c69086ef0ac647c40498e9b1e6a055c6ca80bf131e223462651f1a00a37d43718f7501423a6c199818723e13dd68f48c971ee934863718d99223e025404c909b19ee1b8c74d911f173a3cd401386f102ba1bbc2af81a70b3244c47ba4e9fa1361be474f84e106be1bea74fd09b0df21d6450389a913a224fc37390511f2e3f546e58f25205e3ff43728ccb16be426c5b786f91d3e136c27b88590dc6243479f90371a4246c447f8933122a3c3449789a1239237444ce8f171b9e3aac78a91d314b63f6c379836706be2c0437d91af213e139c2729049131e265c79b8f311fae295c53891191e523ffc79e8fe7230e223477f8cf704ce03048b84eff99961b9c81784db10b23cfc371903720a2243449f84f70de641244c78a0713a2426c37c835f0df6427c1b38b0116be2dbc8d791b112663c347fe8d2111fe245449791c9133a373c78a91d3132e3cdc7988fd714ae3e5c4d08dd11e2e3aac7ea8dcb1e4a296c7ed8a7122323ca47ff8f3d1fce461c4468eff09ca139c7848e511d0e40348b8872d01aa036405a80bf206a43d480290a30dde29842b18d47192e3a6c79a8c8f02b232a46dd81a30276341c759903f0036378c5db4eb38de6115c7718eb3190218dc53c8a8f1725341e84d86f90dbe341c0f58f6ca2e3418c8b890d2a093426c37c835f0df6016c82450d393a23e5c81b91b112663c344d08dd11e2e3aac7ea8dcb1e4a1b9c8178ffd1996216479f8d2111fe245449791c9133a373c78a91d314b63f6c83186ef21a63384530909f1602265c69c8f37111a3cc47eb8a57223229ac7948a871b2e3ffc5338f3d14a23f9c5258a491dfe148428e8c971dc2327436f8d0b1dfa43841ba8f6b0dfd325e7e58247049a444c6f54e9f8dce281c4d489d1127e41447cb8fd51b963c948178ffd0dca332c5af909b16de1be469f8445088221644468f3f18f63b1c74f89331e1a26846e88f171d561b8c4869037122a461c4978fe723923cf44ce89991b9e3cdc78a8f3123a63f5c52d8a571fb629c41b3835f16021bec8d7909f22323ca47ff898f00b603ec6ca4c9d8136327404e4cb99bea3dd265bce3b034e056a7a8c3131ea1366615e82c31b312eb61638dda9d7709c46da827b1c0a17fa8cec6fb091a123c6f6919c9b333cd46a94edfa0d212e26bfc6ef0492088c7c2c1d51be13a0e7a78e82a3ff191c7714f63a04e39047b151c7a38e3f9a6c2c3131b093f7637381711fb9426e84d86f2974b35c46fe85fc9b3b426c3794e9980823a628e5cddd01f612b2712c041183a3d5c74c4de99bd23e92724c01d1c9238947704de99d1e32a483f4f519e6a311a6e2c10302f53c6676289d11b961b9c8178ffd1e7e34846948d25133e374478b8f191d563f7c7638915126a3c344cd8dcf1e2a474c8698d38a09f413c6e2509ba136134437186e51ea2016c07d8de905f236543734de9a1361b8c6f48f5101f6129426886e523961bc402086e71b3a480c8734f518dc637a47a880f3174a0b1c15e90f50dde47fc7c282d717ca1b9a7c2cde9213613743718ba5058e1bbc8ff8f5101fa1b7c7c280f321ea04ac15e91731b261344372832d06460ca43738be51992375484b86f11afe01e471891cb1dbe121c27e867f1b323aea5d2d09b174a2eb4377875921452eb66f48ba521361b8c7a880ff09a21b9426e91ff0dce0d441a6815b0282) (q (ReplayFast.packedGroup 6 0x43ac25186e31c4e3c1407d817aa133471c7d78e5f00c205ec08186e29e473b2c7938f230de6426437d835f094a391a6e2cc2118de3fba6aec6f31cc635747e58332a133471c37084410de612247d790991cbe42bc3718dc50dbd3c8e79186e29b2b164c7314f239e4e1b9c25180fb1e463b2c3708441238e43ec7d78fa70dca39446ca8167094a019c8758f05224a4252791cecb0dc2110479386e301f63c8c7e586e709463dfc66a8c9b02ae057c87c814121ea3e941998bef1aa20b6c2528f94979b35f43774f238dc6388c76586e1088217ec8b98d790dde398c3794c9b99aa425c2378c9a9e0b39440338ed51d0e4252765d1c71d3d428684d90a10dc1471e1b586e3238e0b1c37782bd1b26140427f91731aba425c765909b1b7e3b9c7688cd517ca1b9a765c3690df12f9e731859317cd3fde136826319b6398c7fb8c8a9b3b33a47de51c7a38e1b8c26d84d10dca137428084ff06d207440e7836b06ca1be43798d9d0df636fc37091831dca1bc47b08ecb0dde2f4c0138f051e4602746ed8bcd223205f484a4ecb8df23c4466a8f610de6460c37886e11b7e1b8c2b18e631d9637f460d86e721fe439c6648ddd01f63cd42578fc91d3543fe37986f921fe3ef48c951c78a02094437783690df21bcc8ca8dbfa13636fa791cf2309a21b92791c251058e009c26e84db066607446498dda9ec73944743900d0dce3d2c7b14c978882325c19d86e6a26f0e8c89b51db9fae476a694cffd18f634a44998f0d11fe245449791c9133a373c79189a713323cf466591c6a30b311463691851fc940ee37389d120a240ea88ccfc906964492606cc0d0df144c62af9130a2670b7c7029132a1db43b437350e99a2e31ec69489331e1a266c6e78f1523a623fc48a892f2392265c79b8f311fae295c7cb899f1ba23c5c7558ec51e563c9452d8fdb1f32338487491192212459283cc36b20f234fa711ce2301f61b8a801cf3b20063ce4789909f224d324e0c3809c9c470d9c37c86f3094a437c3788e231c8e3e5484b8d2302ad388e84d85cb0dc12f8e84d8cd51e2140be4e88f30a2731b842e9913898a7314c37c4e678de2174c7334fe39ac2389a841c751066538f684b82d91c79314e2e98c529ebb1bc42e98f7e9e4f3c9c37950a587ba4292793c2f90df2426c37084411e4e1b8a84ad0950dcd3c9e7e482f921be1bc437c909b0dc23c9c84b863f19c63d7436f85cb07b63b5a793c2f90df2426c37085cb1e4d4276722909c9a772a0479d8d3b1b2e29f48418fe297732ee437290370dc53b662e88ed8a1bf1be484d90df0dc1476e7cc91da9e1f426c78786e0a1f73ebc3ba8d3e9f33296c7cc4bfd9e2230047b04d9f8876367c5fe90fa978f00f436f843b17ed4446199911102fe2f1c7074e9f9d3e40bc5f18d93212e426c37c8f0906be0b7c16b8e230de61bec3788c93090e122c2af86e317423ec416382bd0dbe192c323864f0dde3cd47718c47195e2fac3728cd51cee404c8fb8e39072610e480f4c479d3e426c37c835f0df640bc16b8d931c461bcc3718c9317421b7c84b82df0de2157c7d8864b0c8e3b8c16386ef1e12438480992030dcd40be373902f1ffa3a7c5af8a0721362dbc37c83670eb20d7c1a782db05be0b5c8288b010de61bec8d786f1151a427c62386e5134e13446d284e1224630747ab84870916122442c888d0dc6243449f8c7b210e3e5c69488ff12662454786892f134247246e8899d1b9e3c6c75589d12072263c02d80fb22a2436473a4c47a1361be474f82df0de20b5c16d834f0eb23c2437386e31caa376c7998c47066637740a791e91bc638ea799c6e305b60b5c7a8513385be44ca74fd09b0df21d6474f909b0df23c241af86f30df63ccc24486e30dce348437284d1224647dc60e8f571972441c19682bd21fa04bc5f280c30135441e84d86f91d3e3c241af86f31e661b9c37d8d210dca448c8fb84d1183a3d5c65c827904f6099c6da89a720a2452436f86e309122d7c5b791af06ce441c1998eb91736438401386ef1bea2f3c66280c3221b055c0ad81411e6937d637886e509a2426c37c8df5191644340508cd5202601cc83e8ddd08ba3e8431b9154a20f1bc42af9107111a448c42c91f7121a122449f909f1602281c84d86f904a2091c8ba86ef14c237d4645910d0bb2144464f8cd51f263d247a98c8120d231cc4c78bb91e3132e68a486df0dc6122437d909b0df233dc65b8f4f06760ce466a80411972366437883331d723a046c3865d0c96191c2f58ee320fa39a43778bbf17353486373909b0df21bcc79991490dbe1b8c2448e9f06be3c246908f9d183a428c67b80bd1c0e055c0ad8fcb01fe03cc0a08d5121ea3a6a851cf9d0dc6426c37c83391b32428a690c6e721361be43798f3322921b7c37184891d3e0d7c1b38f091a4236d413382792296091c8028c9d058e11145e8514ba1361be45d3827904f6099c6da914b09b613f48d991cca29737d4378855f0dc6426c37c8fb31eae11148869063239a028c66a86ef1f9641f4331914a9a431b8c37d909b0df233dc7a7833b06723664802911f1bea009c69086ef207e158c7ba84411971327685c91cd193a030c802812f02ad32be65786e2a1471cb484d86f91e9e134437284db0df6401485186ef207e024c6ab8337223d40fe37186fb06663a6c81f8e8121c2) (ReplayFast.packedGroup 6 0x245449a91bf133e3744828892f1a66266c6e78f1b1d563b1478f8f251e1e274478a91d314b63f6c7cc8ce109ca139c84f8ef7232a2f5437c8dbf0dc211045b68b5f0da61b44363910f232639948d190970c72196c49f8fc9094219fc3788a8f1bda46bc79685ff2392401474d8f7f1f4e2ff46918ca1053a0a5c15089971c5633e479b86ef14c240bc2c58fd714ae29ac5438d2d1c122a0c79d8d0f1a2a2c1c7618f3914fa29e485d908d18da323c64681e322253826533911d14a240ec7579187073e3cfc36f8e0922113bde1948f0f1b2613d45ea86f90dc645cc6ba8c371c6218d47288dbf1d961b8422084d11dee39947e686c71b8a1bec7d383631fd93bde5af8bd516da3c3c79186e30586364c27a86f922e635d471886391dee45ec54791c7140e13444d4898f121a1b9481b91b11d96222c26d88591996345c63d88ff122a24d48df899f1ba241444978d331336373c78d8eab1dce24fc8e489971e6e3c748e98f99058e2984370902f1fae295c5358a871a5a3b1478f8f251fbe33843788d23186e18d484b86ef232a36fc22084a10cfe3dfc7d38bfd1842461437d909f0da237b466d8ca1053a0a5c1508f7d1ee642ec0ff8a811e76343c68a8b071d863ce453e8a6714a23abc1cf86df003a387a8c2cc211f3230dc5478e511b7e11044d486d306c613bc58085ff214213cc8c28c3d1bfa3fd42028c191a0221c47948a791fc13bde5a091af1dee1b4c69e4f0fa38e13443728ecb17aa1be46df86e108823c3c85e830d0386409a8cacbd50df236fc76586e1088209448ca86eea04f1be437186e50dc2409c7bf90e719aa11c47e491191f2a425c0ab815b2016416407f8141228642a2813c6e309420f6c7ca86df212e11cc8d480fd21f9439e37186e51efe33542388bb30dbe44e43788cc92406439c88f833301fe022c81350bd97aa1be48e38f0f1b7e3b2c37084410dc6134437290bd1f9212847bf8cd508e22ecc36f91390de2332490190e7223e03fc07981291ea2430c7be50bd97aa1bec79184d10dca3b2c37c8dbf1f2a399434c8473212e36fc37084410dc642f43778f61049e42947bf82a11dc9429637084411b7e33548058bb30dbe0f6c6fd90a5095e1bcc60d85631bfa406e6b88f2ca17b1b8c37082c7004e422c88f86df02820f6c85e815a9ec31b8466d85dd1b723dfc66a900b17663d8485286de97ab1d645ea4f618dc2336c2ec8d710bba36e483084aea3eb1b842208dbf23ea177466d51f58dc211048fa83cf095e306c7b04d958b8a3652705c03d1c1538de0388e3697ab2f541af86fa97ab2f5476586e106ce1bcc220901b04a2375c37791311cc644143788db505be33da80dd01b1e660cca80dc6e70dc60b1c377836722e60af41618d931d961b8422086f317aa134437291c71aa2406c7d78489195e056c6638cd51b6a3b42657c6f309120af416186e105ae0b7c65792030de2349c66a8dd2998f1b84220815b1b4233546df8ed0a03713d480d8d75198e36d46df8da09e670d9c76586e108821bcc1af8bd51e461b8c26886e5206e243426d8859131e2d7c8e38a0706460c541898f331b6a0d3c1a98b6f235e44542b18ff719b62f9c76886f1151a3ffc1e78cd51bde44ec89b86e70dbe05646a88e0b235645e288ac4d10dca0c5437184db0dde009c6ed911522213cce26886e506260c8c5ea86e31e661bbc0138ddb02223a3484a8dbf19ed425626886e506461b8c79986ef004e376c0bf81111bce337c88a8313062a3b2c370844117aa3e9c74690ed212a3df479a90309e671344372831306463b2c370836708821bcc5ea86e3238e158c7998cf71b7e336c7688cd50dce44347ffc6f3091211e47d786d11c513ca679f91870dce41444e8903b1e5224fc7ff83a1172a37227fbcdb504ea3fda5eacecb0dc20d7c37d84410dc613443728bd501e603fc7208c97203a3df687a8f7ca03b0ce43734e418de61b8c5ea84d10dca158c3778027201a411a64bcecb0dc2093c64b4bd59d961b841b383450de62f5472086f11afa1bbc2b18c97203a1b7c1ed8e2719aa0e840ab4e418dc217242af8def1c8617fc2ec8db897ab35f45ea8b5f06be0d245b791af0de60d9c1a28f230dc613443729037121a136c42c898f1d961b848e38a070dde158c64b901d0de22a342e48ed119aa382c8bcd1791f5d407626d86e3003a1bcc1a2834709a21b948e3803d1c163ebc8068e870dce387c80e8bdf1c823d8c0418db2a03b43d474d901ca2f31b9c82889d106ce1bcc377856314c2427c58086e51996222c3708e6317ce3b4466384051c5235d443884790a4624fc8bc4bd5868a3b2c37086df07b62f548578f7f19aa055a5eacf231d961b8436f83db16be0d7c1a48b6f235e0d9c84f86f31602471c503898f121a1b8c26886e5206e46c444584db10b2332c68b8c7b11fe245449a91bf133e3b144d48dd11e3e3c942e285bb081e35f43778a610ac62e942028c1917aa1b9c4e888711c72373475e8ebf20a23c5c22c8d311b923aac49f899720023f7c81d8d291e3a3cc48e991da9e473b2c3708e2308823c8c6df85c50b76172437c86f106be1bcc37d909905be1b8c25180fb02ae335401e8e2721f635f437750fb8ac62e9460c849f1c71426676586e11e4e11047918dbf0df20d7c37d86f30912426436f83a1238e3ebc72f90fb1ca2)))) (q (q (ReplayFast.packedGroup 6 0x3d7e84d86e10b963d7a70ec6e71c3a3412748c0971d21421684286e09aab18fc6aa5121a2421ba271ec2d71c793a6674c86e09b13362437151639faa458a5fed09b17f93c4684d8f109d3f3a7c3744f0f89b23c3a63ecc7d184d421613390849ba3039c7724ced99da1bba6e5c6751b961b842e58dd106d23e52614c4ad185212ca6e8c6e71b961b846e891cb0dc618fc31e86f11aca3f5426a8f830dca3e7439d85cb1dae41946648d5b1e1a1bba8e5c63d0de218fc84b86e3219a1b7c6e88dcb0dc2472c5dc83690b963c44732912922ed374631f863d0de2425c6e586e107b61b7c86686e29e1b009c8234dcb9b9635943734dcba136036c7c14e6187ee0fe47d351e387aa478a867c6e10b9644a26aad0970c7a355437851e3a3c61b826aec6350c723242748c6ef01ca02547484e7b8cba39ea72dc5591cb536760148d931f453f8e24486f2a11316f436f8d8b21123f8a890c4d922413d06370845907423d0425b4de589be3c3a827d04f0dc9470e37c8dbf2136470c85786dea3871b8c00e86f923863c3c6df8f951f9239ac6f286ef04a241e4199875b0df61bcc2448d9c9bcb3c3c37c8dbf1f2a3f2484d86e10de612247018de50ac60dac8608dc11ab93f5626e8f0e9a4b19d486f4b9f973e2ee666a83a102ad40f61b491b186d61be40e78baf1f9a1b8437985cb111646c481e8c7b1cd62c0437c86390c6a2ee48dd88ff0dce1be47e686e1232624fc6928fd521261d0c31c8635219e2ee431e86f1212e172c37d909f16da073c504888b036a06740cf905113a2269c730815b10e224cc6e586df21b63c347928e7f1342461c6e889171e2e24bc75591c9133a373c78a91d314b63e647ed867507b62d7c76b9069235e263c4cb8f37121a3cc481d91dca3631b940da86e698a31bec2ee8c50a06f21cc82d88709aef1b842018d769e471bc4134822303aa38aa787c6e70de63c3c27a8e51238e281c79184d11352263c48686e30dca40dc8d88ecb1116136c42c8ccb1a2e31ec47f8915126a46fc4cf8dd120a224bc699899b1b9e3c6c7558bd50df236fc370844116da3b1478f8f2516be465477b8ca10df63a841868d0d06660d8c7e4911916822c047ca8e6522da391c86f9097127e1bc44e891c91a463c544cb91d31e6e296c8178fdb1fae328c6128af50bfe336c32d90e91c9d309654786fb0dca30946338fef1a0a301c6048c370d4a2cec7fa8d131a0229e46608af31fd20a4471b4ca39b7e44647e48e510dc211046518bc5179238b42ff90a11da2390c8d38c2518ce36e47f78d051f4e2ff46028c370d4a1a9c60d8ff31ff612bc7e285a11f0e3b8a650cef7232a3c3c8288bd50df236fc76586e108822db479186e309a21b9481b84db1996243442c89a9131e222c5af91c7140e427c4e88ca11f92399472386cf0d9624fc89f8b010bfe336c80886ef235e009c8ef90e8a27f471c5038ecb0dc2222c791898f09a226a426d8859121a1b9466586e3206e2f5437c8dbf19423f24723893f1a2e31ec47f891520a224bc8e489971e6e40bc7eb91b1126a34cc4cd8dcf1e1e274478a91d314ae44fc86f86f11a46399436586990d9e3e5484b9119237e267c6e88f1b1d563b1478f8f2514b63f6c7cc8ce11dee4654728844116da2d7c5f49109178a2f24715829f1dca40147d35109862a243437190372362222c42c8ccb1a2e31ec47f8915126a46fc4cf8dd120a224bc699899b1b9e3c6c75589d11e2a474c7cc91c9132e3cdc8178fd714ae44fc5438a8f0de23b1478f8f2514b63f6c67091091e7e461c81d911d1c6e322c8468d3b235d38de0b88e37213a383a5f4cbd50df23c8c3788d23151e36fc7e48e650d9e3e5484b8e5116da1b8c26886e5206e136c665890d10b226a44c78ecb11162d7c8e38a07053a0a5c1508e2b235e2fa45e48cfb06123fac85d8a85182234ec88e903b230e3cfc6d88f4b217238547e1513f94da29ac89f8a5098231b940388c10a17742ec8b750058dc60c5480286ef004e376c6bf817f1c8a383a802c5631e5a37f460d8405095e3774707817f1f4932866508f0f09ca139c77b919509ea41445ea86f91b7e3c8c37184db09a21b9476586e1066640148d18fcd0d2e1b2c6f382a119f23b9437785631c523cb46ba86390d52336400e8d111c29379e77b91951e1e39445ea86f91b7e3b2c37084410dc6134437285ff19b640442af86ef0de2009c6f38ddb1be2337c5e5817f03ae3e9c7228d851f69468e5ea8b6d16be4654199875b1d723c8c37184d10dca136c8e38a071352263c486903723623b2c44588591996345c63d88ff122a24d48df899f1ba224bc699899b1b9e3c6c7558ec51e3e3c944e88f1523a6296c7ed8f9919c21be46df86e10882464c73291a31ce224fc250867f151e35c48e48f7f1f4e2ff42028c19132e21c479b8f29205e3f5c52b911d196a29b45438d2d1b2e46ba696d1c7140e3c8c26889a9131e243437186e5206e46c4765888b09b621646658d1718f623fc48a8935237e267c6e8892f1a66266c6e78f1b1d563c548e98f990dc247244cb8f37205e3f5c52b8cb514da2a1c696911d15063b1478f8f2514b63f6c6708bd516da2d7c15091af19f21bbc5309003186232c45ca839f1d5d32868e38a071e4613444d4898f121a1b8c372903723623b2c44584db10b2332c68b8c7b11fe) (q (ReplayFast.packedGroup 6 0x166437787591e1e0b1c3728e9b1a36334c6be51319b961bcc6f283691b5e122c243843b1f66478c1af8f0f06ce1bec37291312266139c6af86f11c161b7c88f85fb1bd6171480c511f8dc645cc2b1911f0ddd37ae6e58e9f0bfa37ac2f08d770dfd447e3718e51004e346c88f8fa317c2334a80cc391203210027b2cdcb1d3e1b7c37783a3227614442ae8f652111346e37180271a36403482386e49ba3372c1278dd0a0d73a7c6e58be51aa63354388906b1efd2fee6e58e9f0b92157c7684f0f9b963c3c1b4835f0df611042708fb29d2711046e54bdf9e4e05ea692cd250df1371e3718cef1bb60af479a4c439b96310c6228dc6a19b372c5cf8f109dbf3a7c4454dcb8dc23a7e37386e31d3e372c76f90cd0df22f7c3788e9304f60b7c67b8bfb00823f4472a8eef1bba42d47848cd7064e0da43748fd5196e41347ab4bdf97be433437c83691d3e1ba437986e30abe456c1988dcb06ce36d45d3906722c202725efce9f0de61b8c2af915b0dce0cbc6e58bdf223d3a7e86686f906d23a7a5efd0cd0df20b5c19c8cf69dbf3b7c3748bdf0df633d437384e10dca3f8c6b28fd51a863a7c6d68c5d0dc6433437c91450dde418c5e082670676421485681551b453b7e86683690df1317686686f906d211dc2398f0917be1bec3748cf51d3e31747ea8dad1b961b9c7ce8edf0de6190c3788e9900f20c9c70851618e5a45847e5809e9fa3433437c80ff05b6055a823d0471fa142b63748fd5219a1be47f18dad1aca42b47744bdfa19a0d7c37c4cf58dd23f543748fe319e9419e2ce90669fa33f445ef9158a1372ecc36f50cda19a426c37481cb1c99433684d86e901b63e0a726d09b1c9a433482b8fc70b863e5282bd09b0dd2393486690571f063c2480490931f8e1bcc7ca8baf0b8e35247a386f10dce1b940cd84d3177612b47548c291bba47e422d8e889777426c8668e4d1f8e2eec7ca4e4da1361ba472686e5192a3e0c0da86e6992b426c06d86e89c9b426c37480db21361ba41b286fb219a0da47268c950de239ac371914f1e1219fc7c18d49219234cc7cf86e7033e2ebc2698d351bfd3e7e84d86e91f0606d43734dff9ce6134c37186fb0dce37fc0cd8f9f05b20b74747808f19dd393684d86e90dc643341b286fb06d20dac8a78f090cfa19fc7e686ab0d2e2ebc72684d31ce62e748cc80db1f06424c6998dff1a6a3a9c83f86c31f4a45cc301519989a61b8c2c79199178632325ced09b0dd21b9c0da80db1f05393684d86e90dce1b940da80db1f0534ce3798d330dca12342478e4c9a67426c37481b50dcd393633e867f21361ba48498e4d23f146068c08d32a32f3f3419a8e6aa3f347e437d4fc1999242a2866d09b0dd2433406d8f83036a1b9a866d0cd21363f0437450cda1361ba406d8f830de63c24371863d0de218fc373909b0dca425c8668fc7232e2e7436f819d19562ebc6ae84d31e01305e6df8c1697632ec40ab4c179bca10ec84d91e31efe305c8d086ef19aa1b8c8458dd90dbe356c5cf8f94982f379460b836b1b5d305e6df8de50dc637647f18c1721be3e543789097178e055a60bcde50dc637647f1909b226a33541a881569f53243448a4e619db2398273dc36906ca39ac73d86f2a0c31b84220906120813ee67e58fb89dcb426c3708ee51f963ee28a4c3630df53ee684d86e104a2093c88286ee9c9b06ec3734dcb8de6372c374909b0df239341af86fa9c9b372c374909b0df20d7c6e586e50dd213847268dcb0dd23ee48a486e31fc63ea437284d50d06138460b86770cf2408c2ee919d1d4e35c46b585d91ada3d5c84d86f90dce3c24198832f1c0a0d1c7418cb70c8e309c66a8b911a963dea702ce051b4609ec70386f11f3a456c04e4fb99b961b9426a86e909c2408c60b86790d0617743718677233a426c37c82df05ae0b6c1a286f11f7238148ad832f1bb53ea63488c16a047305c33b90231b961ba437284e10d063c2426a8fa91bda123481484b6982f408c6e586e90dca13843418c1721361be478484d51c96458c7d6832b17421b7c8298d871f52453475d8f4f0c96197c3308ee31b421a542ff84b105be1654631848f20ee1bc2829cdcb0dd21b942708e4b22c613545d086df20461a0c78485d920a6380432586471bda3b8c764505389aa117430d84b120a61a52700c6e51b961ba4700909b0df21b9c2708e830bb20cbc19584d51c963eb43718683182e3d5470386951b42459c3338ddf05be0b6c2fd86f118ee17046b94f558bba1b8c372868309aa1a4c2cb85950bd217b47aa86ef233a31fc0138b911bb5392e6e586e9088a3e7437284e10d061b9c26a8331065e392c04d80590dbe45a430d86170c3e1b8c6ed8d6f1bda32445f68e01190a31fc2f585f31cde2f4c712516986623e7422284d51c96026c02c86df065613843418f090d2a17bc7d4914d0c961b8c77191689c971a0c8b386950b2e1bbc01386e2a0471b9426a8dcb0dd213847ab909b0df2016c8118f9d088a392c378855f066234248ad86e2a0471b946e591f6982f372c374909b06ce1be26e5c3690df2372c3794c278df6192c32386c50da2309c60b4e058abe381437882df1b453b7e76f84b69b97372c84d86e8a2b7009c8ad90229c0b09ec7024e9181ae3a428c1d1830df135963748de5088a34fa8e5cfcd1cc9341637c85cb1f29) (ReplayFast.packedGroup 6 0x417c76f8c1b181603f407f80f30dbe34bc8208d0521de425c5dc90a8a083372c7ce85cb1f9219d433f867d06ca1bec8208fcb1efa072c372911723f1302e74f8dcb06d21be41b585cb1f3a3e9c76f8c1b1efe33543798d5b1a0a443c7e68c6f0cfe323460581d1175d302e6e585cb06ca302c37d4edf9d3e372c1b486f90b961b9c7ce8f7f20be072c76f505f9b9633540a0905f01fa44dc36f86f1215e332282fccd502c2417c6df4edf9d3e372c76f81d11b060dac37383650df6427c5048ce306d21be42e58f9d1efe335482889d10de62c045b68efb1bba03f407f80fb01e644dc79a84af19ae1b7c843898f21ea1bc45478cab0cfe2d7c8578ec5235e24fc7cb899f1e563c946788859175e039406b8fcd228e314484b8d5d206e056c86d8ffd027639fc63d8ec7230e46ec7d48933121a46044978d291fce47644cd8f151e7a265c79091d320023c5c7988eab1fae296c7ed8dc3176e3a5400d8dda99e3372c74f83690de60dac3738f9d0df2172c7bf8cd503a2360c77d80fb1bba12bc7e48cd701fe134c04b8cf09df7372c74f86f90b96356c8a38baf2342134c377908b1df61b9436f8ef920e9360e74f8dcb06d21be41b585cb1f3a3dfc66a86f31a6a356c8a38baf234235f43774ce39b963a7c1b486f90b963e747bf8cd50dce1bcc8498ce3212e18fc6ad815b01fe03cc0a08d831956357488b8d35238e372c74f83690df20dac2e58f9d1efe335437986e719c6356c84980ff01e6425c31f815b0282360c6558d5d222e34d470686df073e050c8058fa718420d9437d8e5b1d222ebc0d190a909d612ec8374e919d3e372c1b486f906d6172c7ce8f7f19aa1bcc3738ce31ab603fc84b863f02b605046c19203027604fc31e86f123423a4288bcd2f091a42a2671cdcb1d3e338c1b486f906d6172c7ce8fa70de63414887867f1f9a31bc0e88baf06ca468437d86ef0d960b1c885858f191a306c04a83ff222e12da671ce9f1b960da437c836b0b963e747bf8cd50de6338c682910f0cfe074474f8dcb0df2172c7d38c6f1f9a424c5d783650df61b2c885858f20ba46643724dbf85b21bc2857ce9f215d417e6e58cd50752057a7f8cff10d452ee66e58bb921de417a767ce9f1d9e372a898d1310df236fc6e58e9f1d16305c37986e31bca478c5d18bf7096e42841b186fb09c21b9421d8d191ca244cc89a8cd51802364c16383230dde385c7178733025610040ab83951b121b7a600ce9f1b9644c437c8c170cfe19d437986e31bca478c5d18bf7096e42841b186fb08763e9c60d9135180233541b58e8b1a321b9c27086e509ce36bc2458c33049e34bc7e48e51226646a474d86df22721bc470c81571e6a05047da901b1b953ed674f8dcb0df244e437386f30cce1994735914718de3ed480c90ab0dfe3c8c67650a19b963a7c89886f9182e19d433f8fc92266478c85085cb22e63ee48308dc106652fde6e586f322621be46ee8bf723422f325fbcdcb1bba1b8c3798d1922621be460b8e8b1ca244cc6f291e3087635f437783630df61b9c27086e517ee10041ca8d9d0dbe3d746c4815697ef1be41b18ddd1afa1bbc12786f317ee1b7c8d48d931aa92fde6e58e9f0df63774371867f0cfa19d47e491e31cce115c70c8ded02ae402c5fb8e2718261aac62d8c5e9aab372c74f86f91bba35f437786f30cfe478c7ae8d5502ae36243728e731db238f47304d199b9644c437c843b23c6305c33a8f1108f2470a60bcdcb22621be460b86f29d17372c89886f91d16305c3794e8b9b963a7c74591310df219fc21d8de50a1e3ecc89991e306d61bcc88590a11a32121c245855917fa3d7c61191a919861002745c6e31b9644c437c843b1bca3ecc89982c70dde1bcc1b59104a2673a7c6e591310df237948f1843b226644e43788e8b189241e42878fe317ca1b8c16382bd05861bbc2c886e71aa23a2479a8d351db633225f2c6e31d3e372c5f28de5087644c437c91331d1641e47d9867518923f248f191390de23f2c19981cf06d60d9475c8ba30de6468437d8f410b1e453c37782d905ba35b468e8f3522b12f966e5843b1bca44c437c91331d1641e42878fe31f6619d47e48fcb0d621aa45f283331d7239ea5f2ce9f1b96478c21d91390de21ac45fb90970dc60af45f286e6a0f341e42cc86ee99e31b9472a8f7d01e605bc6788fa49c331b9416c82dd1c323df4079816f1a8233c61918cf0a0f33a7c6e59079212e394489886f91d1619d46248fc923c610ec89991390de23f2c16c82dd0b1e3d7c2e5905b228e1b9c7078f730df61d6c37182c706653dce27086e502de3df437150799d3e372c72891310df23a2c33a8c491f92478c21d913322721bc47e58de50dc62e8c16386f31e8241e41b182230df613843728e9b1b961b9c37891e31bca163c7888f5f052e348c805905b1ee6055c7298f3517f2383a7a0ce9f1b9644c437c8e8b1892478c21d913322721bc46f2858f1e223d7c2e58f4119aa416c373900b02ae12dc07980ff1a5e306c7078c8d228e31a42ff86651b3e3f02745cdcb22621be460b86f2a26744cc2cc86ee9ebb3a7c6e58cd5007a3d7271ecc6f1cd536266e590970dc603f400e8cef06c6362470c86fb1c7a1bc43638e8aa3070dac27d836523061bea899d08b0dbd44c66e591311f9610ec1b486e31bca3ecc72891e30b3a))) (q (q (ReplayFast.packedGroup 6 0x1be47a68e6521de3a4c8d386650de53c3e6e886e299c71ba48878d3ea15742ac7074bad975a1b8a74ec6f90c7a3a726f1c67d0df2395637986e31caa388c7ea8d5b1bba12dc69780ff01e6378c1b4910f1f6639446718f0f17c242a272ace550de21b8c6f18fd506d2443c69f8ce31afa1bbc1b3875906be3c3c6ca86fb0dca158c77c86e71c1643f45cf8d531da21b7c6dd918d230646b48808ba51ac2389a72ac6e3221e395416191a90dbe46c41b38bfa9cab1b8c6f183691faa443c7d98e5119c639545f08dc69cab378c1b48fd5221e3ecc7288ce31caa2f865f086e721da354c6978d5b1a69395672a8f0f0dc9378e88782df05ae0b6c37986f10dc6371c72a8f0f0dc9371e3718dc721c2349c00e80271bc63d946ee908ea25f1d648978f270d6619d488786f306d23f547d98e510dce3ee43718f0f06a20d24372906b23523a6c36f91ad19a64332835c2bd058641aa793ce231e4e3f5425691ad0dbe43bc1af86fb06ce47d484586ee9e4f44bc1a8900b1bba055c3798367221e348c5fd86f0a25f3f8c1b48fd5221e34fa711cfd51c463f8c897910f0de61b8c6e880fb1f6635f472886ef0ac63c9c5cf8ed11b6a3d3483a86f106be3c3c16f86fb19ee397c74390eb1daa2f7a5cfccd5173e426a793d12f221e1bcc7118fe30dc603ec6be86ef1e4e1be47a68fb9220a419466d8c0f0dce335437180fb1afa1bbc87c905f176643d436f8fa50666399c5f78bb0a40b1b2c735909702ad388e7ea910f1a7e3744371512f8dc644bc6e88e23240a3e747d98e5f06c61bea902d131240a44bc12781750135481607d8f27003a1b7c90280270dde44bc6668dd11c460d9c1b190170df21bcc37d8fe31cce397c7448fa51f36420c85b8be317613e6e6e8912f202e3f8c07d801d0dbe1bcc01386ef06ce1be473383630df63a247d28e5f240a33347118eb902fe1b947cd846720d212e470d8ee2a02f388c1b190171f7d44be6e88e23225e443c69f512f81f62f7c83483670df244bc64d8d049d1303ec7448bab20e21b9a834d069094a464c6718e2106d637cc37c86f31e9a451c85786df19ce07445d791a119e61bba671c6e91fc634fa8c9d1930956338c3715193895641a48c986f11bde1bcc252849909523f243748fb3214e39443718d251a6a378c6a68cd51efe2fec1b086fb2242397c87686e502f6411c0308f050dde329471c8c191b15464e25591930df219d48538ce30dc5429e85386e8a3271bcc2529069095612642548fc905be464c1b48fb31a7e382c37190a70dbe34d433c867502ae2e7c6678ed71c4e30346d08c650df6346c72f86ef02f641ec782519386d21ba283dce39194a41ea673c3690c7e339c8c98fcd1b962ebc88786752385372e8988dcb1e8a3e0a6e5c6e51b96471c8c98fcd0c7e3d348c583651b261bec27086cb0d8e43045d78e2919d2410c377910b0dbe3f2c6db51c78c7e339c33f8dcb23263f348e38baf19d23d3482186df23421bbc31f8ce706ca1bec7de91e318e239f4362910b1f961b8c71891a4a38f471c8878e02a3c70d948f1863f23263f346738f4d22c641a45d78f67215e1bbc84586dea3c7464c37d86970c7e453c3728fcd19ce458c5d791e31ce6134c8fc84b71d4e1a1463a51f9891a123c8fc5163a21e458a6e5cfe30ede372c8678f83207a478c2388e9e9b970da437c50cf86d2339a74fce9f219d442e8858dca973f2e7c6e54d059a0a372a81ece9f2079416e82d8dca9ccf399c6e55137a26e372a6cacd951b95314e6298dcaa3eb3a7c8fa50c1a182372a882d1051b953cb67968dcaa34346846e55193a326372a67eccfd1b95349e6938dca999f333c6e54de39bc6372a89dce9f2275429e8538dcaa40b0f6c6e54c0f9d3e303a855d0ab1b95410e74f904299cf339c6e54e9d9d3a372a6eccdd91b953b4674f8ed09daf3b5c6e54dfb9d3e37ea6f7ce9f1bdd36f674f8dbc9b7336e46e54fa79d3e3e9a6c5cd8b1b95460e2dd8dcaa0eb17246e550598b7e372a7a6c5cb1b9546c61d18dcaa1df0f846e54ce9887a372a887c4411b953a4e1e78dcaa35b0f6c6e54e279d3e389a7c0ce9f1f013dfe74f8f7e9ba3338c6e88d5b9b9603f41ed86de9ba3372c671836923c60f6c36f8dd11ab6335401e86f10de62fec8d68e93175d356e6e58ce323c637441ed86df1a4e0f841e783690de6372c37c85cb1ab6443c7e68baf08823ee48d3917319d1338e6e583690df21bcc1b585cb0dce338c87791b10dca06d41b28f830df6471c2208f1119aa417c7dc8d5b1a0a443c8a38f4d1f92416487a8f7d1d3641d48c192050de2366c37750759d3e380c5d98fa520ea1b7a8d8cdcb21de338c37386f306d21be41b585cb23623e0c8e384411e220d9466a905f0df63ee46ad84e11a0a443c8a78e031afa3f2434b92030dde37a48328d9519b630bc3618d72a363073c6e590ef0de60da437c836b0b9646c48d08d7d0ddd46c674f8baf2362472a877ce9f19c61b9c37983690df2377407e80fb0dbe43bc33f867d22ba3b7c84981bb1816134c8d84c0b8df2310c78091f89dbf3e0c8e3836518863c0437d84e123f145766e580f301fe377467186e706d21be42e586e5036a3e0c8e384411e22394c82f90a8a1df372c07d8ddd095a43bc8e3915c99c73a7c6e586e70de60da437c836b0b963e747bf8fa719c6) (ReplayFast.packedGroup 5 0x453c8d68dfb22761b9479685ff1e221bc414b829d19aa38647158157201634d47298c1b1f4e37f48e04de39e9a338c371910f1e1e378c711867f1f7244bc6ee8d5b096e3c4469791370de23d7c80891730ac619943779147004e3e147d34f5f9e1e3f243718de3221e3ecc7288e230cfe19d47dc912f01e6356c7af8ddd096e34bc7a68c1b20b644c42ee8e4306c61bea898cf0f1f921b8c6f1910f1f663944711867f0cea44c47dc912f01e6356c7af8ddd096e34bc7a68c1b20b63cb42ff858b0dde009c1638bad05420ccc6498d78a0b71b9c887905b191a383c62986e523ee1bec87a90f0a25f338c787912f221e378c7d98f4d1afa1bbc2b18e631af6303c2ff909719aa348c7c08dbd0de231bc74e50979fc635f43778563225e3d340ab90971cd63ec436383630df5303e6718f0f1c4619d47318d7b1afa1bbc2b1912f221e378c7d98f4d1fc6303c2f8920519aa36e48d38157212e39ac7d88c67190631e47f88e1c9b733c3c33a86e31f923ee437d90f1058635f43778563225e19fc7288f4d090e3f8c8878c531b721b9c7af815720b6425c7358fb1232e320c7078dc502de06047be8cef05b2438400e8f650de1469e787912f0cfe3d3488786e502ae425c7358fb1234e320c7498c431ebe31f47694e6399c61b8c6be86ef0ac6443c6f18fb31e9a3f8c7318ee50c09481688792050bba3b3a772d12f1e9a0d8c15086fb1dca481466a8f109bc737443714ce399c637443714d799af21b9437180271e1e3f246f1867f0cea0b1c8458ee506c6420c7d18ddb0dbe3c0437d8eb91bba03fc63b8ded09c2413c6b48d7323d93c3e72a8f0e9f4f1b9c3748fb31f4e39448554c5398a639543748dd10dc5314e3798c530dd2443c37c90591e1e33f462986e922921bc46f986e718d20d8c37d86991cd6425c7118fc91faa311461f8fb31a7e19743718d231ae2055c7388ddd1ab63ae425b908302564132634c6e90df23ee47878fc91faa416461f8c45221e348c67186e318d2453c73586fb234e45cc8784c69a12e19940ab85ff1ab631a47d34c539ba21b8a67eccfd0df137ce6f986e91faa1ba47f18ce29be70da41b28df3229e1bea8a4d14906d2314c8a4d1490dd23764379910f188231146c58c3f236a3a726ecce550dd145261b386f90de63a7434c914899fb19d47874c538df20d9437d86f30d32314a767ccd51d9d43d619f90f49e1f1b8c78786e91faa33f46ec8d050dce43bc69390fd1f4543be78786e91c46341487786f89e1f0dac7874d05a12e3412877cfd521dd3c3e78786e91a0a425c37c8e231faa3994877cf11201612b2732cf0f0dd23f548878d3f1a0a)) (q (ReplayFast.packedGroup 1 0x3c3c72a86f89e1f3c3c33a8ce31bc6199c3318d931e9a1b8c7f1910f1e1e3f2472a8dd11f7239ac7d990f1235219fc7e68e510df61b7c37384e10d96) (ReplayFast.packedGroup 0 0x7ea8dd10dc53f563748fd50de6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x10000000200000000142001000000000202010000000000001101200002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10000000200000000142001000000000202010000000000001101200002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x10000000200000000142001000000000202010000000000001101200002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 45, 48, 56, 60, 112, 121, 129, 168, 181, 186, 188, 225, 256] 0x10000000200000000142001000000000202010000000000001101200002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 24 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 23) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 23 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 55 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 60 ≠ false
    have hv : Q7.OrbitH7.ext p d 60 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 64 ≠ false
    have hv : Q7.OrbitH7.ext p d 64 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 84 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 19 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 90 ≠ false
    have hv : Q7.OrbitH7.ext p d 90 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 112 ≠ false
    have hv : Q7.OrbitH7.ext p d 112 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 128 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
