import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x43)) (.fork (leaf 0xee19c2b837) (leaf 0x15069928c))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xea5cd252)) (leaf 0x1822fc58841))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x11d88a)) (leaf 0x1ba2744d88d)) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x115623444)) (leaf 0x1da3ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x19231444885)) (.fork (leaf 0x15623c45883) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0xff5f725e)) (leaf 0x1b235c698c7))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xd65a5348)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x12d653278)) (leaf 0x2023e4748d9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x3a06c0a813)) (.fork (leaf 0x1021f43c841) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xfa1041e835) (leaf 0xf55e33c4)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0xcbd90240)) (leaf 0x2c8550a614828c41022)) (.fork (.fork (leaf 0x1b216424819) (leaf 0x121e3c272)) (leaf 0x1e23b4688b1)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x11a804)) (leaf 0x16e25c49817)) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x133836)) (leaf 0x1fa3744e85d))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0xdf5b736c)) (leaf 0x1f23045c899)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x1408d0)) (leaf 0x4007e8fa1e83b06e0bc))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 16 5 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 78 [77, 70, 110] (by decide))⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(prev h 28 7 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(inc h 22 5 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(prev h 10 7 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 35 6 (by decide))⟩,(up h 124 [128, 116, 108] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 62] (by decide)),(prev h 19 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(inc h 7 7 (by decide))⟩,(low h 81 [82, 83, 85, 89, 65, 17] (by decide))⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(inc h 32 4 (by decide))⟩,(up h 120 [118, 104, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 75 [73, 91, 11] (by decide))⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(prev h 13 4 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 39 1 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1101201401802002802) (leaf 0x3205404805)) (.fork (leaf 0x2f43e83f07c0f61c83503a) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xf05d93b0)) (leaf 0x1aa32462885))) (.fork (.fork (.fork (leaf 0xc20840c811) (leaf 0xc458123c)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0xee15c29817) (leaf 0x138840)) (leaf 0x1e23b45686d)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1f23a46c8c9)) (.fork (leaf 0x1a62cc4b893) (leaf 0x2bf))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x105e04262)) (leaf 0x1f63746d8d3))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0xdb5af24a)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x13e8cc)) (leaf 0x1fa3ec758bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0xfa1d41e835)) (.fork (leaf 0x14a22442883) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xfa5ed25c)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xd259d244)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x128649490)) (leaf 0x1f23dc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xb8d6a2d2)) (leaf 0x13a26c4981b)) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x110619268)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1288a0)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x10716d) (leaf 0x145683286)) (leaf 0x2023fc7e8c1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 34] (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 29, 125] (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(prev h 18 3 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 8, 48] (by decide)),(inc h 5 6 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 118 [120, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 24 4 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(inc h 12 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(cycle h [26, 30, 58, 62] (by decide))⟩,⟨(up h 66 [65, 68, 82] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 21 2 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 9 6 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(prev h 34 3 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(prev h 2 4 (by decide))⟩,(up h 77 [78, 73, 13] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 27 4 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(bitC h 53 0 3 (by decide)),(inc h 42 5 (by decide))⟩,(up h 128 [127, 126, 96] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2041081101201401802003) (leaf 0x7f07e)) (.fork (leaf 0x1f21e43a869) (leaf 0x1546a1540))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xed5d3254)) (leaf 0x400608be1702c050040))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x11e80c)) (leaf 0x1ba2744681d)) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x13783e)) (leaf 0x1da3ac668ad)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x1f23645c899)) (.fork (leaf 0x19a2b446885) (leaf 0x158900))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x102dfe260)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0x1560b41580b) (leaf 0xd8daa352)) (leaf 0x1de2fc5788f)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x12fe584ae)) (leaf 0x4007c8f61e83605c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x14621c42883) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xf7de83ce)) (leaf 0x1da334658c5))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xcf597242)) (leaf 0x1161a5)) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x124e42482)) (leaf 0x1fa3e47a8d5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0xb65652c8)) (leaf 0x1422644a819)) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x10d613424)) (leaf 0x1d638c51863))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x12789e)) (leaf 0x1762ac4d83b)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x13f6774ec)) (leaf 0x3fc7d0f61dc3785f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 1 [2, 3, 5, 9, 17, 33] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(prev h 46 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(inc h 17 4 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(cycle h [76, 92, 108, 124] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(pinD h 63 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 23 5 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 85] (by decide)),(prev h 11 5 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 36 4 (by decide))⟩,(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(prev h 20 4 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 8 7 (by decide))⟩,(bitC h 17 1 4 (by decide))⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(prev h 33 3 (by decide))⟩,(up h 122 [124, 126, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(prev h 1 6 (by decide))⟩,(up h 76 [74, 80, 12] (by decide))⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(prev h 26 5 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 40 7 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1021f43a85d) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xf35df258)) (leaf 0x19e32463847))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0xc8589310)) (leaf 0x1c62cc528a3)) (.fork (.fork (leaf 0xf21842c855) (leaf 0x11ee3646a)) (leaf 0x1fe3c4778af)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x119882)) (leaf 0x13a2644a885)) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x10960b264)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xdd5b324a)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x134e624c2)) (leaf 0x1fa3d47687d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc07807) (leaf 0x1ae34c2b853)) (.fork (leaf 0x18e23c44887) (leaf 0x154878))) (.fork (.fork (leaf 0x1821041f831) (leaf 0xfc5f13e0)) (leaf 0x1ba3646a8d3))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0xd45a1340)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x12a64d498)) (leaf 0x1f23dc7a8e9)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xbbd70238)) (leaf 0x11519b)) (.fork (.fork (leaf 0xa213424811) (leaf 0x11361f43c)) (leaf 0x1f23c4748e5))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0xe75c738c)) (leaf 0x1fe2fc5b83f)) (.fork (.fork (leaf 0x1ea1f43a835) (leaf 0x14585a)) (leaf 0x2023e478881))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(inc h 19 2 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(prev h 6 7 (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(prev h 31 5 (by decide))⟩,(up h 119 [120, 127, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 74 [76, 78, 66] (by decide))⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(inc h 25 4 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 12 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(prev h 37 7 (by decide))⟩,(up h 126 [122, 118, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 23, 71] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(prev h 21 6 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(prev h 10 3 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 34 7 (by decide))⟩,(up h 124 [123, 122, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(inc h 3 3 (by decide))⟩,(bitC h 12 1 4 (by decide))⟩,⟨⟨(up h 40 [38, 36, 8] (by decide)),(prev h 28 3 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨⟨(up h 58 [62, 26, 122] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 128 [124, 120, 64] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x73)) (.fork (leaf 0x1021e43a869) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x12a8a4)) (leaf 0x1822e450841))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0xbfd7823a)) (leaf 0x1422744a81d)) (.fork (.fork (leaf 0xba15429815) (leaf 0x11762726c)) (leaf 0x1fa3c4768eb)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ba3344e88d)) (.fork (leaf 0x13a24446885) (leaf 0x188f0a612))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1308b0)) (leaf 0x1ee35c698c7))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xd7da834e)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0x13d84a)) (leaf 0x1f23645c879))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x13225c0c817)) (.fork (leaf 0x3004004087e0f81e038040) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xf6de625a)) (leaf 0x3a0680c918c31044048))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xcd593242)) (leaf 0x15a29442825)) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x13a844)) (leaf 0x3c4770ec1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xb45612c0)) (leaf 0x1b22844c897)) (.fork (.fork (leaf 0x19616c2580b) (leaf 0x10c611420)) (leaf 0x116a2b))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xe05b9370)) (leaf 0x1f62fc5d89b)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x13be70280)) (leaf 0x1fe3ec778df))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 96 [92, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(inc h 4 4 (by decide))⟩,(up h 78 [80, 74, 14] (by decide))⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 29 4 (by decide))⟩,(up h 118 [117, 120, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 70 [72, 66, 78] (by decide)),(prev h 61 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(prev h 11 3 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 124 [108, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(low h 64 [63, 62, 60, 56, 32, 128] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 20 2 (by decide))⟩,(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(inc h 8 3 (by decide))⟩,(up h 82 [86, 66, 18] (by decide))⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(pinD h 33 0 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(prev h 1 2 (by decide))⟩,(up h 76 [75, 80, 108] (by decide))⟩,⟨⟨(up h 37 [45, 5, 101] (by decide)),(prev h 26 3 (by decide))⟩,(conC h 10 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(prev h 13 6 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 39 7 (by decide))⟩,(up h 127 [125, 119, 111] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0xb21240c809)) (.fork (leaf 0xfa1ec3a86d) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xf15db3b4)) (leaf 0x1ca33462885))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xc6585308)) (leaf 0x1822844c891)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x11de34466)) (leaf 0x1fa3b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x2023f4788ed)) (leaf 0x2c84d09612824c41012)) (.fork (.fork (leaf 0xd212422809) (leaf 0x1328b4)) (leaf 0x1f636c698cb))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0xdc5b124a)) (leaf 0x1722dc53897)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x133e604be)) (leaf 0x1fa3ec768dd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0xc216428849)) (.fork (leaf 0x3105208c11021441004) (leaf 0x153876))) (.fork (.fork (leaf 0x10813f) (leaf 0xfb5ef3dc)) (leaf 0x1e234464851))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x123816)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0x12964b494)) (leaf 0x1fe3dc5b877)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x11c808)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x13583a)) (leaf 0x3d8770e81ce31853066))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0xe65c5250)) (leaf 0x1822fc5b83f)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x1448d8)) (leaf 0x2023f47c8f1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 18 5 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(prev h 6 3 (by decide))⟩,(up h 80 [76, 72, 96] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 31 3 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(cycle h [118, 120, 126, 128] (by decide))⟩,(low h 73 [74, 75, 77, 65, 89, 9] (by decide))⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(inc h 12 5 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(prev h 37 5 (by decide))⟩,(up h 126 [125, 118, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(prev h 21 4 (by decide))⟩,(up h 104 [100, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(prev h 34 5 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 28 0 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 128 [126, 124, 120] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x790da1ac35061092)) (.fork (leaf 0xfa1ec3583b) (leaf 0x1576a754c))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x12b826)) (leaf 0x400608be1782e0580a0))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xc2d7e23c)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x11ae2e26e)) (leaf 0x1fa3c4768cd)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1fe3dc5f8b7)) (.fork (leaf 0x1a625449883) (leaf 0x2b7))) (.fork (.fork (leaf 0x107145) (leaf 0x1318b2)) (leaf 0x1f236464899))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0xd9dac356)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0x1c619431823) (leaf 0x130e5a4b2)) (leaf 0x1fe3f47d8eb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x620b414825)) (.fork (leaf 0x11621441803) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xf8dea3d2)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0xd0d9a244)) (leaf 0x16e29c43827)) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x126e46274)) (leaf 0x1fe3e47b8d7)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xb7567236)) (leaf 0x1b22844c819)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x10e615428)) (leaf 0x1da394718c5))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xe35bf24e)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x14267d284)) (leaf 0x4007f8fa1ec3b85f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 47 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(inc h 5 3 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(inc h 30 4 (by decide))⟩,(up h 118 [120, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(pinD h 24 1 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(prev h 11 7 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(prev h 36 6 (by decide))⟩,(up h 125 [126, 127, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(cycle h [18, 20, 22, 24] (by decide))⟩,⟨(up h 65 [66, 69, 1] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(prev h 20 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(inc h 9 3 (by decide))⟩,(up h 83 [91, 67, 19] (by decide))⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(inc h 33 7 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 2 1 (by decide))⟩,(up h 76 [80, 108, 12] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 26 7 (by decide))⟩,(up h 114 [113, 118, 98] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 14 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 41 6 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x13e23c0f80f)) (.fork (leaf 0x1fa1f43a85d) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xf45e13c0)) (leaf 0x19231c43847))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xc9d8c240)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0xc216424819) (leaf 0x11fe3846e)) (leaf 0x1e23bc768b1)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xb1d5c2b6)) (leaf 0x13a25442815)) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x10a60d264)) (leaf 0x1fa3746a89d))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xde5b524c)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x13766727e)) (leaf 0x4007e8fa1d83705e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20440780d) (leaf 0x1ca38c32863)) (.fork (leaf 0x19224444885) (leaf 0x181efc5f6))) (.fork (.fork (leaf 0x18210418821) (leaf 0x12f8ae)) (leaf 0x1ba35469895))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0xd55a3344)) (leaf 0x1121ab)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x12c651278)) (leaf 0x1f23dc74879)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xbcd722e2)) (leaf 0x1422744d81d)) (.fork (.fork (leaf 0x1a218428849) (leaf 0x114621440)) (leaf 0x1f23c474869))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1298a2)) (leaf 0x1822fc5c8b1)) (.fork (.fork (leaf 0x108175) (leaf 0x14d69328a)) (leaf 0x5a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(prev h 19 4 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(inc h 7 3 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(prev h 31 7 (by decide))⟩,(up h 120 [119, 118, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(prev h 0 4 (by decide))⟩,(up h 74 [78, 66, 10] (by decide))⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(inc h 25 6 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 13 2 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 38 5 (by decide))⟩,(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 40] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 68 [66, 72, 100] (by decide)),(prev h 59 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(prev h 10 5 (by decide))⟩,(bitC h 20 1 2 (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 35 4 (by decide))⟩,(up h 124 [123, 116, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(prev h 3 5 (by decide))⟩,(up h 78 [77, 80, 14] (by decide))⟩,⟨⟨(up h 40 [36, 48, 104] (by decide)),(prev h 28 5 (by decide))⟩,(up h 116 [120, 124, 52] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 96 [95, 92, 88] (by decide))⟩,⟨⟨(bitC h 57 0 3 (by decide)),(inc h 44 7 (by decide))⟩,(filled h 25 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x64048)) (.fork (leaf 0x1021e43b875) (leaf 0x14785e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xeb5cf252)) (leaf 0x1822e4588a1))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0xbed7623a)) (leaf 0x1422744a88d)) (.fork (.fork (leaf 0xb215429815) (leaf 0x11662526c)) (leaf 0x1de3ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x15a29446885)) (.fork (leaf 0x19626c4788b) (leaf 0x1568fc))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1005f925e)) (leaf 0x1b235c69897))) (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0xd75a7248)) (leaf 0x1da2b45588d)) (.fork (.fork (leaf 0x1021842f821) (leaf 0x12de54278)) (leaf 0x2023e46c8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0x1322540c815)) (.fork (leaf 0x1021e430841) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xfa1041e81d) (leaf 0x12d82a)) (leaf 0x3a06c0d019231844048))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x121892)) (leaf 0x15a29451825)) (.fork (.fork (leaf 0xf61742d853) (leaf 0x122e3e272)) (leaf 0x400788ee1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0xb3d60234)) (leaf 0x1422644b895)) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x10be10266)) (leaf 0x1fe37c6b85f))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0xdfdb836e)) (leaf 0x1141b9)) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x13ae6e280)) (leaf 0x1fe3ec7b8df))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(filled h 35 (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 16 7 (by decide))⟩,(up h 96 [92, 88, 80] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(inc h 4 2 (by decide))⟩,(up h 78 [80, 74, 70] (by decide))⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 29 2 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩,⟨(up h 69 [71, 77, 101] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 22 7 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(inc h 11 2 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 35 7 (by decide))⟩,(up h 124 [128, 108, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 64 [60, 48, 32] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 14, 62] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 82 [81, 86, 18] (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 32 6 (by decide))⟩,(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(inc h 1 1 (by decide))⟩,(up h 76 [75, 74, 80] (by decide))⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 26 2 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(prev h 13 5 (by decide))⟩,(bitC h 27 1 3 (by decide))⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 39 5 (by decide))⟩,(up h 127 [125, 123, 111] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x9a11406805)) (.fork (leaf 0x1021f43d875) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xf0dda3b2)) (leaf 0x19231442845))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0xc4d82302)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x11d633270)) (leaf 0x1fa3b4728ad)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fa3b46e8cd)) (leaf 0x1a62cc4d893)) (.fork (.fork (leaf 0xd214424847) (leaf 0x106e06262)) (leaf 0x1f637c6d8d3))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0xdbdb024a)) (leaf 0x16e2cc51893)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x13365f4bc)) (leaf 0x1fe3ec6d8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0xa213424845)) (.fork (leaf 0x3105209411821441004) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xfadee3da)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xd2d9e244)) (leaf 0x15a2ac5182b)) (.fork (.fork (leaf 0x1ba1842e84d) (leaf 0x128e4a492)) (leaf 0x1fe3dc738b7)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0xb9d6c2d6)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x11161b268)) (leaf 0x1ee3bc738e3))) (.fork (.fork (.fork (leaf 0x105133) (leaf 0xe5dc4250)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x146685286)) (leaf 0x2023fc7c8c1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 18 4 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(prev h 5 7 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 31 2 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩,(up h 73 [77, 89, 105] (by decide))⟩,⟨⟨(up h 36 [35, 40, 52] (by decide)),(inc h 24 6 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(inc h 12 4 (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(prev h 37 4 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(prev h 21 3 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 9 7 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩,⟨⟨(up h 46 [48, 38, 110] (by decide)),(prev h 34 4 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(prev h 2 6 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 27 6 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 2 (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(inc h 42 7 (by decide))⟩,(up h 128 [127, 124, 96] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10b103) (leaf 0x670ae13c24045086)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0xee5d5254)) (leaf 0x400608be1782e050040))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0xc1d7c23c)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xb215c29817) (leaf 0x119e2c26e)) (leaf 0x1e23b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x1822fc5c8b7)) (.fork (leaf 0x1a625c4a893) (leaf 0x2b3))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x103e00260)) (leaf 0x1f23646a8c9))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0xd95ab354)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0x1306594b0)) (leaf 0x4007c8f61e83a06c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x10218420821)) (.fork (leaf 0x12622c42883) (leaf 0x150870))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0xf85e93d0)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x122894)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x125e44274)) (leaf 0x1fa3d4728d5)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x11b806)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x10de14426)) (leaf 0x1d2394718a5))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xe25bd24e)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x1428d4)) (leaf 0x4007f8fa1dc3785f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(bitC h 0 0 5 (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(inc h 17 6 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(inc h 5 1 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 30 2 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(cycle h [91, 92, 95, 96] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 23 7 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(prev h 11 6 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(prev h 36 5 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(cycle h [16, 32, 48, 64] (by decide))⟩,⟨(up h 65 [66, 69, 73] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(prev h 20 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 33 5 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 26 6 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 14 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 41 1 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0xda1341680d)) (.fork (leaf 0x1fa2043e85d) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xfa1041e83b) (leaf 0xf3de03be)) (leaf 0x1ae32463847))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x120890)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0xb215424819) (leaf 0x11f63746c)) (leaf 0x114a27)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0xb0d5a2b2)) (leaf 0x1aa2644a885)) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x109e0c264)) (leaf 0x1fa3746a8cd))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x12681c)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x13f8ce)) (leaf 0x4007e8f41d83705e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1021e430859)) (.fork (leaf 0x18e29c47887) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1822042083f) (leaf 0xfcdf23e2)) (leaf 0x1ba354698c5))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xd4da2342)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x13c8c8)) (leaf 0x1f23dc748d9)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0xbc571238)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x113e2043e)) (leaf 0x1f23a4728c9))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xe7dc838e)) (leaf 0x1171bf)) (.fork (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x14c69128a)) (leaf 0x4e01c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 62 [64, 46, 126] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 62] (by decide)),(prev h 19 3 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(prev h 31 6 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(prev h 0 2 (by decide))⟩,(up h 74 [76, 66, 106] (by decide))⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 25 5 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 38 1 (by decide))⟩,(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(cycle h [44, 48, 60, 64] (by decide))⟩,⟨(up h 67 [71, 83, 99] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 64, 96] (by decide)),(prev h 21 7 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(prev h 10 4 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 124 [123, 116, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(inc h 3 4 (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 28 4 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(prev h 15 7 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩,⟨⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 44 5 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c03803) (leaf 0x7c078)) (.fork (leaf 0x1f22043c875) (leaf 0x153ea053e))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xecdd2254)) (leaf 0x1822c450841))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0xc0d7a2f2)) (leaf 0x1ba2844e81d)) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x11862926c)) (leaf 0x1e23b4758ad)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1722dc4c897)) (.fork (leaf 0x19a27446885) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x101dfc260)) (leaf 0x1f23646b8c9))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xd85a9350)) (leaf 0x1da2b45282d)) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0x12f65727a)) (leaf 0x4007c8f61d03605c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac0780b) (leaf 0x14226410819)) (.fork (leaf 0x10c181) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xf75e73cc)) (leaf 0x3943a86d0ce1963084504a))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0xce595242)) (leaf 0x3483905a0ac15029451024)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x124641274)) (leaf 0x400788ee1d83a068070)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0xb55632c4)) (leaf 0x1b22644b889)) (.fork (.fork (leaf 0xba1342580d) (leaf 0x10ce12422)) (leaf 0x1ca38c51863))) (.fork (.fork (.fork (leaf 0x620b414811) (leaf 0xe0dba372)) (leaf 0x1762cc5589b)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x13e6754e8)) (leaf 0x1fe3dc778bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [3, 17, 65] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 60 [58, 64, 124] (by decide)),(prev h 46 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(inc h 17 3 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(prev h 4 6 (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 29 6 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(inc h 23 3 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(prev h 11 4 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(inc h 36 3 (by decide))⟩,(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 21, 37] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(bitC h 63 0 5 (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 20 3 (by decide))⟩,(low h 101 [103, 97, 109, 117, 69, 37] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(inc h 8 5 (by decide))⟩,(low h 82 [81, 84, 86, 90, 114, 18] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 33 2 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(prev h 1 4 (by decide))⟩,(up h 76 [75, 68, 108] (by decide))⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(prev h 26 4 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 8] (by decide)),(prev h 13 7 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(prev h 40 5 (by decide))⟩,(up h 127 [123, 119, 95] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0xd212414809)) (.fork (leaf 0x1fa1f43d875) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xf25dd3b8)) (leaf 0x1ca31442845))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0xc758730c)) (leaf 0x1c629c528a3)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x11e635468)) (leaf 0x1fe3c4778e7)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x2023fc7c8f7)) (leaf 0x13225449885)) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x108e0a264)) (leaf 0x1f636c6989b))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0xdcdb224a)) (leaf 0x1ee2fc5b897)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x1346614c0)) (leaf 0x1fa3ec6e87d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0780b) (leaf 0xc21742884d)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xfbdf03de)) (leaf 0x1aa34c49853))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xd3da0246)) (leaf 0x1d62b45582b)) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x129e4c496)) (leaf 0x112a23)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0xbad6e238)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0xc214427849) (leaf 0x112e1e26a)) (leaf 0x1e23a4738c9))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0xe6dc638a)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x14968b288)) (leaf 0x2023f4788c1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 18 7 (by decide))⟩,(up h 98 [114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(prev h 6 5 (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 31 4 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,(up h 74 [73, 76, 66] (by decide))⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(inc h 25 3 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(inc h 12 6 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(prev h 37 6 (by decide))⟩,(up h 126 [125, 110, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 71] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(prev h 21 5 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(inc h 10 2 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(prev h 34 6 (by decide))⟩,(conC h 8 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(inc h 3 1 (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 28 2 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(prev h 15 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(inc h 43 6 (by decide))⟩,(up h 128 [126, 120, 96] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x1f61f43d83b) (leaf 0x157ea854e))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0xefdd8256)) (leaf 0x19a32462885))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0xc3d8023c)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xee15c29847) (leaf 0x11be3026e)) (leaf 0x1fa3c47686d)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x1fe3ec5f8bb)) (.fork (leaf 0x1a626c4b893) (leaf 0x2bb))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x105603262)) (leaf 0x1f23644c859))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x12589a)) (leaf 0x1e230458891)) (.fork (.fork (leaf 0x1c619c31823) (leaf 0x13165b4b4)) (leaf 0x1fe3f47d8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x15a2ac1682b)) (.fork (leaf 0x12621441803) (leaf 0x151872))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xf95eb3d4)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0x14e0a413807) (leaf 0xd1d9c244)) (leaf 0x34c398570a814e28843026)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x13b8c6)) (leaf 0x1fe3e47b877)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xb8569236)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x10f617268)) (leaf 0x1ea394718a5))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xe45c124e)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1da1f43682d) (leaf 0x143856)) (leaf 0x2023fc7e8f9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 61 [62, 29, 125] (by decide)),(prev h 47 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(inc h 18 2 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(inc h 5 5 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 30 6 (by decide))⟩,(up h 118 [120, 126, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(inc h 24 3 (by decide))⟩,(up h 108 [124, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 88 [96, 72, 120] (by decide))⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(prev h 36 7 (by decide))⟩,(up h 125 [126, 127, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 20 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 3, 83] (by decide)),(inc h 9 5 (by decide))⟩,(low h 83 [84, 81, 87, 67, 115, 19] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 2 3 (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 27 2 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 14 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 54 [62, 22, 118] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 128 [127, 126, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x19e23c2780f)) (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xf4de23c2)) (leaf 0x1b2344648c7))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xcad8e240)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0x1b21842c819) (leaf 0x120e3a272)) (leaf 0x1e23bc688b1)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xb2d5e2ba)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0xb61342580b) (leaf 0x10ae0e264)) (leaf 0x1fa3746685d))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0xdedb636a)) (leaf 0x1f23045c8b7)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x13866927e)) (leaf 0x4007e8fa1e83b05e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1d638c35863)) (.fork (leaf 0x13222442809) (leaf 0x1558fa))) (.fork (.fork (leaf 0x18220420821) (leaf 0xfe5f525e)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xd5da4346)) (leaf 0x1da2c4568ab)) (.fork (.fork (leaf 0x1be1842f84f) (leaf 0x12ce52278)) (leaf 0x1f23dc5c879)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xbdd742e6)) (leaf 0x1ba2744d895)) (.fork (.fork (leaf 0x1a615429813) (leaf 0x114e22442)) (leaf 0x1f63b4758e3))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xe95cb252)) (leaf 0x1822fc5c841)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x1468dc)) (leaf 0x5d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(prev h 19 5 (by decide))⟩,(up h 100 [99, 104, 108] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 7 5 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 44 [48, 12, 108] (by decide)),(inc h 32 2 (by decide))⟩,(up h 120 [119, 104, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(prev h 0 6 (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 25 7 (by decide))⟩,(up h 110 [102, 126, 46] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(prev h 13 3 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(inc h 38 7 (by decide))⟩,(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 32 [16, 64, 96] (by decide)),(inc h 22 3 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(prev h 10 6 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩,⟨⟨(up h 47 [48, 39, 111] (by decide)),(inc h 35 5 (by decide))⟩,(up h 124 [123, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(prev h 3 7 (by decide))⟩,(up h 78 [77, 74, 110] (by decide))⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(prev h 28 6 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(inc h 16 3 (by decide))⟩,(up h 96 [95, 92, 32] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 45 1 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0xc3)) (.fork (leaf 0x106a0b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xeadce252)) (leaf 0x1822fc50841))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xbe57523a)) (leaf 0x1ba2744d81d)) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x1368bc)) (leaf 0x1f63bc758e3)))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x13a25446885)) (.fork (leaf 0x15626c4788b) (leaf 0x15687c))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0xffdf825e)) (leaf 0x1ee3646b8d3))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x124898)) (leaf 0x15a2ac5282d)) (.fork (.fork (leaf 0xc217c28821) (leaf 0x12d6534a4)) (leaf 0x2023e4748b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x1a624c29813)) (.fork (leaf 0x1021f430841) (leaf 0x14e86c))) (.fork (.fork (leaf 0xfa1041e82d) (leaf 0xf5de4258)) (leaf 0x3a06c0d019231044048))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0x121812)) (leaf 0x15a29451885)) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x12263d272)) (leaf 0x400788ec1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x11a884)) (leaf 0x1ae2dc4b817)) (.fork (.fork (leaf 0x1961342580b) (leaf 0x1338b6)) (leaf 0x1fe37c6d85f))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0xdfdb824c)) (leaf 0x3703e05c8b61682a04c038)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x13a66d280)) (leaf 0x1fe3ec7b8ef))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(forced h 32 1 (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 16 6 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 4 1 (by decide))⟩,(up h 78 [77, 110, 14] (by decide))⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(inc h 22 6 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨⟨(up h 48 [47, 40, 16] (by decide)),(prev h 35 6 (by decide))⟩,(up h 124 [128, 116, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 64 [62, 48, 32] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 62] (by decide)),(inc h 19 7 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 82 [81, 86, 66] (by decide))⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 32 5 (by decide))⟩,(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 75 [91, 107, 11] (by decide))⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(inc h 13 5 (by decide))⟩,(low h 92 [91, 90, 84, 76, 124, 28] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(inc h 39 4 (by decide))⟩,(up h 127 [125, 123, 119] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x11221404805)) (.fork (leaf 0x10817b) (leaf 0x14a864))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0xf0dda256)) (leaf 0x1ca32462885))) (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0xc4581300)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1388c0)) (leaf 0x1fa3b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x1e23b4688cd)) (.fork (leaf 0x1a626c49883) (leaf 0x63e))) (.fork (.fork (leaf 0xd212423845) (leaf 0x106605262)) (leaf 0x1ba36c6989b))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0xdb5af35c)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xea1a432863) (leaf 0x13365f27c)) (leaf 0x1fa3ec6d8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xfa1ec1e83b)) (.fork (leaf 0x3105209411822042804) (leaf 0x1528f4))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0xfadee25c)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xd259d338)) (leaf 0x15a2ac5188b)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x128e4a276)) (leaf 0x1fe3dc738d7)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0xb956b2d4)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x110e1a268)) (leaf 0x1ee3a4738e3))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0xe55c3250)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0x108a0f) (leaf 0x145e84286)) (leaf 0x2023fc7c8f1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(inc h 18 4 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(prev h 5 6 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(finish h)⟩⟩,⟨⟨(up h 36 [35, 34, 52] (by decide)),(inc h 24 5 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(prev h 12 3 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 37 4 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(cycle h [29, 30, 61, 62] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(inc h 21 3 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(prev h 9 6 (by decide))⟩,(up h 85 [86, 81, 69] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 34 4 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(prev h 2 5 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 27 5 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(inc h 15 2 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 42 6 (by decide))⟩,(up h 128 [127, 124, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x107103) (leaf 0x2702e03c04005006)) (.fork (leaf 0x1f21e43a859) (leaf 0x1488e0))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0xeddd4254)) (leaf 0x400608be1782c050040))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x11e88c)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xee1642b853) (leaf 0x1378be)) (leaf 0x1fa3c4768e5)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x1e23b4588ad)) (.fork (leaf 0x19a2b44e88d) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x1035ff260)) (leaf 0x1f23646b859))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xd95ab248)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0x13065927a)) (leaf 0x4007c8f61e83a05c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1422741081d)) (.fork (leaf 0x10e21441803) (leaf 0x1706d95b0))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xf85e925a)) (leaf 0x1da3346588d))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x122814)) (leaf 0x16e29c51827)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x125643274)) (leaf 0x1fa3e47a875)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0xb6d662ca)) (leaf 0x1b22644a819)) (.fork (.fork (leaf 0xba1342280d) (leaf 0x10de14266)) (leaf 0x1da3a4728e3))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xe1dbc24e)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x142854)) (leaf 0x4007f8f61dc3785f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(bitC h 0 0 3 (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(inc h 17 5 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 118 [120, 114, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(cycle h [86, 88, 118, 120] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(inc h 23 6 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(inc h 11 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(inc h 36 5 (by decide))⟩,(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 65 [66, 67, 1] (by decide)),(prev h 54 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 20 5 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 33 4 (by decide))⟩,(up h 122 [124, 126, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(prev h 1 7 (by decide))⟩,(up h 76 [74, 108, 12] (by decide))⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(inc h 26 6 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 14 2 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 41 0 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0xba1340e80d)) (.fork (leaf 0x1fa2043e875) (leaf 0x14c868))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xf3de0258)) (leaf 0x1ae32463887))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x120810)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x11f637270)) (leaf 0x1fe3c47786f)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0xb0559232)) (leaf 0x1aa2744c895)) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x10960b414)) (leaf 0x1fa3746d89d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xdd5b3364)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x13f84e)) (leaf 0x1fa3b46e87d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0x1b634c2d853)) (.fork (leaf 0x18e23c43883) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xfcdf225c)) (leaf 0x1b235469895))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0xd4da2246)) (leaf 0x1762ac4582b)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x13c848)) (leaf 0x1f23dc7a8b9)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xbbd702de)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xc214426811) (leaf 0x113e2026a)) (leaf 0x1e23a4728c9))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xe7dc8250)) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (.fork (leaf 0xea1942a835) (leaf 0x1458da)) (leaf 0x42004))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 62 [64, 58, 126] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 19 3 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 31 6 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(inc h 0 1 (by decide))⟩,(up h 74 [76, 78, 106] (by decide))⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 25 4 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(prev h 12 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 126 [118, 110, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(inc h 21 7 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(inc h 10 4 (by decide))⟩,(up h 85 [93, 69, 21] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 124 [123, 122, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(prev h 3 3 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 28 4 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(inc h 15 7 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 44 1 (by decide))⟩,(filled h 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0xf3)) (.fork (leaf 0x1021e43a859) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xec5d1254)) (leaf 0x2023045c841))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0xc057923a)) (leaf 0x1ba2844e88d)) (.fork (.fork (leaf 0xea15429845) (leaf 0x117e2826c)) (leaf 0x1e23b4758cd)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x1422744c895)) (.fork (leaf 0x15a27446885) (leaf 0x15787e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1015fb260)) (leaf 0x1ee35c69897))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xd85a9248)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0x13d8ca)) (leaf 0x4007c8f41d03605c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0xc216410819)) (.fork (leaf 0x106181) (leaf 0x14f86e))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xf75e725a)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xcdd94242)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x13a8c4)) (leaf 0x400788ee1d83a058070)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0xb4d622c2)) (leaf 0x1422644b819)) (.fork (.fork (leaf 0xa21342580d) (leaf 0x10ce12266)) (leaf 0x1ce39471863))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xe0dba24c)) (leaf 0x17e2ec4d83b)) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x13be704de)) (leaf 0x1fe3ec778bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 17 2 (by decide))⟩,(up h 96 [92, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(inc h 4 5 (by decide))⟩,(up h 78 [80, 70, 110] (by decide))⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 29 5 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 23 2 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 11 4 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(pinD h 36 1 (by decide))⟩,(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(cycle h [12, 16, 44, 48] (by decide))⟩,⟨(bitC h 63 0 2 (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 20 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 8 4 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(pinD h 33 1 (by decide))⟩,(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(prev h 1 3 (by decide))⟩,(up h 76 [75, 80, 12] (by decide))⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(inc h 26 4 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 13 7 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(prev h 39 7 (by decide))⟩,(up h 127 [125, 119, 95] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1322240c809)) (.fork (leaf 0xfa1ec3a85d) (leaf 0x14b866))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xf1ddc3b6)) (leaf 0x19a31442845))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0xc6d8630a)) (leaf 0x1822844c821)) (.fork (.fork (leaf 0xb215c24819) (leaf 0x11e635270)) (leaf 0x1fe3c4778eb)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x2023fc788ef)) (leaf 0x13a2644a893)) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x108609264)) (leaf 0x1b634c6589b))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0xdc5b1360)) (leaf 0x1722dc53837)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x13466127c)) (leaf 0x1fa3ec7687d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0x19a32c2684b)) (.fork (leaf 0x3104a08c11021441004) (leaf 0x1538f6))) (.fork (.fork (leaf 0x10ca17) (leaf 0xfbdf025c)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x123896)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x129e4c276)) (leaf 0x3ec3f87b8f21cc3585b076)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d80b) (leaf 0x11c888)) (leaf 0x17626c4981b)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1358ba)) (leaf 0x1f23c4748e7))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0xe6dc6250)) (leaf 0x1fe3045f89f)) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0x148e8a288)) (leaf 0x2023f47c8c1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 18 6 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(prev h 6 4 (by decide))⟩,(up h 80 [76, 96, 16] (by decide))⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(inc h 31 4 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩,(up h 74 [73, 76, 78] (by decide))⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(inc h 25 2 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(prev h 12 5 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 37 6 (by decide))⟩,(up h 126 [125, 118, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 21 5 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 34 6 (by decide))⟩,(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 77] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 77 [73, 93, 13] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(inc h 43 5 (by decide))⟩,(up h 128 [126, 124, 96] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x3906a0cc19021022)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x12b8a6)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xc357f2fc)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x11b62f26e)) (leaf 0x1fa3c4768ad)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x2023e4608b9)) (.fork (leaf 0x1a62cc4a893) (leaf 0x2b9))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x104e02262)) (leaf 0x1f236464859))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x12581a)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x13165b27a)) (leaf 0x1fe3f47d8db))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x7a0ec1682b)) (.fork (leaf 0x14624c42883) (leaf 0x173ee05be))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0xf95eb25a)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0xd159b244)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x13b846)) (leaf 0x1fe3e47b8b7)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0xb7d68236)) (leaf 0x3605c0a01322584a088)) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x134838)) (leaf 0x1da394718a5))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xe3dc024e)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x142e7e284)) (leaf 0x4007f8fa1ec3b86f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(prev h 5 4 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 30 5 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(cycle h [92, 96, 124, 128] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 24 2 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 36 7 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(prev h 55 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(inc h 20 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(inc h 9 4 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(inc h 2 2 (by decide))⟩,(low h 76 [75, 74, 80, 68, 92, 108] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 14 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 41 7 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x15e23c1780f)) (.fork (leaf 0x1fa1f43a83d) (leaf 0x14d86a))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xf4de2258)) (leaf 0x1b2324638c5))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0xca58d240)) (leaf 0x1c62cc558a3)) (.fork (.fork (leaf 0xf21842c819) (leaf 0x139842)) (leaf 0x1e23bc748b1)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b815) (leaf 0xb255d2b8)) (leaf 0x16e2644b893)) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x10a60d418)) (leaf 0x1fa3746689d))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xdedb624c)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0xd219424829) (leaf 0x137e6827e)) (leaf 0x4007e8fa1e83705e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x1ce38c33863)) (.fork (leaf 0x19226444885) (leaf 0x15587a))) (.fork (.fork (leaf 0x18220420831) (leaf 0xfddf425e)) (leaf 0x1ea35469895))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xd5da4246)) (leaf 0x1161ab)) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x12c6514a0)) (leaf 0x1f23dc6c8b9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xbd5732e4)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x114e2226a)) (leaf 0x1de3b4758e3))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0xe8dca252)) (leaf 0x1822fc5c8a1)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x14685c)) (leaf 0x5b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 62 [58, 30, 126] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 19 5 (by decide))⟩,(up h 100 [99, 98, 108] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(inc h 7 4 (by decide))⟩,(up h 81 [85, 89, 113] (by decide))⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 120 [119, 116, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 44] (by decide)),(prev h 0 5 (by decide))⟩,(up h 75 [76, 73, 91] (by decide))⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 25 6 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 13 3 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(inc h 38 6 (by decide))⟩,(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 32 [24, 64, 96] (by decide)),(inc h 22 2 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(inc h 10 6 (by decide))⟩,(bitC h 20 1 4 (by decide))⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(prev h 35 4 (by decide))⟩,(up h 124 [123, 108, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(prev h 3 6 (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 28 6 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(inc h 16 2 (by decide))⟩,(up h 96 [95, 92, 80] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 45 0 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x6604c)) (.fork (leaf 0x1f21e43b875) (leaf 0x1478de))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x12a824)) (leaf 0x1822e458841))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0xbf57723a)) (leaf 0x1ba2844e895)) (.fork (.fork (leaf 0xea1742a853) (leaf 0x116e2626c)) (leaf 0x1f63ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x19a31446885)) (.fork (leaf 0x1962ac4788b) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x130830)) (leaf 0x1ee37c6b8d3))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0xd7da8248)) (leaf 0x1da2b45582d)) (.fork (.fork (leaf 0x10218428821) (leaf 0x12de544a6)) (leaf 0x1f23a46c8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x13a2540e815)) (.fork (leaf 0x20220430841) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x12d8aa)) (leaf 0x3a06c0c918c31044048))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xccd92242)) (leaf 0x1ca2b452885)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x12363f272)) (leaf 0x400788ee1d834058070)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0xb4561234)) (leaf 0x1b22644b895)) (.fork (.fork (leaf 0x1961ac2d84b) (leaf 0x10c611266)) (leaf 0x1fe37c4f85f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xe05b924c)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x13b66f280)) (leaf 0x1fe3ec7b8bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(filled h 37 (by decide))⟩,⟨(up h 60 [59, 58, 124] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 96 [92, 88, 32] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(inc h 4 3 (by decide))⟩,(up h 78 [80, 74, 110] (by decide))⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 29 3 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(inc h 11 3 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(prev h 35 7 (by decide))⟩,(up h 124 [116, 108, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(inc h 8 2 (by decide))⟩,(up h 82 [86, 66, 114] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 32 7 (by decide))⟩,(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(inc h 1 2 (by decide))⟩,(up h 76 [75, 74, 108] (by decide))⟩,⟨⟨(up h 37 [45, 53, 101] (by decide)),(inc h 26 3 (by decide))⟩,(up h 111 [127, 79, 47] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 13 6 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 39 6 (by decide))⟩,(up h 127 [125, 123, 95] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x11e21c07807)) (.fork (leaf 0x1fa2043e87b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xf15db256)) (leaf 0x1aa33462885))) (.fork (.fork (.fork (leaf 0x14218410819) (leaf 0xc5d84306)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xf21842c857) (leaf 0x11de34270)) (leaf 0x1da394668ad)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x2023e4788e9)) (leaf 0x1a62cc49883)) (.fork (.fork (leaf 0xb212422809) (leaf 0x107607262)) (leaf 0x1be36c6989b))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0xdbdb035e)) (leaf 0x1762cc51893)) (.fork (.fork (leaf 0xea19431845) (leaf 0x133e6027c)) (leaf 0x1fe3ec5d87b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e04407807) (leaf 0x19231c24847)) (.fork (leaf 0x3105209411021441004) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x10613f) (leaf 0xfb5ef25c)) (leaf 0x1e234464891))) (.fork (.fork (.fork (leaf 0xd20c414827) (leaf 0xd2d9e33a)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x12964b276)) (leaf 0x1fe3dc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0xba56d2d8)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x111e1c268)) (leaf 0x1de39c718a7))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0xe5dc4386)) (leaf 0x1fe3045f8b7)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x144858)) (leaf 0x2023fc788c1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 62 [61, 64, 126] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 18 5 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 48, 80] (by decide)),(prev h 6 2 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(inc h 31 3 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩,(up h 73 [65, 89, 105] (by decide))⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 24 7 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(prev h 12 4 (by decide))⟩,(up h 89 [93, 81, 73] (by decide))⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 37 5 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 3, 71] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(inc h 21 4 (by decide))⟩,(up h 104 [100, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 52] (by decide)),(prev h 9 7 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(inc h 34 5 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(prev h 2 7 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(inc h 27 7 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(prev h 15 3 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 128 [127, 120, 96] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x3905a0ac15021012)) (.fork (leaf 0xfa1ec3585b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xeedd63aa)) (leaf 0x400608be1782e058040))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xc257d23c)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x11a62d26e)) (leaf 0x1e23b4728ad)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1f23dc5c8b7)) (.fork (leaf 0x1a626c4a893) (leaf 0x2b5))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x131832)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0xd9dac248)) (leaf 0x1e2304588af)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x130e5a27a)) (leaf 0x4007c8f61e83a06c0b8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1c628c31823)) (.fork (leaf 0x14622c42883) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xf8dea25a)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xd0599244)) (leaf 0x1ce2dc53887)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x126645274)) (leaf 0x1fe3e47b8e7)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x11b886)) (leaf 0x14226444819)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x10e615266)) (leaf 0x1ea3b4728e3))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xe2dbe24e)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x141e7c284)) (leaf 0x4007f8fa1ec3785f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(prev h 17 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(inc h 5 2 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 30 3 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(cycle h [91, 92, 123, 124] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(inc h 11 7 (by decide))⟩,(up h 88 [87, 96, 120] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 36 6 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 20 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 9 2 (by decide))⟩,(up h 83 [91, 67, 115] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 33 6 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 76 [80, 68, 12] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 26 7 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 14 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 41 5 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x12223c0880f)) (.fork (leaf 0x1fa1f43a86d) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xf45e1258)) (leaf 0x1ce32463847))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xc958b240)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0xf21842c849) (leaf 0x11fe38270)) (leaf 0x1e23bc768e9)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0xb155b2b4)) (leaf 0x1aa2744a885)) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x109e0c416)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x12689c)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xd219c24829) (leaf 0x136e6627e)) (leaf 0x3f47d0f41d83705e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1021f43085d)) (.fork (leaf 0x13222443885) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1822042083d) (leaf 0x12f82e)) (leaf 0x1ea3746a8d3))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0xd55a3246)) (leaf 0x3543a8570ac1562884502a)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x12be50278)) (leaf 0x1f23dc748b9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xbc5712e0)) (leaf 0x1ba2844e89b)) (.fork (.fork (leaf 0xc214424811) (leaf 0x11462126a)) (leaf 0x1f23c4748c9))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x129822)) (leaf 0x118a2f)) (.fork (.fork (leaf 0x105175) (leaf 0x14ce9228a)) (leaf 0x54028))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 19 4 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(inc h 7 2 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(inc h 31 7 (by decide))⟩,(up h 120 [119, 118, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(prev h 0 3 (by decide))⟩,(up h 74 [78, 66, 106] (by decide))⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 25 5 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(inc h 38 4 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(cycle h [46, 48, 62, 64] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 64, 96] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(inc h 10 5 (by decide))⟩,(low h 85 [86, 87, 81, 69, 117, 21] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 35 3 (by decide))⟩,(up h 124 [123, 116, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(prev h 3 4 (by decide))⟩,(up h 78 [77, 80, 110] (by decide))⟩,⟨⟨(up h 40 [36, 48, 8] (by decide)),(inc h 28 5 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(pinD h 16 0 (by decide))⟩,(conC h 11 (by decide))⟩,⟨⟨(bitC h 57 0 2 (by decide)),(inc h 44 6 (by decide))⟩,(filled h 19 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2042082102202402803003) (leaf 0x7e07c)) (.fork (leaf 0xf21d434859) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xecdd23a2)) (leaf 0x400608bc1702c050040))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0xc157b2f4)) (leaf 0x1ba2744a81d)) (.fork (.fork (leaf 0xea15429815) (leaf 0x118e2a26c)) (leaf 0x1fa3b4758ad)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1822e450899)) (.fork (leaf 0x13a2344280d) (leaf 0x158880))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x1025fd260)) (leaf 0x1b235c64899))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xd8daa248)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0x12fe5827a)) (leaf 0x3e47b0f41d03605c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x12621c42883) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xf7de825a)) (leaf 0x1151cb))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0xced96242)) (leaf 0x1131a5)) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x124e42274)) (leaf 0x1fa3e47a8e5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xb5d642c6)) (leaf 0x1b22844c895)) (.fork (.fork (leaf 0xba1442680d) (leaf 0x10d613266)) (leaf 0x1ce38c51863))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x12781e)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x13ee764ea)) (leaf 0x1fe3dc6f8bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(low h 1 [3, 5, 9, 17, 33, 65] (by decide)),(filled h 61 (by decide))⟩,⟨(up h 60 [58, 52, 44] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(prev h 17 3 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(prev h 4 7 (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 29 7 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(cycle h [76, 80, 92, 96] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(pinD h 63 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 23 4 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(inc h 11 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(inc h 36 4 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 65 [66, 67, 73] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 20 4 (by decide))⟩,(bitC h 36 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(inc h 8 6 (by decide))⟩,(bitC h 17 1 3 (by decide))⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 33 3 (by decide))⟩,(up h 122 [124, 126, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(prev h 1 5 (by decide))⟩,(up h 76 [74, 80, 108] (by decide))⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 26 5 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(prev h 40 6 (by decide))⟩,(up h 127 [123, 111, 95] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x11e22c0780b)) (.fork (leaf 0x1021f43a86d) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x12c8a8)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0xc7d8830e)) (leaf 0x1c62ac528a3)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x11ee36270)) (leaf 0x1fe3c4778cf)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x119802)) (leaf 0x13a25449885)) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x108e0a412)) (leaf 0x1fa3746d8cd))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xdcdb2362)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x134e6227c)) (leaf 0x1fa3d4768dd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c07807) (leaf 0x1aa34c2a853)) (.fork (leaf 0x12e23c44887) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xfc5f125c)) (leaf 0x1ae34c49853))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0xd45a1246)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x12a64d276)) (leaf 0x1181f7)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xbb56f238)) (leaf 0x3343685d09e1362484501a)) (.fork (.fork (leaf 0xc214426849) (leaf 0x11361f26a)) (leaf 0x1f23a4738c9))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xe75c7250)) (leaf 0x1fe2fc5d83f)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x149e8c288)) (leaf 0x2023e4788c1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(prev h 6 6 (by decide))⟩,(up h 81 [82, 85, 113] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 31 5 (by decide))⟩,(up h 119 [120, 127, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(pinD h 0 0 (by decide))⟩,(up h 74 [73, 78, 66] (by decide))⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(prev h 25 3 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(prev h 12 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 37 7 (by decide))⟩,(up h 126 [122, 118, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 15, 71] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 21 6 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(inc h 10 3 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(inc h 34 7 (by decide))⟩,(bitC h 58 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 3 2 (by decide))⟩,(low h 77 [79, 73, 69, 93, 109, 13] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 28 3 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(inc h 43 7 (by decide))⟩,(up h 128 [124, 120, 96] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x10a20c02803)) (.fork (leaf 0xf61ac2d83b) (leaf 0x15aeae55a))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xf05d9256)) (leaf 0x19a32462845))) (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0xc3d802fe)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xae14c23817) (leaf 0x11c63126e)) (leaf 0x1e23b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e23a4688c9)) (.fork (leaf 0x1a625c49883) (leaf 0x2bd))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x105603404)) (leaf 0x1be3746d8d3))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0xdadae24a)) (leaf 0x1e230458831)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x13e84c)) (leaf 0x1fe3f47d87b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x7e0ec1b833)) (.fork (leaf 0x14621441803) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x12e8ac)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0xd1d9c336)) (leaf 0x1111a7)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x128649276)) (leaf 0x1f23dc738b7)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xb85692d0)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x10fe18268)) (leaf 0x1ca38c628a5))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x128820)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0x1438d6)) (leaf 0x2023fc7e8f1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 48 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(inc h 18 3 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(prev h 5 5 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 30 7 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(prev h 24 3 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(inc h 12 2 (by decide))⟩,(up h 88 [96, 120, 24] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(prev h 9 5 (by decide))⟩,(bitC h 18 1 2 (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 34 3 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(prev h 2 3 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 27 3 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 128 [127, 126, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3205c0a813)) (.fork (leaf 0x1021f43c861) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xf55e3258)) (leaf 0x1b2344648c5))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0xcb58f240)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0xf216424819) (leaf 0x12163b272)) (leaf 0x1e23b4748b1)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xb355f2bc)) (leaf 0x16e2644b817)) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x10ae0e41a)) (leaf 0x1ba3344e85d))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xdf5b724c)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0x1d21e434829) (leaf 0x140850)) (leaf 0x4007e8fa1e83b06e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1021f43c875)) (.fork (leaf 0x13623c45883) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0xfedf625e)) (leaf 0x1be3646b8d3))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xd65a5246)) (leaf 0x1622b45582d)) (.fork (.fork (leaf 0x1be1842f81f) (leaf 0x12ce524a2)) (leaf 0x1f23d4748b9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x11d80a)) (leaf 0x13a26c4a81d)) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x11562326a)) (leaf 0x1da3ac718cb))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xe9dcc252)) (leaf 0x1822fc588a1)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x14fe9828c)) (leaf 0x60040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩,⟨(up h 64 [62, 60, 48] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 19 6 (by decide))⟩,(up h 100 [98, 104, 108] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(inc h 7 6 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(inc h 32 3 (by decide))⟩,(up h 120 [118, 116, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(prev h 0 7 (by decide))⟩,(up h 75 [76, 91, 11] (by decide))⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(prev h 25 7 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(inc h 13 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(up h 52 [60, 20, 116] (by decide)),(pinD h 39 0 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(inc h 22 4 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 10 7 (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩,⟨⟨(up h 47 [48, 15, 111] (by decide)),(prev h 35 5 (by decide))⟩,(up h 124 [122, 116, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 78 [77, 74, 14] (by decide))⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 28 7 (by decide))⟩,(up h 117 [118, 113, 101] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 16 4 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(inc h 45 5 (by decide))⟩,(filled h 31 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x273c70489d09c83390471d8e3f139627344da89b71c8625744be8cad135a39164cd8851133932b665689929c8726dc4da8953108e255271fce3b1c7e258a71dce3b1c62253271dce3b196a24f271dce371c7624b2720ce331c8138de7198e37123538ce7198e35120d38ce7198e3d1c5e23c447988e911d6236c46388c11046230a720ce411c6e38ec71f8e31196a26cc6568993136226744cd891b125a24f44a6896312fa25744af895312aa252c49d892b1232244448980f309f61fd2656ce3f1c6638d471b8e3b196a38c46b28cad1c722584478897b120e265448d8977125a257449e894c9c7f38fc718894e9c7f38fc65a893e9c7f38ec71f892e9c7738dc71d891e9c6f38dc71a89089c6f38cc71b88f69c6738f471988dc9c7b235470188d69c7338e44c14e419c8238c465a8e3f1c7638d471b89971332260c6b2897b195a25844a7893f125e247c48488f51c7323a441588ea995b260c4a9884512a935964c18969109225aa720ce411c7638fc7188cb51c6a38cc4bf898112d225ac6b28909123e24bc49f894f12c2258c4a9894d127a24b448d8907195a237447880b911d132b646a8cad11ad359671b8e3311ea23dc47588dd1aca235a720ce411c6232d471f8e3b1c6a38dc7198e2f12ca259c4a9894f127e24bc48e891f1222242447a88f711d2237c00b88c1118d38ee71a8e3b121538d647f8e05120139067188e4112a138c64a18e0f1289390665a8e41128132d64998e071269390671f8e41126138fe71f8e3b1242248c488890b11fe32d44804e419c8238fc4924e419c8238c44874e419c8238d447e4e419c8238e44734e419c8238f44694e419942327c45f4e3f9c6238ec4864e319c6a38c447d4e359c7238d44724e399c7a38e44684e3d993e327445e4e3b9c6238dc47c4e319c6a38c44714e359c7238d44674e39993a326c45d4e379c6238cc4704e319c6a38c44664e359936326445c4e339c6238bc4654e319932325c45b4e2f992e325445a4e2b9c563182716cc5f1c57202462e4e1f9c3e2d1a714ce1f1689389e70f8b429c4b387c5a04e239c3e2cfa710cb3d1c3f200459d4e1d801221f40054e1b801221ec0054e19801221e40054e17800a21cc0034e15800a21c40034e13800a21bc0034e118012215c0054e0f800a210c0034e0d800220f40014e0b800220ec0014e09800220e40014e07800220dc0014e05800220bc0014e038002209c0014e019016200c40e4dff9012200440d4dfd9006202c40c4dfb9002202440b4df98e0e002a6fbc705001537d6381800a9be71c040054df18dfe002a6f7c6fd001537b637d800a9bd71b9c0054de98dca002a6f3c6e30015379636f800a9bc71b740054de18db6002a6efc6d90015377636b800a9bb71b540054dd98da6002a6ebc00b0da200226eac00b0d9e00226e9c00b0d9a00226e8c00b0d9600226e7c6ad000d373635580069b971aa40034dc98d4e001a6e3c6a5000d371635180069b871a840034dc18d3e001a6dfc68b000d36f634480069b771a1c0034db98d0a001a6dbc683000d36d634080069b6719fc0034db18cf6001a6d7c679000d36b633b80069b5719d40034da98ce6001a6d3c671000d3696003866f0009368e003866d00093686003866b0009367e2c880029b3b14fc0054d9b8a7a002a6ccc53b0015365e29c800a9b2b14dc0054d938a6a002a6c8c5330015363e298800a9b1b14bc0054d8b8a5a002a6c4c4a7000d361e25280069b0b128c0034d838942001a6c0c49f000d35fe24e80069afb126c0034d7b8932001a6bcc497000d35de24a80069aeb121c0014d73890a000a6b8c483000535be24080029adb11fc0014d6b88ea000a6b4c4730005359e23880029acb11bc0014d63879e00226b0c3cd0011357e1e580089abb0f240044d5b878e00226acc3c50011355e1e180089aab0f040044d53876200226a8c3af0011353e1d680089a9b0eac0044d4b875200226a4c3a70011351e1d280089a8b0e8c0044d43874200226a0c009073e002a69fc009073a002a69ec0090736002a69dc0090732002a69cc009072e002a69bc353000934d61a880049a670d3c0024d31869a0012697c34b000934b61a480049a570d1c0024d29868a0012693c3430009349619080049a470c7c0024d21863a001268fc31b0009347618c80049a370c5c0024d19862a001268bc3130009345618880049a270c3c0024d11861a0012687c30b0009343618480049a170c1c0024d09860a0012683c0050606001a682c0050602001a681c00505fe001a680c00505fa001a67fc00505f6001a67ec2e7000133ee172800099f30b8c0004cf7838a000267ac1c3000133ce0e0800099e306fc0004cef837a0002676c12f001133ae096800899d304ac0044ce782520022672c10f0001338e086800099c3042c0004cdf8212000266ec1070001336e082800099b302140024cd78106001266ac0810009334e03f800499a301f40024ccf80f20002666c00100ee000a665c00100ea000a664c00100e6000a663c00100e2000a662c00100de000a661c00100da000a660c00100d6000a65fc00100d2000a65ec00100ce000a65dc04d000132e60258000996f01240004cb5808e0002659c045000132c60218000995f01040004cad80560002655c029000132a60138000994f00940004ca58046) (q (ReplayFast.packedGroup 6 0x1ff47ebc1d10ff53f563fd85b7111a16ba7e9c5710ac2072c0db4f879f0e02ac0624fd181aa03746fd4fcf8ffa08a466c822c9f9b055c0a58dfe9f971c6c3908f9d887a203a7c3cf87018620fc7ce4fc984c217943fe4fc78a460d9c7b54fc58bd21fea7e1c06301ed3f0640687e30eb21e527dfc80d0fd21e527dec62f0c663d627ddc7ff023e08fc13f4fb98fda1c6c3da4fb781ce3c9c6fd4fb5846e04e47364d0f901e20143f986251a1e39d4731829907c60fe2659c80705aa32cc16f4fb382a205544094fb18bc618527d7c7fb1f06081c054815110253eb63f9846d1102119276aced50ed21fea7d5c74d11261d127d4cf5d0e8a1d1c3758fa78e1a38027d2c2d5100d3e8e3a5889f0e8d3e860b08dfe9f3f14743fa4f9d812637ea7cdc8110f3e1e9c407841d0ff93e5e7cb880e9f33203c3cc8f978e121ef27cac79310193b5676a83ff10193e4e08087f49f23373c6fe4f8f901a1a6c7b64f8d8f1620327c5cf5d10213e2633288069f0f031441080c89f0b0bd41c54f83840a1fea7c0c41510193dfe11587fc9cb304ec72c4f7d8b32167c3fb813b035d3dee403829305a93de62cc86189eef20443f2875b0bce1f627bac80705de0a3416a4f73900e0b5c43682da9ee31fd428c88830a2d3dbe0d781b919ce356c6ff4f6d901a1bdc3c54f6b81ee1fd27b4c24f04b620443fe879d0fb13d9e408879d0bc61f843ec4f6588821c6c4074f63855620127b0c7f50a32222428e4f5f87b610f27aec72d0e5638027adc2030ff53d6626e84e310293d5e2cc860e9eab1fcc246861d08c53d4e0b887f69ea31a6c1a088049e9f08043fd4f1b9e361fda7a6c7f3104a006c3f94efd8d763bf27a2cf4517c13d0e7a18c2e9e973d145f14f499e8a2f927a3cf4318613d165ee8e1517bd3d0e6158e1b18593bce2b38ef29e133c245fa4f419e122fda79fcf0917f13cf677c8e649e771fdc0e58e649e7313847938efb1c2a37ea79bc5e30c2d3cd62ec87fc9e6708243fd4f0b8b7e1fec78587f89e631b0435f880f06da201a797c3e50ff13cb615888049e57100c0f24f2982e61fda793c4e701da1ff2792c7ff0a46183a791c2af10093c8619a832b1bf53c7e38f87430cc23c7619c88049e371be40b94f199d721e2c6f386f11c013c5e19983291bf53c563ff87e50bce185a739c7fd0ff6168c7394f138a46183a788c18b07aa06c2787c1b9043639b2786c7f91e1707447364f0997e2385c5f94f0787d61fe2762c5711d8935763ff812304fd35566aa8d5d036d355e6ab8d61036d3c161df87f69e071e444064f018e8a1d0c6f48ded1c013bfe3f98091028a006277ec7290f693bee35886b71bf93be60e787f69def1d4435a867c9deb1f5c4084ef38ac23802778c05b0fe53bbe3c788ad0f153bb66688ee31a1a0e22772ce190e2a3b926e3c8110fa6371c3ec4eeb891a1952774c6950d1a37f2773c36506c21ed2772c6290dc13b8e1c583891a3e349c6fd4ee18fee0ef476fc03d02dd3b761c7886d07153b6e12782611cd53b662b1856b1c013b5e23587f29dab1d744084ed3806602440614ed187ca0fac767c7bd101d3b360db8ecb8306062c6ff4ec9807a2012763c063100d3b162ba81871c02386c6ff4ec386620c9c6fd4ec18e5a1bac3a54ebf8ff6055c1034ebd8ffe046c3074ebb8c1e1ffa75cc80d0f22229c3c74eb78566201275ac3f10ff13ace6498ca29caf395c5de4eb19cae2eea757ce5717713ab672b8bb69cab39545424eab9caa2a0a754ce5515013a9e72a8a7e9d4b395453e4ea39caa29ea720ce41142d390e7218a029d43390c5004e9f9c8627fa74ece4313f93a6e72189fa9c1338244ed4e999c12276274bce0913ad3a5670489d49d2738244e94e3f9c7e2722748ce3f138d38ee71d89aa9d1f38ec4d44e379c6e25d2746ce3712e5394e72989589d17394c4ab4e319c622522744ce31128d32d665a89389d0f32d449b4e339c6624a2726ce4d122d3a1672689149c6b38d44824e839c6a240a71ece3d11b53a0671e88d89c5f38bc4644e7f9c5e231a73ecc95116539ee405876a9cf3200c3264e779012108273ac801052d39ce40481e29ce320040084e6f9002003a736c1ef0ff139ae30b87fe9cd3007c3f94e67840e1fea732c1770fed398e404880d0ea60fd2730c65f0e5e1d3268ac3891a2a0e3272fc805051a0bbc1554e5d8f3a1ee272dc71b0e3a04e472cc1cb035d395e5d98e0d1769395653b8e0b14f132b654b81dd153138fe71d89af1c7e32b2727c0ad015e1fec6fd84c31c2637f271dce371c76393a71fce3b1c7e25f271bce531c6e256a71dce371c76257a729c95312aa394604787f5097202543f94e4f92f2263c4c88d6512e538de71b8e31129538de71b8cb5127538de7198e37125538ce7268e331231393648889131c8f01943fa848f00c21fca720ce431c822812721c9f71c2227e2720ce411c7e38ec4f989df1c96390c4c9897b12fa25a44ae80b712a5390e7048e411c6638dc65a8e3b1c6227cc72589f513b639244e389ad1c8624644958e471276252c4af4e4b93c2277c42689829c9327844ef89b510a626da723ce331c6e32d471889e113be26b44d7899b133a263c4bc8e43123224ac49d894b12b6254c4aa80ef09e61fd2721c99d133627844ef8911122603c427a87f49c83382472089dc9c13) (ReplayFast.packedGroup 6 0x456600e87f2a2af05d43fb515582de1fda8a9c5b10ff545463c6880ca29f1e54406514d8bb61ff28a5c5af0ff545262dc87faa28f16dc3fd51458b661fea8a1c5150fe945063da880e9cc7398c407513f8cb6201a89ece110a8144ee70784a89c9f028c72751399c361ba289bc647100944d670a8322a267089c3fe51318c962012897ce190dc144b623287f2a2571edc4074e7b9daa39ea703ce0700f544a614087fea24f0a143ff512585061ffa777ceef1019448e13f87fea243145c3fa511f8a261fd288ec51b0fe9446e23687f2a23311a43f9511781f61fd288ac0fd0fe9444e07f87f4a2230b64403510f85be201a886c2dd100d442e07c87f4a21300643f951078c8a2012882c649100937ae32188049bef37dc6f5510385ea0bbc3a186f310093b160c98ec4a203075c2d187faa1ff08f40a281aea1fb1bc47ca50fb8caa201a87cc091006a030a87bc0a1015637ea87ace130cf943ce12787fd0f3a2042836c72f0e6220526f5cdeb20d941de2898f9f1b4e371483b50f19c360eca877ce0b038d43b62b387110b1d38f671e88eea0bf417c54550eba0be2a32874d05f151d439e56d8adea1cb2b6c57050e395b62b72870cb03160d437e5818b08a1bb2c0c5825061a0c22c5a86dd061163143668308b14a0bb41745eb505ba0b62ffa82cd059184d415e82b8c36a0ab415461f5037a06e3192829d05318d93c1e7838c7ea1af417c54850d5a0be2a4a869cadb15c5434656d8ae4a19f2b6c57350cd96062c2a865cb03161943265818b0ea18f418458d50c5a0c22c72861d05d17b1430682e8bdaa17f416c60050bda0b6300a85dd059185142e682b8c38a16f415462050b5a0be2a52859d061163d42c67838c809c87390c50a50afa06e319a856d05318dd39067208a2ca15715b42b28e00a1530ed40ab8174a14f349468b80c89d8f1c7438c8ec70361429638e87191d8e06ba851c05b1edd428631187170dc1427e22b84511029427601e803f0c85426e031909987b606ba848c7f7017a424284bc7fd015607e484acfd10455424e3fb80cb212307d40bb508f9d6a0f943c5508d9e5e3ad43c5508b8cd241a2844c71b0b321d0a6d9c8111b6636dc3eb50878116030a842ccb91025420e38d859b0e853cee4168f3aa103072c3fb507f8eb63e527efc7f51c8e12447ef507d9c8e41ec7cf86b320ed41c635d9070a0f7391c0318512a0f3025c6fd50779b0e37f283ac24f050541ce70d8e00a0e31c643e0506f822603246708286a0db364c700506b8e32201a834c1230711419e6fb8e00a00b20447259004a0cb35f479a50639afe360c79a4e91822e02340614e3f811237ea73fc4df09ca37f27bac80700be3dd2717c4670fe5392e12d85f10ff5382615a82bd102538d678287f7039605ba726c7f51f8a03f4724c0e11bf538e671c898a9c833904721ce431c9238dc7298e31196a38cc7268e351c7a23bc4748e0913de277c74680bd12d139267248e3b1c1227bc725898a9c9338244f88e9913de39244e14e399c723594746898c9c7338e471e88ef1c6a39347198cb51c62394c6b2896e9c7b38f47178e7d116222bc73f88c1103e230a704ce091c7e3a3c4ce899b1d2226d442889b6a0bf2a1c77c8a88a0c341843fe905f0ffe2c4c12a8b10a0c3204458985ef1621417e5898fc9162141765e98e1317a9416e82d87f517fa0da45fd505b97fa3cc45fd5059984638646125057986a3c1461950559876387461e4f0798fa3e6c63d5037a06e20347838c62a06f318c81b8753101d414e6348c6b1dab3b544085051895a37f2684c7f501f603dc4208d08a09f1bdc3a64d0987120e3468a8d09209b34c46fd504b8ab22052824c15b02a6204a823cb490c3e2d2a822cb5b16ba18e43188814a08702940548812a0831fd46838d051a0208e47f7503f828a06c281ec80d100a37f4774878d1b7a19127c3c0331f0d3f8e28285071fc540ee3fd8d1f1a3a07fa81ac5b50ff540c681890350fea091c3fc5035a06237dc6f98f890e9a37e481a8ecf2066201c17788050dee3c1c406503584921fe2818cf89206237dc6f987470e9a3be437b88050fee3c1481a903982721fe281bceb518c540d63fb803d02dd40ce40786bb1fc940c66fb8df31f121d1c3a68f051bf220340938ef9206240a42ff9004a0632034817843f1e0e3b3a817c80d06761052816c22d0ff940ae66c8dfaa01b023480650298ffe111413f5027829a052440950258fee04e41f690239f9a05d2810c14f02be37fa7c4c2f51f11407e1eb8dfea03b1fe473683ef03aa37ea80dc139036d380e7018814a03311144069007a00e204280bca07028e282280ac1b9106a06da7fcc0631ff1404e782874aa0230d6c1af8dfaa01f0ce4806c03d0185402e23187f2a013093c12a88110ff6401e3ad8ffea00b204476a8ffea0071efc4074f058df23c1440650019c6a39327f4c7f500b63fa27ffc7d910213bde3138ef69ffb1fe40e88fb49ff72d243158b4a9ff3201c723805b0cb23fde30e87f29feb07244094ff386f60c941c84ff183a239b27f7c7f51fa237ec04480fc9fdb1d1c17c8fa310093fae25d84bd1bf93fa604c8f6a9fcf1f6c4084fe58f72203a7f1c657100d3f863ea88109fbf3dac04c87f29f8b1fd404480d701f93f267e48fc49fbb0fac1f28fdb8f76203a7ecc5e30bce))) (q (q (ReplayFast.packedGroup 6 0xdfc40951c996da2da48c391c4a38f1bac3ab8f94a38b2e045be8b971726470e72991c19d462f1c5e2918b1cfa305c74451bf8bce20428dec17b1bfd46ee40885e30ff946e63308deaa36f3be43fb8f3d105a455a8dace4721f546ce761838e9be344fc6f890faa3632ddc5c851af96ee2e328d6cb4f16bd3a1e7438b649c4b2d3c5b250c5a18a389286cd0d91c4938868628e20a1cb43647104f099e1243928d5caad21c9438e78490e2a3532ab487150bda17a2a7282fd05f15393d1e7a38a4a9c6728cc5255055946629427a0ca0d143d42e685c8a249d3728345125037a06e3a6a749ce931d3543a68748e879d0e437686e90c5a18a3d267a48f099e123d0485ed0bd1e873d0c7a3cf4720af415c85cd0b9206e4152850c6f3214140de71c9036a0eb41d43ff4fb99f72203a71ece3d1c65463e71e918e9c6f38f471b51919c7a4642874ce3d21d13a1e71e8e86a1bb38f486e50c59c7a43127a4ce3d1e913c2671e8f089e8338f47a050bd9c7a42f27a1ce3d1e853d1e71e8f46a0af38f482b50b99c7a42e282ace3d20a940de71e9036a00338f480050af9c7a42ba71cce3d1c71464e71e91929d1b38f474651a78bee1dba8d2c6c90c9d468e36484f0a3431cd42a7519f8eda157a8cec26b0899466e1f18196a3330f8c009519787c60a628cac3e307c138ee20183f69c6f38dc71d51919c6e26928c9ce3723253a367469190a31f3a348c75001a0022682857d0af134138ce71989a0a32740044d35191a15e269a8c7ce33134d38e67198e389d0b3a1464450b1a162321a8c6ce85190d38ae6288e2a996b314c65a517d98a232d285dd0bb18913a267448c48a18343048be4e319c6245f28c5d0c1181d46267188c0e9caf2e7472b4e8b973a3a2a8c3cb9b1d1546165b88b84a3072dbc5c250c996e22e1a70fce1f16b1435e86b8b58a19f433c8645061a19e4182859d0b320c146065538abca16f2a9c55f4e5594b6395274cca5d1ca93cfe52e8f3e9c8339045214e8f9d1e3a6271dce3b216d45fe74790b6a00340044c34e339c66261a857ce33215d3a0e6458c8c9d03230474050ad918242b282cd059188d430e8618e82a2fb430c6084e7da186302a82ed05d18113a0e82e8c0c9c6738cc4b74e379c6638da800ce33200142c663c90b09d0b31dc8584f0798ea3c1a715cc5b1c5532d662c8e2a9c5b315c71650bb983a42ea744cc1b217543065e590c09c632f248604e579762395a745cbaf1cad3ac65d68eb09ca72eac7584eaf97523aba751cba71d5d3ab65d28eaca1d72e8c75650e9a1d22d82743ce8716a143a67438b4c9c3f2ce470f50d7966e387a714cb351c5143565998e289c4f2cc471350b5965e389a712cb2d1c49388e5958e24a1bb43747114e21964e388a743ce871c4143767438b28a1932c04864506195fe4322865cafd2195436e57d90caa19b2be486650c795ee433286fcaf521bd438657990dea18b431487050d995de4382743ce8721b143167438af0a19f2b6486750b395ae433a868cad521a13d1656990d0a1a72b448694f4b959e434a872cacd21c9439e56590e49e933d2487350e3958e439a743ce8721c53d265648e879d0e2aaa784caaf1d0f3a1c54d4f419d0e2a7a72aca731ca93cfe53a8e549d5729c4755505b94de3aaa754ca6d1d5142fe5358ea89d4f29a47534ea594ce3a9a85ed0bd1d49417e5318ea49d0f3a1c82f50bd94ca3a1e7438a489e872934743ce8714613d1e51a8e879d0e287282bca211d0f3a1c50550b99d0e283a750c9ed1d413a764f58ea09d3f27a474f5055a0aa3a7274dc9e51d393a1e7438e9aa0ab3a1c4f34e99938a3a6285bc9c31d313a5e4e08e969d2b26fc74b5037a06e3a52749c9bb1d293a1e7438e92a06f26f4743ce87133d38e674389a29c6f38dc71c4e8d9d1a38e2743ce87130942be4c48e879d0e25b2800ce8712e138f671e90009d67323c759505399223aca740c8af1d0142b64588e809c5738ac8564e2d9c5a414a715ce2b215d38b67169036a17742ec85b5059a0b2415285dd0bb2171416682c9056a17742ec7a35059a0b23d0a85dcc212175416660f9058a183430485e50c3a18642fa82ed05d20b543068608f3ea187430c7a0505da0ba3c22860d0c117dd430e8618beca0bb41745f550c1a1823d22861d0c31e95417682e8f44a1832f4486050c3979e430a82ecbcd20b938865928e20a193432485950cba1964312866d0cd218d437e86f90daa1c3438483050d9a1b22bb486e50e3958a438a72ace5521693aae75590d49d533aa486b4ea79d4e43a2752cea521d5417e82f8a611d453a6e4f18e9a9d2726e47494e339c66394a743ce871d1538ce7198e309d0f3a1c7444e339c6632d2743ce87124e3a144768e829d033a0473e88c49a1f1d4c75a880ea0fb018c83e509783ea425a850c54721413f1e2958fc69e333c6440650a9a1521fda7efc4931fbd41d61189074a14b1c6c8525019888e406277bce131ded3ed67da87f89cbb39744074d499a92343a734c6170ffd3d367a68e68a2f7385c1aa51799c1a0ba270ece1d07a145de11787fca2eb08a43fe51739c2204c28b8c2250ff945be2ee87fca2db18543ff4e0b9c16164a8b5c6130ffd45a630887fea2cf174c3fe51658baa1ff28b1c5d70ff945861568804a2bf1f4c408515d8fa220428adc5190fe9) (ReplayFast.packedGroup 6 0x403c40286f724d2453c7a886951da61fcc92387fd249206dc41a871d22ce201a6bac7f9027202348528e6d1aea040c0dc8f0f19ba33646764d759c8e018c02d88070fe61aec936880522cf198430e90fa9ed31fe4406880f21e63da472d8d0f1d9d3da64068d0f101e093c3fe90f31022392c406924b20e23b3c403925b0eb2499439b8f689ff31ffc0e5880d101e1fd408b91271022392c93587fb112e1fe409c808d1fd2429488a8f6b0ea639b43f98cdd19b2018c10788070ffa1e742d190071dea400c397872b0e5a1cc46e086b524da201437b92690cc218748a78dfd1ff23d4427580c90186459c260803f1aea452c8828d931bee35ac70c8ced036e15dc2bd8579234a467c73c855d1ab24082676ccf519da098c7398f2b04cd49b619c900ca4d71fd408b87f50ff204e40468fe91ed639b43f9806303e6201c92180c9019620147a886f70cc2187484e5269901a1a347e05267900e44447d2828924b949964088db31f81498e3ce8fdaa497492c407526183ae07448b2525f83ae074479a525d8152029470490f6a4a30f546ff524da49a1fe292dce4700c6017c92d87f4a49f1acc35c9254a49b1ffc3fb81cb101e493489388111c96493c92890f324ae093c3fe880f21e604e40e58fdb1d9e22948528e5b100e1fd4723805f24b71acc35c9259a4aa1fca92bc811101a1d646d98f02a4ab1fd46fe8e7f095e3e7a929c0c924863e3c40252518fee493c3ff8811027220343fd875b1e063e544508805007a38d2927cd0f1019493609187fea49743cc7ed5249841a3ed2923c7f5101e39fc8a091211c8e396a922c3391fe60e441ba8dfaa487032441480caa48302440a28e6ca47f116c89d523d9cfe1ff46fe81d109c23dfa91dc4e909c237f277fc7f3006a0a3402f8efea4731ff40ec9237830640b291ac2ef0721360e8a98d83228d48ce8be918ca4632d241478b4aa45f291c0c68a449aef20443cc872b203135f66be8d77206948b609c91b6a4571fd47e89114a453178c7ec87fd04c2399a913c13d02663f348f18f52a44b15d42b88e009a4b051c3fc4e5f806e397a668c7f90ff6106c0e88e6d07da0fbc7e68f331cce33446928dfaa44709e475d52218fea39fc7cf521f8fea39fc7b050ed91d200fc475503b9436056450c5215831248528eecbc11f122efa90bc0b5016237ea908cf890e85483e4ce80df133548667c18d511e653b963fc83e50a461fd41b3852b101a1fbc7728425243216643fb8811101a1fe43fa8fe90b1a1fcc2a185471eba3fb49078089242148662128ee5101a1fbc3fc85230fea0d9c447852b1f36051c3fb92191f1210a475a83ed07de47a440291d9242e0bdc176880710224774027903b21da167c6ab8f3b243e1fea79dc811101a1fbc3ad8f770e763e52876c3ed028e1fbc7cd8e6b21da072c6ab90251f9a3cea81dcd2f0fea0d9c8df85e31fb21fec3fe82612075487e7e691b6a4273b5c22791df88aa41b278cc5430a8e3d7290cceb5243143b640887ef0ff61d6c7bb90411eba47dc6ed8742a083363c6c59146a3b7476c3a54d919b223b5a772cee50b3220343f787f90a461fd41b3888f0a563fa43f98eb5084a47a44029217100e3f7c38f90410ffa43b42c785611e320cf426a84cf0712402c7c4862923be1d0a820cee50a4614ac3fa8367084a223c40687ef1d6a47a44029217100e1c7c8ec8d2f0ff20fbc7f487f30b323e6c8208fef241e0de41bb8f8905ee1d0c909804f01b2445a90ecf8905de1d0c90dc6f7100947e66ca91529dcb20343f787f90a461fd41b3888f0a563e6c7f487f7027210a475a842507de47a440291d91a5e485c403921905da0bdc772808903d237ec4088d1f06f234748ee804f24263e543ad91f8a3bb47740d787fd0b3e072c79b4ee5911e20343f78eb523d22014291852b0fea0d9c3fc8fe90fe61fdc212921905ee0bb490b880723b234bc09c8f9b222a3dac6578cdf1022484c8478f951dca1354267875b24161fec7fe8e6d203a1ff47ec910106f645347f08d9b1eb9484e408888f101a1fbc8f488050fe61fdc29485210de23fd43fd875b1eee3ae4398872f24263d7290cc7f506ce47a440283390711485e3fa806305de342290ac04f0361484e26a84cf213e482a7facf0502723ecc78d915700623fd2908d1150ff204e47f487f3101a483c66c8e6ca41f1fd41c4838d1a2a34246978dfb00c60cbc8dc8806a41b3f347a7520b8fe638bc443911aa4131d6c81a5207900a11ec902c61d1bd5480e37786f51c0148067288099201547fe3ad87faa0a312d482851fda37e39aa8fdcf5d0e9947e63fd8fb31eb547de408870b0e2a38047ae91f58e8a379c7ff51f38e1638028f8cc0523a6301a8f7c139035d47b67c68de71e0547ae1f68fcca3cf38047ae91e6a07740ec7f751e9901a1a647b6503b8ff60de47d9903aa3cf1d5c7ff51d38d8a474a8f2cd251e65478e1dd83b71bfd478662687331895477e3758e00a3872e045be8b791d162e645ca91c29c17365c22b8d9b08a2427c8368e0aa3bb445c11181b110b206ca8edc8a30e89466e8cd8422a3b30e3c434838ca3af198440350498fce3d743a351b399be033c8d951b9900a1a64402861d0dee11ec8dc5027a04e41246ff51d59e6e1ff28e9c6c31bf947460e58286a39f1ff4762914ca39b34bc6fd51cb86fa)) (q (ReplayFast.packedGroup 6 0x203c38d87ff22fe1fec091880d234a448c8418f8907123d447df88971f194696407924d0fee1ffc3fc92750e36450435d88071d9e370c8bf87fb0246203413788111c961d6c6ac87991f7e1ff47a8825304a23b4c3f9848b234a394404b80871c0a201477490a124f23c647d5915f0cd2364c1c852798fe63eb422d8d811eba49e43208faa9c0b021c04b8ed30fe62044403803d05de4914062839122be347c78c8dfb1a5a452c897862d221a20d4887514b8e661ff47ae8e11027233641ea818b1c3946967a88ed30fe6122c3fd88110eb6403c06480c3100a00fc01c802d0d1a3ba47308d470982428493c81411e32150c7368fab0e96457c70081dd0cce19a42ca91a522960e4470285570d8e205293cd11b24f236248a55279a016446c31f8d9723f5428670c90a0a4ef1bac3af8f94a4eb1fd43ff8123011a4454407871b102235643fe820f1f6949ce7c68897229d49c66fe926f8c4243d2795c05300b2204a739c05100ae204a6acc80f1cf31e74767513d8b4a44f28bfc80f21e63b3a8e1c0af1bf543ee3fa8e510122447c24587f2a33f3edc7bf4d6b85163e928eec70f0e4a38027fcc757229d49ae7258810a49b2034687924ca4b7156c92d524d8ffe20343fb924d0ff23b2409281cb224e204493587fb0eb62b0480b8e4302722aa48f08c711906414c741918d1c9643b44ef8a5f1646260c407914f1f2a3d447fc8be71da628bc7208c1323ba31548be8d6b195a48bc85c919f1caa311476791810f3a2bac85990fb2386201c5d088351e220f640dc92490426060c043808d012e266c66c8dff1a9226d46fb917f2322459c5b98b491d3a3a5451b90d714263a7c5278a2b14223a9451f8a291542295c51d8ab120b6294c8738aa5217e438455c8aa31c463d1455a8b5321b63d2c86a90c716ae42d48c28b5516da2e04745918aa3871ffc92681250fee072c893880d102249ac3fd875b0ff23b248a78f511f2a3fe47698e4b1ad604e485c880f233e1aec8a05167a3223a5474f8a1122cd43ee128919f04a61fcc3fc81390396203c0db81af196249240c58183010e025c66c88051a9243ec4038059238543ee72386bb0cc2187487d82d100b20e44409837706e237ea8cfc2530ff204e40e5880f0e3a1c6472d81b7100e32c467a80590316060c66c8d492387204c175839119fa443a85cc02d018a32ac73251a59026472c17583909ad7204440787fd0f3a35aa764c1390dee3b2471a526b9022392c40790f3049e49ac6878d6b901e3f6c7678f9709ee1c4c6ba4de58fe618746c88f54a4c7498c407511d811a3daa8cac75b102139ee5c582bf171144f622d913ca34f17d48d38e7a9b17391c03191429a8f12bc25b8dfc9cbb1ff473f8dfd0b4e45ba6adc45b1f59491e68e8f829aeb204479a91631b32479a7b4cfad100949363ff924d0fee072c7b48123224d3da63ff81230ff2405c721813915523fe43ff81cb21da278452f8c71101a414c5918c83101e204474191e11c9646347b487fb1582225c5178e411aea26d471b8e9d142628ac51f8e99248e06bc72d81b91ab6311462a917d1cba1aec6098807174247741ec8d47195a48bc92482170426060c8c08a57010e024404b8aeb133633646ff90b320b637dc8c88d0f100a2dcc6a48aa51d2a1bdc5a48ab91d3e453c86b8f4514223d4486d8a2917ce435451d8b5714a6461485f8aa3156a3d2c86390b516aa2db45c08d8a9a8f204440787fd0f3a343c7674e5d988a356c52f87f9202e390c5178e4113c243b44da8e371d3a284c5158a3f1d322b043ff8e4b02722aa40e5880d1646203c72e87fd15d632b491792490426060c8c08a571ca2021c048809713363364859905b0fe646446878d47100a2dcc6a48aa51d2a400c6ff8e630dee2d2455c8e9f0f321e6c70d83f923ba37dc8a790d71e8a28448ca8f511dd2436c51483df17ce304c86a8a3b16ae294c8c290bf15462ad47a590c7216a2d545b68b81223a12345d08d8b9d16462c5a98e2321c2439c5588aa11d4a293c51b8a232043286c8108a18a3172da45be8b991ca62f1c8c58e89182e39f45e28ea317262e545c58b8916f20afc5b18dfb16ba0a845ad511da23a361c6c28d7f1f5a452c6c590211c0239946f2803f1dad491e407880d0ffe072c7fc88111c963da46ba87fb112e2b046388c8320a63a0c8c691e10ff204e45918e47248e39440438091012e35ac35986bb0d723e7c6098807174247746fb883518aa310c0db917d1a1e1fcc52f87f9202e390c5178e4113c243b44da8e371d3a284c5158a3f1d32204409c8aa9101a260c8d287fd15d632b491782130316060c8c08a5713363364859905b232220145b98d49154a3a5437b926916922ae474f914f1bfa435c7a28a111ea236146bf90db14522f9c856896b21aa28ec82b90b916ae294c51c90551c66461485f8ea520be2a8c55091a9156a2ac48728f4b21ce431c87090b51c462d545a98b6d16d238948e151a590222034407879d24aa401c767873724c935ae3fc87ff1ff2072c408880d1ed21fec44b880f1c9635d49238e511c8e447a6fbcc05180e364e1ba837b1bf5336601e91e322a9459e5118e9b14363a4c2d4896b1c79496e2a98e00a48f04e40e5880d101e1d4c92386bb100e403c41a8805036e1bdc934924924b61ff2923c139101a203c3a98e470396) (ReplayFast.packedGroup 6 0x1fda93fd27f03961fda93fd27f25ee4b8c11f92e925ce203c1f2880d25c24bac847527f888649fa900ce511b22480297cd157105a399293fc23f101e1c6440380631cb61fda953d22f254e1ff297bd2e3259e08fc04692f70fee072c09c92d322460a1c0d781b7101e49ac031836f1d6a201c7ce871507ca0fb47cd8215101a1ff47648ec523fe16f4736927f0ff547fe1f2880d07de47fc84752f7a5ee110c40752f7847e1c6440380631cb61fda7a8c23f0fee3d4495fc3e5101a3ad42df8d5fa3d2357c8474f5187ca20341f78eb506d602347a88f950eb620427a8c80d112e453c7a8838f0192030c6978d1f02d64afa967d2cf03961fda976c1d525d94bd64078f9b06d63e726afc69d25ca2012739c80705de0c941ca83771a3e3d6c0aa8fcd1ce6357c88852f38fee201c17791e3072a443c1538f28a5e300f419c80cca42f25a490b896aa233187488c52ef96920a445a55095a12a1ff2657cf6b195e4452976c0a11f054b7e2098f8ca32742b422c8e809d1b3a346b29192a59f4ba440783e5047e4b3c96f880d25c24ba440792e325ce448c143926b211e1cfc1b38f9d1dca1862975c80d1d921fda971c3dd0e3a203a973d2e725c64ba611f92d30fed4b9e11f880d0d3a1a6440292e5100e1c7c38587150e32203c1b383ed1f3a0e241c78f9b05da0bdc11f828724d633948f38e110fee04e40d781b71aae013c8f18cf5204e204c0188178a5cb0bbc1b18388a5c70f9440752e18b82448a96fc23f0fee4b4c221880ea5bb1cdc3bb8ffea3cf479c40852d1933a13ac4cd52d9a2c6361c8a652db9b0a362479a52cfa59e0f9496d823f25b24b3c96887f70e3e201c1b58fcb1d6a0fbc8ff8f6d24da20128ffc80d011a3d44064900d071e201469786f7102243dc8ff8f94a5b74b6496783dd25a21fdc1f2823f050e04e40db8cf5035e013c02a808d101a4b6c7a8906f018600b41b38813071e33e483452db901a3b2484752d988864b3a96bd2d70ff9429e40690a7065a3e0296bcef322994b3e11f87f7101e04e485252d3827242928a3d25b228d392e7ca88a11e054b469688e4b07ca2032725ce4b047e4b4c14392cf0b7a1fec12792d10bfa1fdc04683dd0e361c7c403836b1f3a3e6c2c38139229a075c73652d58b0e018c93d91629c9708fc9698287259e16f43fd825704b24b443fb808d213604e41ee8807035e39b47258055009e424c0f881f303aa1fcc01e802d22ae032440288131e0a3d4430e83671e2e42741b8866307194b4e22192d0a13704e484d52d1901e1fdc11f8139214940167cd9004a513062489952cf847e448c3fb92cf101a110494452cf847e448c221823f249a3e6c6878fdaa59b3d441c780c91a5e43da7e1c36b1f854a2e1dc928aa49b1fdc3ff924d02464b32928c3b9076a494496452cd8ffe072c81452cb9b0a3b5a964c3b9076a3b32701c183026e06e26b9cb8b251a35cc70152c7a23e35e48905073a0e63b3287fc05f21fd4b16314912ea587087c8a652378ffa077c91b52c1989a1ccc62552bf99aa37ea95ec44525454aee77680c4995b0d7465652a38d764a8c40352b985da204a95bc18b20594ad60ce8a5ea5672d744338b5aa5632d2414a8b4aa55f3b8c436838e99ab021c7368cd501914ab673f9142a55746a48724e4fa32226744cd84e91c9d4aa64ce84e713354a9e5238ec514894a960d88f11030637fa676c20d19d94a8e17792a1a1060e2294fc969015a25aa727c983231e393c4b451c58076471294ecb8b10d62e22727c983231e46444b5899b1e4e393a94dc18900a606ca94cd0ad08ba3a0294bcb490c4a2d2a94ace011eba1bb43a652938de64a46311912ea51f20141de803d018a348c791d16110ca3c8a946cb8b17120b0c15c8812a5170ed46ff5279807a49e2944c7ff101e072c85281390ff14a1e7f08de91de94a161fe8f82a5072d7414e8b5aa4fb391c841927c9c9f13047275281a15a117c740527f83ae453293ec5111ed549ee7b588510205364e7c9883322293eae7ae874aa4f30cfc0614e058f3220428e2c2f11c0d461e330914aa49b1ffc09187f70ffe49340e591269d432e2c1608b889a1b43dc06452498eb6451a80bc969098225aa93ac4e924e949363fc880d1a1e4932656c3571bf549363fb8c711906414c741918d1022203c926908318aa47848be9141101a1ffc40790831022498c3fe8aa9195a492c3fd875b15d62b048768b2313061c7438d87191cb628bc6218a5f100e2e8441982cf059a0b4c80b81cb027248bc76489b5177e2e245a48e43036e3efc7ca8e371c824924109818303163d4472a8d0d010e266c66c8be7230246445b990b31d2a435c7508c131426048c6fb8a2b13be28fc74f916714ae284451b905b1452293c5528a3b1d4a2ae45298aa11e8a42fc55890db1546439c86a8ab521c22d5c7a58e23230a431c5a99187216a2d545b68b692389420e79886bd0fea452e1b188069c97016c87f51c19c4a2dfc5cc8e53235a2dec5ca91c0a49b1ffc09187f7249a1ffc0e59126a49b20344078753249946961779244a4eb3edc270917f9c2a37f2926c7ff0fee4934406880f0e36048c8bf87fb0ff249d48a086bb100e469478286f70de2201401e900f06720bbc0628097010e45841c48391248a348c13788111bf6392c3ad8d591a5a452c8af51a5a49a)))) (q (q (q (ReplayFast.packedGroup 6 0x4bf43cc8f9b1cbe026404d87f31baa3adc96a8edb1cd61fec13a875b1fd64afc727920922a642246ca86f11eb93ade3fa87fd04721fac81692e70a86151c7608e00a5cf21742c74e5f901e4cb43fe8fb50fed4cde2cc93369bab0dec6ea5209a4121fea6eac37523a63fce7078dfa9fdf1ff43ce914ca6174c2c77a4fab9f6609740e8820aa66f1fe43fb85230fea2014407852b25ca0d8c177839110221fac44793371f56180c2f385e31fde1fec3fe809b1ff93eae408880f1cd6111438d8ec11f561bc47ae8e0123ba1e647f94fab901e3eac3a5874f1d9e1f0c7ca53378272203c29585230fea2014972836305de0e4440887eb111e4cdc04d8fef04f64be40f4852b0a461fd440292e5101e1fac447836305de0e444088dd5266e026c7f7871b0c0609d42228e511c22397c6eb8dd325ce475475b85210a524bac9968ecf0ffa3e6c7bf902d1fa242ac923875b24b6062c781913d23c6135434b92009fdf1fd48ea8e6b1e2a4b542f18fd91fde1ff299bc80f0fd61fd48ea8363266d475611f823923a9397e3fa880525ce0bbc1b1813f00ba00dc14680991cbe3cb47b5911300420ef411f881f196e335c6548e6f0892467400a52e78fe604fc9734eb78a461fd440287f91d6e38bc2a285430fe61fdc973c05d25cd3ade2a380630a961fcc3fb92e7806e0a3404c91089c5f203c3f5852b0a461fd4402836305de0e44408888f1c5e3c1497386031d6e1fcc72f87f6a5cf1fe440787eb1cd63c5496a85e31fb21fdc3fc87f50ffa08e49738e6d01363fbe9238fef1fa234bc7bf52479a3e491a8eec80f23ba38043cc8ece9c5f203c3f58faa9d6f203c38d8ec10a8e150c78c8e011f561e647678ff38ee23ffa900c7f501360224407871b06c62014177839110221fcc9008e47110a445c6988dfb1c2a3fcc68d8dfd1d6e1e6c1478ecf1fc238bc3a78f5d0e5e382a900c7f501360224407871b06c6201417783911022018c88b8d311bf638547f98d1b1bfa3adc3cd828f1d9e3f84900874f1eb94cde3fa80631ed53d5e3f78f569cbf397c4024eeb900e187477553358e86461c8e04cd399a637ea85cd0b90fed359e6f58d6722614cce19c80c4a3cf20443f191e69aeb35d43f18810a663072c891532fa1ee3c84062532d8fc23562995cf51018939ce3fa81171ce5485e8c8918f264e485a994c99d13364aa47db87fca64f2674793899aa64b3054991d059189d4c1e4b480a312d53a7e74f9306a64343dc7c1531f852a1fca98bca470ad22912860cbc7218239f498b5231a4622d7298ec4b31bf94c6e0ed8e6ca6334aec06152318c6e2d6a956c7f51a8e4ab2958d2b124621fca98bcc171d114c5650d925b1431421e0199086a0cf1bbc7fc5273a4e620328a2c7fb229222648a25287a50e419c7f0531396ba18d45ad51d787b6475a988c24f050d4c3e1b18f6aa61b4bac1f29140a6171e6c7f5501f87a6407a984c4b10fe94bfe88f92ff1f3d3a7693582869cab3bec89051679e0a10447c651c18cd20e22974c8110eb21b143ce8ef49c9f3e241c450eda1da393a97ad2f525d247028e4d2f525d247228c5d2e925ea462a94bd29721da459a861d2e9218543a694b90ed21d1437694b90ed21b93d2694b90ed1e913d0e87692971e85415e94b90ed20ad39067208e549d33390474c4f3f9c823cfa71ed0ed1c79463e876918ea00343b480050afa1da42ba71cd0ed1c713a368768e8c9d374a5c74d5037a1da40da71bce371d39464687691909c634ba471850c5a52e43b48624e87a52e43b47434f09a52e43b478450c1a5d2430285dd2f521753d0694b8f409d134bd47445059a5ea41628c4d2e9231139f69748e7ca0bb4ba482e4f47a1da4a5c7a350e3a52e43b48714e21a1da4a5c71050bda1da4a5c85e5307a52e2842982d2971425390e7218a2aa6070d8c835930186d20d9c8a0514b8cd219848a58388a5ff35fc6e28dfca5fb170488081d11fb21fec3ad8feb20694bee38d92e3035d4bae68783eb10194b9e2a481430fe53d4601f87f6a5ab20442f385e30ff63b6c3fe4fab8e363eaa979c1af036e32c467a8812a25317bc2f19128a5c31fd473f915a9ce708fc04691149cb3017c72c4fc585de3e246f5500587ca203a927d24f0fe9357e2d0916ea57f20443ad915ea59f0f943fc4e8f9c8e124c0d751bd82fe46f2722c133027a37fa8d7d29d235d44060ee91010ff939067218a2f1c8138de8768e37136e26d47228e8ea53b2e7c94e8ba0a5d32f9c19e8be8a5eb31149718c429c87390c94bca071a4a2822876d0ed0fed3a3e8c88e8ea46348c494b8804a5ef203493f871b101e1c7c40392e3047e49ac97b92f525d24b3c3fd92bf0e6e401a967d27f0e36203c11f871f100e4b8c97b83ef07da4b3c1b78fcb25ea49ac40687170e1a095c12c824f23ce1ff46ea8e111de6357c39b86f7200e4014402914d1aea075c2818fc51f8607b47394d5fa5d249fc38f88070e364bdc4078eb5101a357c97b92e9047e203497081cb0fed39ce3fb8e731bf6105c6998d2f1f9a4bca8ffd0f725e14ba693f871b101e08fc38f880725c64bdc967836f1f964bd475a926b101a023497487fb23fe1cdc80492d4a3ff08fc8ff8f510b7a448a974c23f259e49fc38d880f06de023438f880725c64bdc97a926b049e4b5297bd27f0e36110c40751ffa3fe) (ReplayFast.packedGroup 6 0x38dc977c9e12366277a7fdcffb25de1fcaa07c36702053f9640787a11fc9503627687fca81748bc52752b396da2e045c18b7325662d9aa04cab51e954c9673e905d182e4c92a03cef90e8942263f690889c7f026c71f54058cc21c643a15403a222358c0da531f8c4a4c7a99bcb93171e3ac47579336a803203c35c875522814ffe5e08f89177d4ff63f28810a7f71f048a0879d046a1ff29fcced50eb63e029fbcd1321ee03129facd1f1bf54fce7959110a7e3410c90c5365891a4d929f7cd2f1f393d8640685bd27694f4e3fa911f27a63d827b7c80f1fb62294767526d823249b26d6d11f1b5a4bfa6a1cd4f035e350c7b753ed8cc247041b08806a7d71bdc402803d0fed4fa677c859922454f9e3fb81cb1dbd4f965b18ea316fe2e4a9f1c5e31ef13ce67b0911f01ce3ce29f0c0e11a314f7e19e8699100a110c1b093bca7bb1f0c3a55099839642629edd3c110094f661279126a7af1f8c83f53d58ffa49d489953c982324f240644df99bf245ba87cc33921f14f4e35b8e7ea7a346cc0918ebaa79f48843fe53cd99ca4bca9e5ce471f3d392e725880ca7931fd41b3911519a60e3a9e3d2e30e323e729e2c71f24fd4f0e79886bb1f3943fe87f880699a734c468f8cd2a44746cc77c9222a7831fdc7e692f8a77f355c81253bd85de0e229ddcf17196a03229dccef9039645a29dbc2ed06ee0e429bac7fb1f66399c7ad825d0166204a65ad0f7196a4dd29dac80d0eb61f9478153b384c21fec2f888109a13342467c838ea10f0cec84353b18066030a96ac2711df24b54735500d8d1a1a4c348900d10094c2672380632612447a9d7c3d907aa3f346ff920d1a96455a9d6c5bd0ec245429d5c33d02320e229d4c7fb274f3ca40fa80caa74b34747ad53a38a4618629d0c72d1eba47cc3788742a73f20341de8f80a73b00f4063539b8dee4d9a841c80f0e363b3a919c8111d0647849195367a5c64d9a998d3310ffd45764088ef511564572798cf3121061fd28e6cd1d23994e663fb8f531cca04d494553959c8e4e528a3d1470ff54e5e77c81cb1d754e5679880f5223d35868bb8d611efd4e4e8168d3722ed4e466a891569c8720d40dc4e41a562390471b918f1d2a3a7c5148e4314ae416c55290b72166435c51d8a53217e2a8c55d8f4521b643545ab8a23146e293c7528aa1156e3d2c86390b516aa2db48648e391d263d04719905f1566439c8708e2316a62da45c18e8b265237ec8718e7b21ca472497a938f96ea4acc5b9538d9ece36ec7f0538ba24e08540db5383a7061ff29c4cef90b321fdc03191eea70f3be48ab53859fa237ec3fe80d727071e742f18f34a7030dcc1b88812a6ff1fdc23d847d100a0ef48aa535da45639349ae87fc9fef00f47fb88049d1f3be4747848d028a1fca9becf9b083646ec79a537ba6f2025c04390f71e2e03128ddc41b23754de606180cb01423c5a7fbcf5100663fdc80553779bea3bd29bacdfb21ee02bc904524982be055c924537380664dc67fb909ca6df1f94408536da4ea093c8bb536b8e76371a9b4c6f70e854d9e8eb8742a6cb0f6c4034cb58146482268cc0cb1a32334a7d5cccb1f55416682c8cb49c87390c52053059c8628fa71bce372609459e0e887f8a107420c1b7880ea367046c3fa8527024a1ffa8fbc8a323ed334620c8cd0a44f489c3fb52dd8f064b7266accd50ff148a62f3922899b333643fb4cdb99b646ca83bd0770fe93d560198f54a65b4cb44074e5f9cbe20327abcf570ffd426e125909aa1f7023487d4fc3849a3f0a920d2410ff1484697192109d8f1c6c7634d0f9a1e459a97cd2f90fed364e6c987f4a5034a043f9536386b23e74697838ea6c31d244558742a3e71c548f9535f8e3245029aec79d1e6936565bc8b7b1b2a2dd29adc5e310213d567a8803d1eaa20129acc71926af198477553559dd21e5a9a9cdb71f294d468828db51bd54d3e246911ea08f4ac482388069bbf37846ef900aa69b1fdc01e8157076e3ca29a5d18323913b7e3fb81391dbd48ae91587f49c5f04fc7175349a12639b29a3cf2b03694d169a0842d1f363b3a9a1cf05081e49ca9a0d2eb0ff14cfe3ff85e122d94cf682e8c18a6773d6c76a914ea673497c7364e2f9cda00cc849519d8b761862737c71b24fd32a63ff85bb196f179c8b64f2d80be06d2900ca9722022a6268cc0c31a32032a990c7fb03a24c82906d20d0ff544f619e833b1f1942ae3f586f71f124222832d06510213f7e7ef87f49b2b2dcc95991aca45708e49155337978a4302832cd0f0b3241928fcc7fb0eb647e49045249a4921fea832d065266e223c40787eb1d9e1a6437b87970f863e8a832c71b101d35e66bc9064a66f201419c93369d6f035c7244ed99d6243045e291d59d463abc94e8b8e9fd31fd41238fe89fbf444c4278f6aa66f1fe4408880f266e201c39488050a461fd4447852b0a4214a43f58fdf05f242242cc86f10fee47547f68fa91db21fcc3a993011fd13b663978731101e16643f587f523aa1bac378872909223c6484f858f1de63b643fe881508ee4bac98091411d9e3fa46e186b522364bf47288fb49fbf3f7c40787eb266e201c394852b0a461fd41c892eb26013f7e99b88070a46223c29592eb0b323f7a72fc7590d223c0a7efc80f0fd61ca43fa930110224cb43fe82391fbe3b3c8a08dc30d6a)) (q (ReplayFast.packedGroup 6 0x28dc82b8d9597122954a1c90bf1b2935f6406936b100a1bdc3fc936f1afa1a648474d7d901a204422187f904964dbc3fb8e511afa3f6473588110ff239443fb824b06ce4dac40281191afa3f648808983101a1bdc5b98c5508862c849b7905318e22aa479f8a2f1df2166484d8a5f173e04e49759485211a3e3c725926924a610cc1f78c130fe633543ad8cb5190a37dc3fd8ac31c2e340c919903b03a24a7c7748d471c92335ca108ae9231e35ec4db91151d2e3a4c51d90b3215a34d49778e9b1e8250bc86b8f43171228dc82a905b1d4e417c52a8ea9285650d455991ab235250b455c90e121b22ad47a294331e96436c86390d5216a509ca1491c89afb1fe409c8e6ca6d74dac3fc880d26de110c3fb926d220220447ec8d7d0b824bac72f948709a245a2a43c7f91ca21fdc12583ef085e49b4a4387f320a2385c8ff4d7d901a170440887fb1afa48243ad8db1098a131c7f591511b8e1cec8b4536b8fee1fe41258e51027239b28ffc11923fd35f6408880d0b82397c3fd8f610eb6179c2678da91f2a35f49b59168a91f48143f9533f8b7a4cfa902c03d1ea24fac9028804a7c31fdc406861d0dee42748a7909327c23be492f87c323b5510ea218f40a91b523440787df102152363f8843f1019522e5279489a88a2ac2a43c05b1ef9521602d9418a56f106495b54198fee04ec01994191a863992a0cc7f700665062a41d1b3022e45b27a9c7f71ea621647945481887e1d0c37b880ca8ff0f641ea8fcca8fb091c969547b9e0a1d32877c1c902a20604877547996e620144c18a2f0fee4a7c81d9192a8ef3d3c42f8f5aa39346148e454758eb6392aa39c8111fc2457c3cd87671bf951c63ff8245224551be01680a9019551ae749946aa2ef3b2c8bb546da04e455a8c0d18121c951ae8728f41230346048d454699d2a3a5c4db9467a55238f29b8d3b126e2030a751cea3284951967498f40a8c746cc1b18f6aa8c31e847cb545f9cf650e2955d2ab289d51763cd8fda9e6f3cdc3ff5085948e061c5224cdb99b64212a01c80707aa500a79bc7e11e6d516e3fe945b212951467198e2320be50cc8d48b6921ca5142a2dc1e11bf55166873943ea8af2da4a275455a86a3a9c9178e32a8a73b5473354519706513e7128b7f208e45fe5cc8e571db150364cd8e49281a45faa26cce719d240b2a25d0eb2861512685a9428a88f291c9128a449ff720145b990451ff539264ce8eb713353fee5be8ffaa5eb4bd4712938f16fe3922a22cea5286950ee85a8e23285250eaa21ce3d1d25510640787e10f3a3dba958ce3d1d264ac266dc0d119b550fe870943d9c4650caa1dd433218150e682a8ea5286a2ac487390cd216a50a486094331c4650de87090df15d246a491791819c66417a720c05b035d4d2e7828742a73f203419b939ea6d74dac6fe4e9f8ff62034904875b098e3ae26cad42d2811411e8238d94a5df4bbc74f53ffa7fe4d2a900d3ff25de480472052f5a08e4ffc97a51c9a7fe47228c5d3ff23154a5e9779296a1d34804977904721d1437690092ef21b93d0e9778f42a0af4bbc82b5037a5de40da749d2ef1d25387e8238e1ea35b411c8d64e31a7fe38c2862d20125de4312743d20125de3a1a712d0471c493c2690092ef1e1146269ff91889e8f4bbc7a350e3a5de48048714e21a4024bbc71050d7a08e435a85ed2ef240242f282fd20120bd3cfe79f9201230142de9008f3f216d50d69008aa0a867411c5a95431a7fe2f0a982d30514ad38de71b8a28a85f4c1452c542da4022a8aa15d201154950a68238b54a84f411c5ab5425a7fe2f12a11d3ff178d508671b8a26a83f3154919541d806e3ca2a0dcb7d16c639265cc8e48a81b2674907940ca70b1e6c8bf9384a83304ec8aa51fda3fa1ffaa0bc8110bda1d9c8ae5079810e41e29f2c5470a86380277ecefd101d43069ff8b6d16d22e0c5cb8e531cae43048e48bc5271e4f92a0ac1391d99504e0e88fd58ff202347364fa78e2e3e9a8f2d1e51ccd3d2613e927ea3273cfc71b9305208e4bbc9008a5720b62a9455c91911d2a3a7c5148a3b14a642fc5518ab521a2436c86a8b57144628dc5278ea515422ac486990c7216a2d54959918120c2387c8c287f31c7a3a4c7a08e3320be46ac8708e2316a62da45be8b991cae3b645bc8b631c4a411487291931e913fee5b18e4996f23b669ff8ed8a66f3e2479883889d331ffc0e591269db32e5476c52b19c6e3cfc9829201208e4ffc52b905b154a2ae485b906121ae28bc5148a3b14a642fc5518ab521a2436c86a8b57230a3a6c51b8a4f1d4a2a8455890d3218e42d45aa8b6d17021fdc95890e11c462d4c5b48b7d1732395c74c8b63253a2de499b52b1a4024ac266bce391c7a3a044ce899b2652335c72487f49d3338dc9828f3f27fe411c900918114ae416c5528ab920c2435c8c18a2f145228ec52990bf15462ad486890db21aa2d5c5b58b811d161fdc74d8a37149e3a945508ab121a6431c85a8b5516ce2df45cc8e5321822f147518b9516f22d8c5a98e2321c24ac687391ab1582417c81d8f411c653c8e79188049e7f4c1479f92b10ffa3a6498b8a5ea5634c149178f3ea60b38dc5179304a40348043fc5047a08e20149588ffb100d3cfe52b8f3e9b2f365c6ce8fd4a1fb20343f4874f21f93ec67d887fea8230bac17988129c6f) (ReplayFast.packedGroup 6 0x16643ff4e57826a07647364e8b9d16395c94e8b96a2a7201c5d091529ab7356c3f95017a02e37f44b484c312d5425e8608d2d17114c963ff87f7264a46cc8b585e7212d4c960469279100a3e8c78c90870fe53f7e0468fdf261943ae7ae8fa2a3ab38948238b7f172a2e3c8ea90eb284a50c49924fdf9c8e3cc42888fde9eef179c7bb87faa12f178c3fe82391fb23f243fd840507d20f9c9148f8326423f3420f9096a0cf419c4064f7787f6055c9144d178bce345a6f7cded1bde3dda68bc7fb011a092c2f18fd90ffa3f541f784251a2d36566cd8fac9b5f49ac8935051a30a50e2a28c7fd15d2511c8709450a9135224873546b9c7a51aa6c9cf9b084e3b3aa06c3ed0ff1444e88a883122253c2e6cc92869d2b4c1482d942b2842464474a92ef144628f452990bf285a2aec4c190011d263d0451c8a4f1d4a50d455b90d121b64354a138e3320be2acc86990c7216a50a486094331c4643848738f09253e2b028d3d1a70be539061238ef9028a3902693cd271a624452976d2ed0ff54dbe9b787ff08863c2a968d2d1281948b63ce87c0a7673c149f593a69e174dbc3ff8445101e4dbc40687e90fee3c2c4084e9f9ffa1fea785c7f90ffe08fc72881391cda44040e592eb101a203c96993451d9e49343ce87fd1ffa3c2c74f93b3023e449a9b7d36f087e48b2885ce6b111e45aa916c8110ff2091c3fb936f1ca204e47368fd922024bac407948d245a442c9f087fb0b7644041f482471ca211148b693032366222c6c9935d1fd23b449868e150fe6370c82851ff9cf637ea916d36f087e52349165487900e2e84958d28d2181483e91784450232315459080c92466304c0ed8df70232483c4db92b12022521a6c9c7191d8e201c10d8d92a45b48b43fd91ff1b5e20442f3936f0b3211147354dafa3fe1fe43fb936f1ca210246d7927924463b7a6d7cb731ca21fdc9b7922d0ff61fe412392eb1b5e48bc2068c73027239b452f88110bce36526d7c7f9048e04e473691010ffa17849f088109ab32e2c5c48ea105860ae481351ffa3fe48b43fd88950fee4dbc7288599088a45ac6ac91b324f220126acd22d0ff622548ff87f9048e1fdc9b792eb1ca204e47369101102235641f4840b101e420c7dc85990e363cc46d7850f22d646cc84380c3222a49f47ef87f31ea203740318fa3270a201c78c8d7b223135663fe880f1ab2161c7f751ffa45a1fec44a87f90fee4dbc728840923fe49e49f393b51dbd36c677c916aa3ff2dcc3fb87f926de48b43fd8895048e394497581391cda440440893e1245e297c2de8c731b2b1fe40ed920f07d2102c8298c83101e1fdc5548e511826111408c93031bee315459080c92466521c2878d95261a3be49695487936e48ac88a92b104422baa9f0c139101e3f0e3fe83e7048e3fbc3ce8ed10e263b14763522da6de21fc3fb936f2216204275bc7f90fee091c09c8f5303ea39b2885c80f0fc21fe4728824702723ff49758e6d0ffa0fa4a2091011fb21e7440393831fba35e403184ff1e6236bc6e28dfd2216385475b536f8ff2091c9b751079d2a4bba9dacef9276944c68988881220d454e73d90c0a5231bd49485475901a16f4a3a5469a31e51a2a42cfc91efd346688881031f4a34d46a48293006634627a4d1011fb23fba9b7d36f101e3d2438d94850ff21fdc7288ffd25d61ff499688109e931fe4a4287f702723f548808e511ffa1ff4975936f101e20343f588111fb24e0c3ce944109fe3b3c7ed880725c63d24798806327123dac9dad1b322d535f678b80c8a90720342de81f70bc2520c9295485a90a20343fd85bd26de203c3f587f90fee35f49da84cf098e1a6440288110eb6179c65490fd22a648b46bb925aa76b20343fd85bd10224d049da4d7da90a20343fd936f101e1fac6be84cf233a179c4084d7d901a1fec2de87f910224bac9da546380c6518aa02c6f7280947260dc821b0205521640687fb0b7a4dbc40787eb0ff21fdc9a0926d100a392c3ad88109f273c3c7c952b1a3223a549778983015e348c4b58b5b2561345e7e485e3212a479468180ab02c64c8468b80c6a6d71ff43ce874f25ad4dbe406936f0ff23944221881126d6201408c948523923f646ca8d7d1d2e3f0c4034e978e3e1984a404d7d901a4dbc221948510221fe48e48fd91b2a31548298c711ca21fdc1b38d7d0b8204642de87fb03a210cc642923303aa0fbc6fb936b100a1bdc9a0926903ce2c845548f3f15862ba485990d7145e40eca108a3b285e2dcc1258a5f20b650ac55c8f4521b64354a1391851d2e3fa49f087f29b2b14248b553e1901a20149b785bd0ff63f642e0824b222a3f0c403866127c13a5e81d94211476260c94f918f1ca20cf406493b1182602ac87b87f319ae385c74b8d4725de26dc88a8fc314463a4c69a8b9f146e3d046ca51c98ff2092c72887f7027239b265ac1632675392670b8d46a90b28bc3fb880d1afa16f43fd903b284228eca1785c113064a7c8c7811915864dac40286f716e6204462a844316420d9c9b790530ff2092c6388aa91e7e394477c85992136297c4038b9f02724bac7fe948520b61984736909324d210cc1f78ae90fe650ac0ea9205190a37dc8598ab9067a48cc86b8f450192304c86d80ab21ee43547248cd71c2e509c74b8ee91a8e46149778d7b136e445451190ad1a6a))) (q (q (ReplayFast.packedGroup 6 0x2aa4a469053190649b45b9935f24f22034639949708162044a2087fd15d6483a93cccaf1eca1fdc206948d19521fec3fc926d100a4d04a3a88109d2f4d04a468e97101a3cbc9af87f9048e32bc0468e97101a1fdc09c8f2f101e4d047b2881128822bac3fe948d023249e438c840b0186320c5b98e6d292e31cca4f8aa920a64dbc9078a5f264a3f7c7fb4e9799521fec6578f6526821fe4a4687f7081a51a6936880528ea2042878d02721e132a63fc8caf011a3d94123948d0fee04e47fe8e6d220207546548f2f085e10c41f7880d023251bca348063271249ec0818e971022345c8b792ef01b6034469a9111243a50442c381c921354bbe78b8d0c9d2f1fe4657808d0fee3ff43fe8f6519520464a3482470862018c93d842f271204e47368f2f101a5034880948d24da20444028d171d2e19848b781b128363b12a34c119195e1fdc6548433190a1fe404681391e5e31c440683ef085e527c5908ffd15d22aa479f8a2f2076508451d942f253e260c3fe946925de288c51b8a551d5650ac55c906121ae091c73691011eca4d04a46905326de201c5cf948315863d1486d90d5284e204468b94811df2166472081af036e424c52f87f31c8e013c02a8f51007a42fc4028b73285a198430e9185156a481476b8f4b067a1a540648c1325a23af487b8e17283e3ba494c8d85206e45bc7a081812872410c5c582c517115206408949f16421fe4657808d0fee3ff45748aa9145e40eca108a3b285e4a7c4c187fd28d24bbc5118a3714aa3aaca158ab9027232a4797948d1eca4d041238e6d29062b0c7a290db21aa509c5cf8807101a04649d98433190a31c41f7940d1e7e418486b81d520a64dbc609926d1bee476ca0f880516e63a5c3309481230a297ca0d93a1217e4a9ca168a4f156a3a947a59435218e2ac485a90e7285243849598e231d1650cc5b490c116fa2e2c5c48b991db219443298b7916c62d6c67d93791ea200cc6c88ff6a6f31fdc8499379019607240e682c92085506e37887150e8532a63fc808d0fee3ff47b2880f048e04e473691012682523408c930319524d7c403806324f64e0c408535f901e1aec9af4ca98ff202343fb8ffd0ffa3d949a08119048e4c3c40394411021444e5238193148937be2f08e6aa827504c3fc4caf995e203c21f8f651bde3be43fc934122261fec40885bb291a20348f4875b100a3e547828edea6ef0fb44074def9eca444c3fd88110bce32bc40785bb293e4d043fc948d22d246cc21f8367101a3d843ad8697067a13247ca91f90dd61bc47008f5d1bde4ddc7f6839107de3752657c433195e136488987fb1022527ca468ca8995f1fe4657941b1df2091c7b287f725a604e440891130ff616ec9a0948d277246cc29193011d9e3fa43ce87990fe61ff404684cb1dc2518c7da8409100a201c88091570cc2481c8a286f324b54ee640891130ff6527ca468ca8a83732bc77c87f91eca444c3fd88110b764d04a46880d23d21d6c4028f951e0a3b7a941c80516ea4a0ca0d4cafa93e444c4088f650ff652342f3910aa92f0fa43fc53e18bc2442a801c80f0f36400a889c81122261fe43fb808d27c13ec62f1910aa7c31fe409c8f65048e52347fe8f2f1cda44047ec93e09d7b30146ea8c06a0071abc80151138ff2091c3fb813922261ff40e88fd4a227444c77c87f90fee04e475e880d1022203c7b285c1293e4d043fc8247291a51047d8879d100e41947678063292d444e88988109def1a5c77b51138fee1fe409c8ebd101e3d9440685c1293e091c79b87fd03a23f5275ec8110ff2023475e87f9048e1fdc218948d1eca527c40685c11ffa04e47368fd922f23dac02a9113195e4d048f4880507de4404217940d27723be494e91b7036e4f040c9916f1c9a034c19293b71f654ee63fb8f65101a1fe412381391cda3f649dc51798a4645b29dccf650b82527ca468e689d7b3d9440685c1291a4d048f48805070e0e14088811d06ce46cc3fc8247281a527c3fb81391cda10bc1f784251fb2075475e93b9253a46dc9e081b7035e35540c78d6301e23ecc8bc917b053637eaa4fcf6526821fe4a46827d088a2044406949f011a35dc3fd85bd1ec21d6c19e8f9527d6030a6bbc7f9011a3d9413e948d0886203c7378811268239e43fb549f9eca09f43fc948d0886203c7378445101a20449a085c1293e1fec2f391951ec235dc3ad86eb0de21a5c700945123f2400c6e0915ca93f3d9413e87f9291a110c4078e6f10224d0404687f71cf3203c7fe8e790ff93d969a087f9048e52343ff8f65022e110c407924d1cde364a7b2c7ff022e1fe49a08247291a1fdc74c8f65088a2034221949f1d9246543fd549f901e43cc7674f65822e523493f8f6525ed37066e08feaa93b2e049598b74a93715fc0c981b69d4f3a9ca1a52bf89f245aa987c063261d4dde408875b26ee4afaa4cd1011fb24822a4bd2e3035d394e7299422a92b4354a1354518f361e64a2854939f120e42a48d4471c4145fe5bc917ea5334a643f953b59d42430288cc03d1ec5412e50d8a190aaa412a857c5bb1ac946562df948d232a3e52a28cfeb23f238029eed3dd229d5226527948928a135962f386189af71fdc6a08d7aa00340046b290ae9af704d49e04ebf83a23afa9c2cf0522a949f640885ed200d4a1605592849ff320343758ff8a53b) (ReplayFast.packedGroup 6 0x3294125828702724e2497882ed05ee4be46f787fb1d6e32926f7c7f9027209640aa843725e54bc62e092f110093ace3f587f9013620443ad8eb29d6f1fe485d8810a5e31fe465286f7211d3bde3fb81190ff202343f593891dee201c2e08f89194a04e48478d0f0dee523c402915525e23be475b93e10ff53bde2e08ca50ff20bbc40286f7211d4e269c488071f121fdc3fc87eb194a49b47978753086e201477b8ef91c821fcc30e8def0ff616f47b64def8ff249b44028ca50496023409c8e6d023237bc8494ef78fd61fe49369405100937be9f5909ca71304643f587f9194a092c1ed9389243a49fc6f787fb0fee49863fc808d049650343d5811906ce04e49308e6c994b1fe41238ca4a49320443f587510ee63ace6ea9300a83f507c7595233a4663aca801d2331d653a0e7418eb2a6171fac2f3875b26154c3e266920aa6031e742f18ef49e1f17848bc50a586c6018c0815065900e1aec7754ca5994a1ffc3fc949f21023eea652c119194945de3fe8fc91eee45da652c7f9194a32a609c87f6994b32942e0880f0fd6527c3fb8ca920ca16647ab861924d6072c1434ca9995202343fc4ca9901e32a42038413194a1fdc85287eb2682527c787930107113c3e736880f1952101c2098ca50fee429420887f907ce4d047878807261e455c40891010b82203c3f590031fb2492477b90a30fe54c3e40787eb268232a42038413194a1fdc8528f0f100e4d7c7c487f91cda44042e084111df2506ca0287430e8e20143bc930f1022400c7ec872b1dee451ca0e87f29e1f1fac1b18063243a040c77c8f0f19b61ff2852c5c10fd64d04a4f87f924fe1c648528ec7100e3be40e6819906c64b947898d09071e20147b591170d321bdc0f48cdf1a6232e43cb88111c7e3ec43ad93750ff9329608c8ca90fee1fe493688050826023406180390192329440787eb08220fa49a0949f0dee04e47368cd522023b8c68c8cef266a3be48ab81f50ff620447ec949927761d6c2608e1726a9336e3fc8ed10f3a2042677d49f1d8e1c648528cef0332201c1b182eb19b6040a68cc7f9011a49b440286f7101e527c08c8ca90826452c09c8e6d0fd60f9c3c485bd1a324dc43fd88071e1a4e241b187fd266a20443ce9260995332a4a4f87ff023e4cc43fb4ca9995251ba74ed3a31d3a3c4aa37c7f7101e1fa408c934128de34643fc92e3293e49b44028e4b1f1e452c82793411d9e1f0c4084d19901e1fa497193410ff216f43fb87fb011a39e4408505ba0b61ff2801d44120064bf43fe5095a48e4252987c80f261e201c38c87e91cf22042a37d46f19531fdc08c949f266232a42e087f70ff2023408c880f0fd239bc9a08ec91a323e543fd875b102132a640787e926821ffc2e091e9100a203c3f487ff293e0ce408c92e5100e1c643fb87f9011a4bc42e081391cda34643fd84bf2932204268cc7f7268239e4408546fa8de04643fc808d101e1fa49a0949f0fee49b440286f71a323be49f491231952181c09c930324a63e347c790b9035e4eac1c78ce300aa33e49794d198ff249b440286f7101e1fa408c946f1cde02343a194051f12461c40380631a3151be3ff87f9101e1fa49a087f724da2014a3787fb28ea2042a37c7f90fee023440787e9268251bc77c92d31cf22042a37d341101e1fa43fc808d260649b44028119280a201ca3790ab00c63462a37c8070ff2023408c946f24da04e403181b11cda06bc0818d19197233bc0ea81cd05d6504482180d11af93a1e8748e8716f62e547444eb39d665234829542394a650ba8e1ca231c6d3a268d88e88a60f25a44b593072385416e91281949d574b8c38d8f9ca863306471853bfa72e4efa7e1d3eb22a942ee9a083e51ec1411e9488ef2a91f00cca475261827251f43898ec703323b1493d92609c4b38948234def8b7a37ba657cecb1d8d3d965c582c717113a5e8808e6c9953045c1434ead805a030a744ceaf1d12305c86191afa89646bc7565189a1e60a1a99ece7d28964cf48c4549f8ff25234a4f8ca91d2e3d9412387fb100e32bc1ed9389087e203440885bd0bce39a2657ce97100e018c3fc808d048e3d9440787f7027239b48808caf1df216641b1811924f647249c18810995f1fe465787f7011a091c09c8e6d2202203c74b880700c632a43fd8f65293e4d04a46836324da04647b58103100a42ec4088fd91f8645ac10d850d1d8e450285dd48d28ea2042718ce31217546268c490ba9d1338c47444ead9d5a50c2a17d42f1d554c16982905aa86750bc82d4e379c6e28f274dce3714755086a108a3aa06f40dc74d4e939d263a6a7a0d0371e8143168629432a1b34364a194eb19d62508a757ceaf284938a671494269c4f389ca144eab9d5650aa82dd05b28553aa6754942ca17f42fca1653afa75e1fdaa28c5bf28a138be71787f6a7934f243fa4f399e721fd27d5ccbf1f554f8e3f393e2a6c74d8c4074cd190c633427c3d1b31f0d37be6f787fea2f345e43ff549b9df2526a987d30f0fe946568ca880c9af734ec6bd4e579cae1fe299fd33f0ffd3fc67f887f8a75b4eb44065279a91a1122a34cd250a993bde25a8ef6a8ef51dc3fd510ba2161ffa6c9d48d1b254d0e9a093429d2f32a43fd87f9195e3d949a0948d0fee3a5c79794689d2f1fe4657808d1eca3a5c3fb8247027239b42cc8a5f2682)) (q (ReplayFast.packedGroup 6 0x20143c087871f763e741e99080a08304643fc8ca507de49849b387750f020cf41b3824b293e0e3c820873b1d3e38fc0f488111fce457c44e8fc90bce425274fd36720821cec930833d293e32941b3838f0ff20fbc45088050fee49b434b87750f0220446ea8fe722be22742f38e9f0ff9410682092149b2f365c98791f8a08302343fc5215994a527c1b387f9049648547ce83d324c20cf49b388a1100a4b9440393c707123e243fb813907da49b437887750f021e1c408904921021fec2f390411b2e47e426484c7099a45a490580371c6942063fc87f702724f0473690811fb239a290ad49f194a0d9c3fc824b24c20cf49b388a1100a4b9440393c707120bdc1c78cf91f120fbc3fb926d0d2e1bc43ba87810f0e3eec71f88112602485498590489f77527c65283670ff2092c930833d26ce228440292e5100e4f1c1c48f89071e1fdc93686970de21dd43c087871022375482493010ffa3ff4985c7fb2616179c8fc53678ff202349b38ef90ff2527c7dd81190fde4d9c80687f9194a0f949a08f9507de0fb43fb859922523e6c2148e410fe6426c3fe8ffd1e761fea84dc5990fee1fe4652824b1df204e46ab8f9b2136201c3f7900d279246e49e08f3b0ff54f26930833d293e32941b3838f1a5e3e6c9e48d0d0ff646fc8035129a4c20cf4a4f8ca506ce1fe49b385991df21fdc84d88071c9e1fbc80683e526823e5412593c70e9a44a43fe8ffd0ff61d6c4085129994a1fe42cc8ef90fee49841f783ed02724f2434c880522521fec3ad8810a253527c65287f90fee04e477c824b278239b440883d32936440489487c3258606da9e4d261067a527c6528db70ff2092c93688051cda4f2434a8e7f102244a43ad87c324be1fea806cef924c20cf465283670ff2092ca4f878511223eec2cc85bd0bf204643fb87fb07120e3c06480c3027240347fe926d21363e2467c803907de3f543fe8805100e4f249668cd3220207cc4088695278e39fca07904f22de013c39990ef20854d9e08c87f9011a1fdc9b38ca5293e1fe41259330a6cf1fdc3fc936724c20cf4a4f8ca506ce0e3c93f8d2f07123e2412587ef0e864f141f783e5100e4bdc9ef82871d2203240b593f4a8eb1f94a3a527fa6ce498419e8ca506ce527c1c48f890ff2092c3f792110e863e7438d927ea7eb33549fa53678fee1fe404687ff26ce1fec2de8f1510214d9e3fc81390ffe498419e949f194a0d9c1c7824b1ffa39b43fe83ef03aa20442f187e5221639ac93692ef259a1dec402837526ce4c047ce52618fee1fe409c9260a43734bc1c64e3f8ff20dd41bd8e3ea4c31fe404692610ff23294125921b2366047c3ff88110fca39b47ec916ca58b151c962521b8ff23294125949f266249843fc8ca524360d9c125949f208e1fe41f283ef268216643f78eb927ca423c8f688050de2476440890bb0ff63fc473687fd22023f649f192d71dca148c3e18eab1a4e3fb468a5047a4c21fe465283e5268249b440293e58fde3db2930c7f9194a092ca4f92610ffe047c99852618ff232941f7824b113617042de926d0ff6023408c880528263f540ea926125dd3fbe3fe91011fb2419c7f793e50b0e411a930cd0324361fe48808119011a32941f2934106ce092ca4f8599273620447fc8fd924c23e747cd937d25ae49ec8508ef0a4c31ff408c87f9011a0fbc9a08367049649849c1922d0a064d7290dc1190ff23294125949f24364cc43fb521b8ff2486c09c87f6a4371fdc90d8ca506ce527c1c493ef27124afc37b833910094afe3fc8ca50fde423a9c4d49f194a0d9c90d8d15071a4e243fc824b0b8216f493687fb011a3f54402901d0dee4afc69791d71f394fbe3fb8ef9293e32941b3921b07124fbc37b833910094fbe3f787f9194a0f949a0949f06ce486c68a838d2712092c84792730b821fec936808d100a40749cd93eea4371fe4652824b293e486c3ff811f26621fda90dc7ef24354146a4a9050a4373294a4f921b0ffe047c8409470a43704643fc921b0b82343c3fb8ef703963b7c9784ef78ff2329490d85c107ca4d047818d0f27120d9c125949f23d2201417788071dee20443fd93bf1f3a4f1c1e990251df23fb43e68e68a77f1fec3fc87f7027217046878ca504963b949df521b8ff232947c4921b211e34dc303927f0e85486e3fc87f724da486a69bc7f9011a32941f283ef26823e249c4824b24e61fec3fb813924da39b440281d525de4afc77c8d36a57f1fdc09c808d2136424c9b988069a6f0d9c3fc824b293e48447ce8f9b1a6e46ec88a92bf24bd4e263fc8ca50496527c9c487ff023e4cc43fb4d279cda4454693902aa7130464a4f8ca5271237bc1b38339071145766ea915ca713046465288050dee1fe43f5908f293e32941b38def1a2a0e343fc87f702721fac12585c10b7a4e243fd808d0ffa40743a98d271a622044852879d20e2201a6f7c7f7023237ba77bd0bb102137be6f787eb1dee1ff49c487f91d6e3be47fa8f051dbd3fd665285c10ff21fac8474eb7a93e37bc652836723b20bbc403871905ee0bb43f58ef71f121d0c90a8eb70ff5485665287f902721ff4125843707de10b490a8ff504be0dcc1bc945aa1473be4a024def8fd63bdc3fe92f127131fe409c8ca5049649b4a0988051e5e1d4c3fd86f724e53bde3fb8ef70fd6047c3fc9081293e) (ReplayFast.packedGroup 6 0x1e8c8b1506b901e46cc84493371f713bb6407949f0fea1fb49af5457a93a515a6d9d2630ff94e568b588951d7552765b6949ca3a71ff42f187fd101e527c3fa87e124c61e748b584f722c543fe971871b0e3243fa984c05f0fe6148c984541790223d24736547d8fee1c6c09c8ee125c63b340db91bd0e263b1438c880725f6017c3f9805900a6391ca3e87f511523944a0b90291022178c3ce916323a64e5483d8db3249e455c8aa8e15194e339c83c8dff1aae4e0477651d389ee3f726d9ce511c8e0cec38c880700be1fcc3fa88a9272a41ec7cf86b90f52493c26f88051e0a20442f18db3081247048e991311b7a4c02a0bce510e32201c38d87f702724bec02f87f300b2014c72392e3036e51f43fa91b3017e04549ca907b1f3e39943d4924f09ce339c70a8dff20f2355c15d917b06e20dd47d994170ff53a7611b94149ddb1ff46738ec51bfe458c15d84e722f54cae19d80910fe611ec04687f526563bb47c48e9d1e6221b48358eea9d3b0cec04887f308f64cac7768f891df242e404687f51d3a39cc3ff8f510fee45541da83b9071e33e46718d1f20f234bc1ba939f230e201c9e39064a73f20443f68249046e1ff42f1879d1fc20fac39c8ecea30f1fdc6a18f2b106a46f40db4e7386763be47a88e650fee02343fa8e51024608f48e8932b2172350c8148cf71dda391c667860d223e4e5435d92f500a6201a74ecef90b321ffc11e8d5ca2171ffc28f85eb22d54776408948d23ba08dc65287fca3bb527c3fa848b088a2044a4685991f463c642c7872d087e47748858fd91d394776a4f87f509161114408948d0b323e8c78c872d10ea10fc2cc858f1d3a3f648b587f723663b4c8ee4e9da48247769a08fad2526366c8ee51719efe216c8b85357a6ae201a789d3412229414686b9050a3a7474c1c74fd19f92179c2f192370ff542763fb8fcd1c8a3cf26ecc6231bb24272913c82d244e4f029a5cf5109ae030a808cee926e5452e1da83b919b7391476651b5900a0cbc17782891ec53e4e0c481b8a093506c8245443a88638ca9b4c66126d142be3f390ae9d8704e43fc5023a0461fda8c4ccd3019137d63848df51f2d421e3fb946d102605ec9454d439a864552a3dcdbd22614fe67828f890e8540d66698d15a8220e42a49d4930e893fae6888f62a39730148e58c06a4573d449bd51c7a38e20326e1cfc904ea39aa97ac38f071233e46728812a3e347c497a5277a4ee2032942d2850ff5350e6a18e64a3933be43a15131a26220126facdf50e8d4c0e0538dfaa4db00f406151159e6210e48a0546da8da1fda998c7df21d5527ea4f87f6994b0f94407879d1da1527e3fc949f194a1ffc11f811f266132963fc82471949350e0b38d42a4c31fb48414ca5994a1fb49304f81901a0c9c7c08d1d071d3296652880d0ff20f94407526182321fe404692610b321fdc88a87fd1ffa1fec77c926d0b761fe4652880d027239b488083e5101e51f41f49341293e4c0c767930d2392370c031880726be1ad49158feb1022345419385e71f1240d49fc87c328f549b63fc8ca5101a04e473681db07ca203ca3e926d210e462440287f31e620d8c7618eeb100e3e4c30e91b4a22b1fe4652880d07ca203c93087f71df251f49a08ecf0f3a2042930c11924c21fda8c4c7f9194a20341f283e92682527c046833b01920e3c66991892229498693087f9194a20341f4949f19b61ff48a585bb20224d2c7e88f1303963a747394f13994a20343fc83e919b61ff4808934b24c2452c2dd8f13011a48aa9a5c7f90272329440683e5101e0f9ca4f8d15064e3e241c7934b1a3a3e02808c7f9194a20341f2880f26824c0a761cca5101a0d6c7619011293e3e248c3838b100a34749cf514b8ff204e4652880d07ca203c1f483e7293e49b4843808d067620143f980c90186452c66a8ee3007200b49a58cef214e3f44808922b214a419266dc7f924c2329440683e5101e4d0466d93e11cde3b3c3ce881099b74d043fc8ca5101a0f9440793030272527c046833b01860e2401c802d19de336a9a5d34b076a32ba930d2610fed4626852935f100d49863fd87f9027249844089189223a504c3fe511d8ff2329440683e5101e4d04a2085e30f3a201c8b58fdd00c6143488e51898ff2329440683e5101e4d04a4f8e6f0396462476752618ff2329440683e5101e4d049814ca5a93e1fe4652824b24c21ffc08f93310fed49863fc8ca524c24d9c45088050fee49b412590411dca1e043c38f05272e3b7a820d36724c21e1c82090952366047c7ab5095a12a527c930833d26ce228440292e5100e1e048208599194a0d9c3fc824b1f960e247f68f8907de1fdc93686f10eea1e1c8408fbb1ca202643f988111e323ea42f38d969f771fe49b387f724c2527c65283670b322284402926d0f021e1c1258fbb1f3a20440d685e71f8e3de2840c7f926ce1fdc09c90952082166465283ed24c2228440290811d3e32943fc9261067a527c1b3838f26ce2044450880524da1a5c3c3824b1f3a3acc78a87fd03964c4284ac7f926ce1fdc3fd9261067a527c6528367071e41042cc83ef07da2284402926d0d2e1dd43c08787049604e44088dd5210207a484a8f9d1d3f0f4c0d593c0a12b20443fd93010ffa3b6c84a5081994a1fe49b39261293e0d9c408824b208216641f783ed1142))))) (q (q (q (ReplayFast.packedGroup 6 0x10241c88ed30fe628bc3cd8aeb1306304c292851f164226d41f490731c861c4ca00930d0e963af46ea850709ee142c77c85ff0b2e16644ce8a5f245e04e476f9155100a2dcc01f865f0c463b5c55494790ff6405ca39919308aa412a721c3e707ca203c73992870ffa3e5c3cc87f720e646cc19d93411dda201c94a8389081a0e447008e1b1ada1d2c77c8599282a04e47658e429adb0f944078f970f32380470d93411dda201c8d9949f0fea148c19d87f71da61fcc3cd8f9b250e1ff428f8e7307d20f9c97187a90e361d0409c92851d964a947348e47280e12dc8a18d6d100a4a3c8078fb703d244ca6b6c7f3096e368c3fe862121ea190476b900b1ada51a42a891a12346171427785c31f6e1d941bd915ea80f1ff43fa8dd522be1d943b187fb1a8e07449ea9142a0e742243a2874d1df24b8c389813920e54a567c482ef100a4a54971871b0e26380409c8e1b0dda501c7665295a52a1bcc3a64f97a50e1ff41f2880f293e1fd419d91b3164239cc1f393411fba3b3c79886b925c6420c7cb87131eea1fdc7f08139250a380488d8e1b07223b347c48ef923e93f86708928715d64d041f2880f293e1fd47ee8f6f100e420c52f83e71d9e1c4c9539305216e26d427b899d2322441c7cb93152386294c85f8abb20c2435c51183e90d723af45d086b31e62148c19d8983182646cc64187f7145e3b4c51b9281149e4004a229465156e38cc868905f21b62acca4a90d3218e51245b6949d21923a2c942911b071e0e442068c731fc23ffca0f8e9505de36ec7508e7b16e637f46ff93071c1e462c784943ea50b1ff4a4f87f50a460cec8d98e7307d20f9c7e48fd90bce3ddc94292a30ff53dd6a4f87f5250e1ff4291833b236639cc1f483e71eea3f247ec85e7250a1fec3fb8f7725473b2c9c990791a193dd61f2880f293e1fd49a08ecf1fba3dbc3898f5d0e5e1cc439c8f97262a420c1f392a714be13dc4ce83e90d723af4971850b0a0e4a1c57585230676149428f91b3164239cc4da8e6b1eea4a8c76987f6a5474c1485b9191220e470c52990bf1576418486b8a2307d20f9440786b91d7a3cc419d89831826320c3f99281213e40047d694651a4a28e45548a2f149e2ad4719944521a2417c55890db2356434ca4a90cd21c25124a1e8b6d21924a8c5b98f0b283e31cc206877d22ba0e3a785d3052322441c8e18a53217e2aec55a90d121b6525485b906121ae2db486491531e154a8e3fb88071e620cec60982ef25463b8401e83bd072210340e481cd018a3ca46398ce319563bfea43941e9eeb4c1485b9191220e470c52990bf1576418486b8a231742201c798833b18260f94641880f07d220145ba82ef25463dd477f8409081a4a0484f8c732002507ca328a39149e511455b90d121b652548c2912d1a4a33543fb8a2f251e47fc74a512da25a2012943c3e5101e527c3fa833b236639cc9a0879d24c63294a2085e31e621ae428384f70a164b8c40390830e264a1c96c92a3071e201488d8f5d1b1e177c0c68d9b1b1a40fc7d64d8fa202363c6ce92411f59446e1f48dd51fc14b661f2880f293e1fd49a092632882201ca309287194a1c4c3ce908325c6142c27b85070d661ae42f185230676149428f91b31ce60fa41f3840925b23be480d87390bbe1fdc9c68e9d1bfa386c2d38e00a5b31c4ca4f87f50d661ae479885e30f3a4b642ef91012482446c9708fad1b1e3d747008f6729263f82970c5e30f3a36746c48f639eba4e346fe511b8fe6201417783911baa3f84398872f1eba427c6c7912da25a446c1478f511ec54b6638992e3031a4b647ae8d9b1b1a40fc8968fad22361fdc402803f05de0a3c7b1503f80be40fa96cc5e30f3a4e347f08dfd1baa383c1c891a51f1220143a286ed1c021fdc6cd8d8d1da63eb2943c3e5101e32949a0949f0fea498c38984f70d723cc42f1879d067646cc73983e907ce4e0c8b18d991be6406c7ae92871c01406e2be8ef925c61c4c762901b0fed39ce1f2880f293e1fd44da8c8307d24d040f58aa91ce6291496c948d081a09dc6398b211022507c776880725c23be42cc859d0b2e297c51782370ffa2ba4954879d24c63294a3085e30d721acc97187131f621ce475e8c13036a3cb498a8983271a391c3f98ee11bfa49544028b7320c6147c4b59192a5c34b644088277081652341f2880f293e1fd41f49341046e1ff48e9879d24c63294a3085e31e621ae4389916b236613dc9c18d991eba3804943d2871ece524e6ea8de729254b6696c88109b4b1fd46d18da509564b8298ad3150ff640ec3fb4eeb829e1fda785d30723254e7e8d9833b25414b661f2880f0fc2527c3fa83e926824b642f1879d24c6329479886b90e2608dc11e833b273e474c8b591b309ee0e3c79a8dd51e154e7e1f2880f293e1fd43f0934125b2498c0f58e731dda201c652879d21060cec97186b91e62178c1f48ef90e724e7c0da8f2d271a375472387f3071e46cc9274fb1a5c61e742f187e1293e1fd42918fb11df21ce40da8f2d271a391c92787f2a5b308dc3fe51319f121d1a8c4d1b30a460cec8c4838e9f7b20147de91309ce70f94407949f0fea0f9c9a08237047a1ff473988110fc2178c3ce92630d721c4c76291d325b21ce49c68eea994b0f9440787e1194939ce11b87fd07ca203c3f68ca510213bae3fe8e7f1bfa) (q (ReplayFast.packedGroup 6 0x2bac51783e5101e3e5c3cc92951ba64c54a1087fd245e508c85b8a53293e26d48d987f50a460cec3fb8ed325023a348838a23146e293c7548abb20c2435c7088f9b1ce6320c1f483e72682030c0648ead201e00e44028b731e264b247768ba11b2a297c09c925122ae4624a22840d156e31cc868941f21b652548c292891986332c666817d28db51b41ea81b6a5132bac3fe898318264a2477f8e95133a266c07580e520693bfe77f81fd158239ec6ac9307014e027c9005189a366148c19d80c90ffa0e241c7918905d6338c67b88131e563e4a67bc7fd02fa33dc8ba4d958fe6203ca4f87f51f721c6c2cc848b0a86163c2838d94a5930fa41f2880f293e1fd473991b30a461fdc19d80c31e26403c4028ead252a374c94387fd245e3e5c3cc93151da64a043f98a2f1f36304c4da8c8326823bb49648c73283e4c0c95a8fb90e36141c8ee52b5a01e2dcc061803901922c845759421284642dc5298e8d220e288c51b8a4f1d522aec83090d70ffa297c0e4944525122adc6b692b521a2432ca4a9184a6070fa41f2880f293e1fd473991b30a461fdc19d80c319064a1c3fe8f97201e201478992c918e6507c9a08eed1df22dcc01c8ead01922c845758a2f0f324a546e99315284248bca1190b714a626d476992811d1a441c5118a37149e3aa455d906121ae3e6c60983892312266c80094651c663a9c55b8d6d21a2432ca4a9185260644c438d92b503924a22981ceed101e527c3fa91b30a46403c4028dd3245e1e6498a92810fe6304c292851f136a1f24398872f180e427c95a8fb90916150c2838faca56b297c0e492b4a59305ac77c833b236610349f591c10e8a1f2c9648e68a5131ff46028df72396334c0ed9288a56b2c84a108a531d1a441c5118a37149e3aa4a228ab71ada431ca249423157643448659495018605ac01c80c9256a2aa47f88ab11582439c870943d22a64c0ca434eff8ff62b0c94f80a101564802964c5bd1fe21fea789c3e5101e527c3fa91b30a461fdc8078b730676030c01c8ead01922c849438aeb145e3e5c3cc92951ba64c54a1087fd245e508c85b8a53136a3b4c9408e8d220e288c51b8a4f1d522aec83090d707ce4b044c18c131ce6320c1f493411e620d5c78993071a1a4b8c71c87fb158251942f38f451c66436c7539495156e46147a590c7289231547768fb91742297c82f8ab321ce4384a1e92c91df24ad40e48e691bee37ec2de80a718e63bfa964d49d16d22df45cc8e530fee04e460992c91d3a4a6c8ab81af02a6354c8e582cd16b62e245b193ff17262de48be8ea3171e39f4a258c1720ba30549918e2d21623a0a95ac16b19a94b2e3f987f51a8e37f49659142a52b46cc1f2880f293e1fd4291833b0fee3b4c3f98f970f363e6c94385250a3e39cc4da93411dda4a5439987cb0f921cc47ae8c070e265004986850709ee142c4ce92b51df21cf439d81391dc2201431191051ea24d2c8aa8409265544163f9910526a23b5c6b491df1bf94ad69a083e5101e1c4c88a9401100e0cec3fb8ed30fe628bc57587fd1306304c5908c8307ce440c1c88389080a10242068c73283e48bc09c92b51dbe455c4028b7321422aa452f94790ff6405c8c98a1b2042057c1ea9414a56b1fdc09c87fd245e39a440383e5101e1c4c8818a2f2322441c74d9341222a50045d0833b1da61fcc575898316420fa41f392b5252e2aa451b8f3f14aa50bc55c906121ae07240e68a4f19aa3aa455a90d121b65254878928f1bf60dcc6968d3106e244cc8ba81e903a20994756900f04d23cac4029197221a188c73a528f8fe60cec70a8d1f1a364a3c1bc8dfd018a2d6c8509299005a05945b58a5f251a28648648e94a1e307340cd81891d96062c0cc91111a5a33f46fd8d1b06f243c295aca2f2322441c74d87f715d61ff44c18b210ff62b0c0e8903b253e288c71e8a3728ca295482a942f1d5242dc55d90b31e8a435c86d94951c8643dc6699133256a2c84a228ab71ada431ca248b6d2192454ca1e90e121ce2aa45584e439eb605940625295a6820f947768ba1100e28bc3fb880f1f2e1e649438aeb0ffa527c3fa85230676260c60991b3164239cc4da8c8307d20f9c94a8e431e620d5c7898fb9260e4b8c3898a5f231e4c54700922f02724a1488394211c364c1452992a51446505485b90bf059a0b4c51b8ef915762e245278e6920c2511486b8ab721a2436ca4a911920e6501c6028f85080a1034639941f1ada431ca248b6d21924304a1e90e1226a1fec0e8937b21ee05947ad51358eca2aa466a8ab11bf6439c9478ac10b5643dc89c8637226935b68698aa91561501e1f293411e623ee43fb880f293e1fd478992e31ce64a1c3fe83e71f2e1e643898e011c363bb44038139254a391c76592852366148c19d8ed30fe61e6c7cd83e907024aec40294071ada188434a84b721e94aee807803d2575446678286ed22322012721c3e707ca203c739949f0fea4a1c3fe8f970f321fdc9a08eed100e4a547cd8523067646cc1f483910712102472191611c021bb46f38805251e403c04381e920f24914698948522bd45863fb87fd067646cc1f386f3100a4a3c807803d03da07a483c91611e5234c46a98ecb2265390e8d983e5101e527c3fa852306760f9c73992870ffa3e5c3cc87f726823bb4403929519060e242068c73283e) (ReplayFast.packedGroup 6 0x4c3695e934107ca4a54652880f0676111430691b31dda201c739930d222a4e7c1c787f727f2474476181cb19ca405467a8d14a57b0f94407949f0fea3294291833b252a111430691b326823bb44038fb90e364e7c99b92bd20d6440c6fa88050fee1bb47698d951c01329665287f6a07f490481f910103a2473a8cfd19f0ff9422e2228123050d3296652934107ca3bb440392951ce6203ca4f87f521161c6c72d81cb00b2014c09c901528fa42a48ce907b1ca239b4222833b024641bc66a8ced050d467679884450676048c14390b919ea4bd2a3ecca507ca203ca4f87f528fa422c94a93411dda201c7398e5b2612467479886b90f521ce480c833b02460e3c88d8810a8fb1fec854d08b252a072c09c83e5101e1c4c38d8e7326823bb4403901507ce42a476587fd1d8a51f4a0b508ba6820f947768807252a203c88a844521162014177833720d1422e94a8123252a111473991d107ca203ca4f87f5261a4a5419d92bd16e64d047768807088a445483482f32116354460986b30d723b446528ba1136a320c1f4827121e6381467287fb1582405c5179297233a4fe4881921d0e86260c8768ed3262a31cc7c086ed19ae441c554942114464ca470094651022507c79f8a37250241543ce8ebd14aa3d0c75487fd15d650bc7538abb156a48bc12890b315623d147a590bd21ce436c86391a90272438470f8e292172389c86c918525614a5e94a83e5101e3b44672827126823bb44038e7307ce166409c901519ea34541da8ecb0ffa1e744084d159ce6201c09c901507ca203c94a844506764d0488a90691da24554016941103121ff43ce88109aa34a541f2880f088a4d0488a833b02460e3a652c7f7252a11147e48e7302464742826cfc91022179c7ec85e3248e41347bf529587ca4d0494a8eed100d4a5694a83e5293e1fd44088ca51aa23f643fb8d15027245ac77c916d0ffa07443fd85bb1dc22dcc5908a5f245e4c1485b8aeb158242cc86b8aa915723d1486d9495230a28bc4da90ed220e3a6c52990bf156a3d2c8639449293a3a2c2de8c7313060fa40ed8df71ce6320c1f39341202a3bb410d8ecb1742266c94b941f146e293ca228ab121ce4384a1e8c13231532963fb813910224a5473983e5101e527c3fa93410f3a498c65294410bc61ae4359880722d63be497d87391c8e017c9c692589aa31fdc68a81391ce60f9c1f293410ffa35441da8ecb1dda201c8bb90149aa3345452f87fd245e4c1485b8aeb0fee04e44089295164239cc1f2949f0fea26d464183e907ce4d047768807174245dc80a8d511d96062c0c4817d081a3ddc8108c7322da507c517915722aa42a4a108ca71aa61fec5608a5316b616ec85990bf21da2aa473690d715762ad47708039220e021c7a28f4b16e6472c51190db218e460c51b94952892293ca4e94451d162ac487390e1287a304c8c551778ffa1fdc09c8811252a39cc1f2880f293e1fd41f483e71df24e548b587fb1f923ddc8bb8ecb205a3e6c9a28fdd25c61ae495292751c8e3e7c7288ff09aa31fdc68a813910224a5473983e7202a3b2c7bb916d22ae42a46a88cf10ff534569a083e5101e1fdc40892951ce60f9c2cc926122d63e6c3ce8fc91eee3f648168ecb0ff94cf65c98ea31d622e3c6fb933c99e316f48175295a52a20427cbc7fd017243dc05480a506ae3e5c899902d202a334c0748cf11a293e5e1ab80a5015205f40c49411072234b41b890431e56381c0cd9110a52b0f949a092951dda201a94ad29523660f94a4f87f50a460cec3fb8ed31f2e3e6c9438e7307d24d0475681e925824a1401e8d9510094a163f98543101e527c3fa848b0a460cec8d980c50b324a1466991330e364b9a942c33b236636547dc88051e6248d2960cb21250e2bac51783e5101e3e5c3cc92951ba64c54a1087fd245e508c529949f136a46cc3fa852306761fdc76992811d1a441c5118a37149e3aa455d8ead15522ad486890db292a0fa40438df703d207b472890b720c2435c1f392c11c223e6c60985250a3e39cc641934114be4a14a228ab121a6431ca248b6d219232fc9288ef9039a39a47768ba11dfe3b2c6ff9133205a3c4466e8e0d018a334c9578409081a3d4c63981f91956507c5609459290d383672383d50fe63e6c3fa803f005a00f479588051c1a0adc7058e1d1dae1ccc3108fa324ea1ea48a14eff8fee073451794212846294c7469107144628dc5278ea915762ad486890db292a42dc83090d7288a2ac486990c728922db4864949d1d16148c8d98df70676260c60983b51dfe3d4c01e80b916e625a471c94651c66417c8d590e1287a462ca0f8c73080e16f47ad4effa842508c85b8a531d1a441c5118a37149e3aa455d906121ae2db4864898302ca055c06287fb158216f48738c7321c2507ca1e8eff218149465758a2f2842508c529949f136a3a348838a23146e293c7548abb156a434486d9495216e418486b8a5f288a2ac486990c728922db4864949d1d161fd42918e831bee1fdc3fe89831826320c9a08ee124a22dcc8ab91551dda02e45d089691c725194719905f23564384a1e8b6916fa2e6472990151d9642a46a98ac116b646a45b190e516f246b48c58b9523623a8ca258e7d20ba305c60a93231c5642c462a8e2c997f1fdc65f8cc3199633340e4817d24a251b2756cb21250e))) (q (q (ReplayFast.packedGroup 6 0x6bc6a183db28fe4ebc3a98e7910214ebe09187fb018202e41c48275275e074c79950939c8e048c3fd87f9212643ec72d93db2682450287dce472126048c40793db9c8e527c3fa87f903964f6c0d790fb091638bc3f950938ff2424c1f6880ea1271fe472d93410ff20fb48a04d718c1618243fc949f227e20342de81390ff635c4849880f10224c4488f8e511fe21d4c6d953118c164c44304913f101a16f43fd87f9293e1fd409c8d712126203c69d8d3904f63364402881104ea1acc35c93b3268251ae40686f7101e527c3fa87f91b2649a473c923d28d54ecea4f87f50c1617f4304913f101a16f43fd85c10ff22aa44da81391ae2424c40786b90d6634ec69c931104f633645b98c8318e2507c4088e19182628bc81d942113064a7c8c79107144628dc52a942f15723cfc5618f45219e1c6c38487a90f5e4ecc87f8a5f23ce4ce49108dfd217e4a047cf87fd15d6138455a922f21b6266c7a583f3149e387c85e90dd218e3af4a228ab3235638a487091851c4e4314a2b53118c1644fc40685bd0ff635c4849812326223cc46b05311901e1d4c92581cb050d358630586070bfa182489f880d0b7a1fec2e087f9293e1fd409c8d712126203c09186bb0d724d046b081cb0f524ecc9889339279d35864068123100e467440286f71d9e4874834833d27ba2042849c3ed0ff135c630586070bfa18243fc949f227e20342de85c10272048c3fd8d712126110c6b08ec91f36110c09181cb1ebe4f6c4038f9d1e620d6489092c71bea4dea764c7f902721fec40681cb27b6110c091880d293e1fd43fc81cb1d924c4440887fd229a458c27184dd09ca440473692412682394404387f324ca447c83b901124aa4f4c798921b1b56201c7c482ef1bd6359c3a2906f10093586a4f87f91ac24db4971871b0f661c4c0e581b7223e4c448e78e511d2d4db66b0880d293e1fe40e58ec926224f6c40887fd1e9249049a0842d0fe640443e04d61a1e6072c14350939ae2182c2fe86090ff244fc40685bd0b8204e43fd880f21261fcc6b08e6d1fe23d244084d61901e527c3fa8e51223e3e7c35c8d61249e4d0440793b31d9e1e7440853b38f524b726b0c7f9012e1feca4f87f50ffa093c0e892751ac23f340e58e6501723cca6b8c6090ff2527c3fa913f101a16f409c87fb1ae2203c9d987fd1fe207447288097223e3e7c35c818d26d94ece3058607227e20342e085bd0ff617f430487f9293e04e46b890930fe6203c09193b31ca2021c04b911f1f3e4d3c798924f0b9e17342e88807271a467440286f726d6484490e939f1fa637cc8f3536ba5d20e329c6cf310246203413d8811271a1d643968ef5234a201437b92690e9e4dac7629014a767203c091900f100a203473693b30ea6527c3fc8811291e49a4927509382461fe404881cb1c5d35c63fc913f101a16f42e081230ff635c43f98091039638ba6b8c4430c16181c2fe86090ff2527c3fa913f101a16f42e0813902461fec0e58ec9262220443fe93db291e3cc475a90111f3649941f793391f3e48849e98d7109ba36ac6d38807233a2014849808724363e247e287451ace41be23c906ca437048c834838d1a5e3c5a849c7f91cda424c0ea803f25de3f1490d5339a93e1fd43fc8e5109fa4ce2a47c7f5223e3dc497584b709ca173c9329254a0233cc480887ad1f394f6e1e9939b27b540467988f9d1d6a499492752dd901a4b74932536da6da1ff2901d079203944fe65287f8a2974b8c1da83b91bfe38447d381cb229537c601e880500661fcc30e8df1227e480c6e690109beb00f440280330fe618743308df5291d467619c82ef257542a62e08f24a8fb3f347944cdb8476336aa21d191220e3a6c52990bf144628dc5279445156e3d2c8698ac11566417c94f94429beb3ba46e6913e9f230e4c425838c9b5336a47c851818ffa2bac9179180a2f3178c8bc4e87a31e441c74d8a53217e2ad47a590c72892288c51b8a4f288a2ac487390e1287a2da45be930515723d1486d94951e7e42cc86b8b6d21925274745929909c2267474351a79b3e37a48d3531d89564c72a35ce511f3d35963f28d649ebf0d847af4e559caa1fd295bd2b70ff94a0e8c791071d36294c85f8ab51e96431ca248a23146e293ca228ab121ce4384a1e8b69260a2ae47a290db292a3cfc83090d716da4324a4e8e8b2506513c994946a9cab39fc72a506ba4ea266a744cc131d11345638f9368a3a31fd48a18f63a4de39fa871d421101e527c4da918f220e288c51b8a55285e293c7548abb1e8a3a9c55b8f4b2196525485b90cf21ae385c77688110fea1e742f192631d9e420c35c871314be304c82f8ab321ce4334a248b6d2192454ca1e90df21c64a0494c8f62a79b4384a1b8aeb28ce519298cc2371d9640529a7c7f50d764d3a9cfc71322054c3616682cb07254af692f84f722d54d6640386bb26b132961f2880f0fda4a52739cd251ca239b294ad2951ce60f94a4f87f526823bb44038ca52366148c222833b257a4c34971939f26320e2c3fb93cd007247429e6d29507ca527c3fa9341194a11148d98e73261a148c19d8eed100e4af4971939f07120d5c3fb813907160fa41bb8cd51bf547468e881cb027200b49e6539f8676111443682eb05e60e3c3fb91d1039604e49cf4ec38fee474476181cb273f339488ad0b925e5) (ReplayFast.packedGroup 6 0x519482a8ea9156a3d2c865949514be522ca24949d288a2ac48739437287a2da49ed8b990ff2385c638889b25c61ec43d5906724e2517c37b88071742454c62a914f1cf6394c8f087130e123b548be8e0124523a147838e2d23aa4604a238e212502503481f52718f661eac3d893af0ff21fdc09c949f0fea16f43fd803301821fcc7fe8e6d0ffa3f6492f84df0dee3f046a39270a6e73fcc4088339100a1c6c9d787f90fee04e4a4f87f50b7a1fec44d913f26e61ff43ce85e326821f048448e6d257a15fc7a450898ff202448445373a75e1fe42de87fb03a249048444d619d0620447f98c131ac24dcc5d09349279d480e1b087f9049204e490193f386e234b41b993f2a79f4ebc2e0833916e644fc5908aa9145e1fdc2de87fb20765084a4f89b513064a7c8c79107144628dc52a942f15723cfc5618f45219e435c3fa832906664ca471e946520aa3aa455a8f4b219652548c2880510960cf43fc8ca518e2226c62a86f723c239849e7937b20b2385c6838e7b0fe637dc8448a5f049204e4a22948b28722ac4a24917d21ce52747429437172e3c1ca1e8e531c5a2da49ed91d517264604751879d1cfa305c9918c1520ba512c5c78b7916c62d745ad9231262618e46a38ec129224cc477c86050b2e16746a18f5927953b0681d8e190e9e3f343e091130d72388494c8dfca1131fcc9d7889b0dee3984a4f87f50b7a1fec3fb87f9227e122c84485990cce442c3a581391d821cc43958f190b1e09249498e011de6427c3fe8fad1ca23fc2949c74f25254f3e9d786f70b7a1fec3fb87f9113600cc060816502c61fcc9e785990e961cac1248ffd0ea63fbc73653cfa75e16f43fd87f70ff209241ed8ffd281a39b40db8fcd03263d229a4d3731742358474188111fe64ebc2e0833916e644fc5908aa9145e1fdc2de87fb20765084a4f89b513064a7c8c79107144628dc52a942f15723cfc5618f45219e435c3fa832906664ca471e946520aa3aa455a8f4b219652548c2880510960cf460987f9194a31c444d92e30f62419c62a91e10e261c2438d8e0114be092409c9491018205947fe8e6d036e1ff49128f48a9232aa481d9421293e26d44c1929f231e441c5118a3714aa50bc55c8f451c7a519482a8ea9156a3d2c865949529165124a4e94451562439ca1b943d16d24f6c5cc8e530ff24dec82c8d071cf64a046fb943922fa3a147838e2d23aa52448c053739ac23fcc19c880510960cf49d7949f0fea1aec2e085bd0ff61fdc3fc889b280a1bdc3308ef90c0a09241ed8e8f26e6447c7288139269135863fb8339100a527c3fa8d6100664d643f94d61a75e527c3fa87f70b7a1fec7f985c106722014425905926b21fca874c7fd03a244ca82cc7f9012204fc06581f521072184736545f8fee04e48518e649fe73fcc40853dd8d761c8c8a04ff398264d047f9833d275e226c3fc8ca50b820ce440286f519062dcc89f8b21155228bc3fb85bd0ff640eca10949f136a260c94f918f220e288c51b8a55285e2ae479f8ac31e8a433c86b87f506520ccc9948e3d28ca41547548ab51e96432ca4a918518e24f74776871314be201c5d08e79280241e475e945f283d3fce9a08c83275e170419c8805067a304c3fc8ca518e2527c4da87f50b7a2b0c3fd8a2f0fee2aa444d913f16421bdc7df8eed18aa20447e090671f323804741941f231a4f7452f8ff2a7bb166438d93dd21053fcea2e8ba1100e0ce45b9903b2842260c94f918f220e288c51b8a55285e2ae479f8f45219e435c1948333265238f4a3290551d522ad47a590cb292a4614425944529162ac4a2490e7286e50f47f986b91fb6498c3e287fd15d6301c91790589fe737f486e8ff2a36308dc920545d8d66517282cd03b2842260c94f918f220e288c51b8a55285e2ae47a28e3d28ca41547548ab51e96432ca4a8e331d4e2ac487390cd28925274870943d16d24f6c5cc8e531e7e433c86b918520be46a4872944f1c4a2e547518e7d182e416460a905d28962e3c8d88e7b21d24dec0199280a75f4ebc3fc5457822a029406250dd99fe3af48a95467a31e441c5118a37149e4154917946528ce1ff2a45d0c7219a2ba4873922f291545fe5b58b63170245faa1dd421231e441c5118a3714aa50bc55c8f451d522ad47a590cb292a511455890e7219a4f34a1d4e07807204840e6805905e6381a99cc7fb04be02947994e8983f605940634e87a842463c8838a23146e2954a178ab91e8a293c7548ab51e96432ca4a94451562439c8669449293a2da49ed8b991ca63cfc86790d7230a3a2c94c8e87133638848748e25172a3a229d9c25d04be4a326d9c80706ba0bbc1448fa4a623216c0da53db96fe2df49c78b62a1f746cc1c752b784764ada7bec05f1ef93e2e01e8b729d7b3af440851098f4a3cd284cc5e30fce45aa9d7cca51019424e7708804a3df391c77c92e30b1247ba8ddcfc9012e41e48dd919ea27f44fc3fb4d71810e407289fc7f9047a182c30385fd0c121fe4a4f87f5227e20342de85c10272048c3fd8d711c8e424c79888890a02201c9d7880f0886467440286f72132391ca4f87f50ff2122c3f9803301224d048848e6d1fe20a5488087fd22de16142c08561225e3e2c3a553af9c8e20343fc8e5b243a391c09187fb293e1fd43fc81cb275e122c3f980911c5d4ebe0e587fb0ff2)) (q (ReplayFast.packedGroup 6 0x3dc67b893af0b821fdc7039203190644fc59085bd15862aa451787fb20765084a4f89b513064a7c8c79107144628dc52a942f15723d1452f90bf156a3d2c86594951e7e433c86b948b28922db486487f528ce511455890e7279a50f43fc81391ac2304c6528c7111363cc435c86b307223af440892491baa178c3ce930125d23b3c76a8e7f1bfa4b8c92f8e0f241a43dc9bd8dfb1c863d6c016837706f205447d98f2b268e32ec888520da2a6507a7b8d3af2406226c408934124c549be34a926ea40735849018f71241a0d842198388a41b3dc490193af0ff2170490680910fe6021c04b8e511ac2527c3fa85bd0ff61fdc44d8807269e18148749405100a4aec21a881107221e7492490709ee3480c9d787f90b82483404887f3010e025c7288d61293e1fd42de87fb11363dc4403934f0c0a43a47c487190e8620443bf879d20e143a63fc82490fee04e4a4f87f50ffa10cc1f6842d08720e3c9ac8805007a4d349978ecb1a6243a27b8cf8924064ebc3fc85c1241a025c0438df701221fcc7288249227e2c842de8ac3155228bc3fb87fb20765084a4f89b513064a7c8c79107144628dc52a942f15723d1452f90bf156a3d2c865949529165124a4e87f528ce511455890e7279a50f45b493db17323cfc86790d716da432409c8d6118263294638889b1c0e0bac1778c55100a1bdc7b885fb0c0a50149cf921d0e8a2e843d887ab0f6637b4729947b0ffa0744219842d1dba3e5c06288111d06479c01691e1250238e4a329181289e45f47428f071c5a475473d93b31d8b491c83c547b87b61fe41248139293e1fd43fd947b24be362c0d881af07da07247629163042e06249f892a4a8f7201437b84df09ca3ba47df947b1ec53dc69d782ef100a1bdc1ed85c10fee381c1b08f8924061fe490680910fe6025c728824902723584a4f87f50b7a1fec44d913f1ee245ac77c859d0b2e06bc0db90b91c8e32c483d8f9f0d721acc7a484df249e3ef67748fbc9e93527c3fa87f90ffa07440be9275086610b497a91709ee34ebc17788050dee0bac1ed87f71c0e3e243fc80910fe639441248139293e1fd42de87fb11363f242fc921d0e8a1ec43d98d9f1ee241ec88f81b10912406c3fe81d119a245c40c491bb01ca3ecc8f25203a75e1fe490680910fe6021c04b8e5104921fdc09c8d61293e1fd42de87fb113644fc8d98121022a02fc05b934f100e0d841ed920308660e4c7c482eb05de201437b8f4922d648743a28fc91b3e1ec43d98f7120f6447c0d8848920361ff40e8818b23d63cca80dc80509be13947748fbd1ec53d269d787f90fee04e42de87fb1df23cf40d781b719623eca901d3af022a04848d987f9049216f43fd889b227e0e0c9018ef922d610b48265203900e0f6c3fc82490fee04e40d781b71cca32c40a881551f660ddc901520da75e1fe412487f702723584a4f87f50b7a1fec44d913f1ffa50343a98e6d0ffa10cc1f7842d087244040ea920d1f220e2482692e9236620448b58f490f3a4e0c73f86b920361f02906d3af0ff209243fb81390b7a1fec7fe87fd1cda35842e0889b227e483406180c7236642449ad8db0a41b483470b93af0b7a1fec3fc82490fee04e473681d5220210e421683ef08663ff43fe87531ac2527c3fa889b007a00cc40287f322f60e3c1ba904d25d2204498093830ef639fc35c8f62a2f74ebc3fb80330fe600f4402802d1f1248343fc8249027210dc73685bd0ff63ff46b0949f0fea226c8d98115070645ec832921d05d63be40d781b71e5606047a48810a2f74ebc3fb80330fe600f4402802d0072385c3fc8249027239b48808437087210b421985bd0ff63ff43fe940d293e1fd444d87ab0f663dc479384df22f63ba46ec8cf3035e06dc98691cf100e17e4a024cf3a146072470488069ec7351c7b1520da75e16f43fd87f904921fdc09c8e6d03aa10dc21c842d07de10cc7fe87fd0ea650346b0949f0fea170444d8dfb25de43dc70a91b302420454063939d006600b440287f3241a0e4c67987b31ee2137c2728e7f1dd2351c937520da75e16f43fd87f903aa1fdc09c889b227e0ddc8268d1d102245ac7a48ef929364bcc9064cf38ff63e24832921d05d63be40d781b725e63cac6798f4f080246f26b0d3af0b7a1fec3fb87f906523fcc6b09079049204e480e4d619fe610ec9d785c10666341c6fb8d611d0620447f9833916e644fc5908aa9145e1fdc2de87fb20765084a4f89b513064a7c8c79107144628dc52a942f15723cfc5618f45219e435c3fa8329265238f4a3290551d522ad47a590cb292a4614402833d18261fe4652889b02724dcc52f927128be03047fe87531cda1ff4880879d27061f0435c86f71f8239faa2fd13f16424ebc2de8ac3155228bc3fb87fb20765084a4f89b50b82260c94f918f220e288c51b8a55285e2ae47a290551d522ad47a590cb292a522ca24949d288a2ac48739437287a2da49ed8b990ff204e479f90cf21ae461463887f51136517c37b8e65100e2e848a98c551df2472473d8e5323c2442c3a58667172645f43988ea31d0a39f47838c171c5a47549919181182a1e742f1905d28962e3c5bc8b63208a138c92f8e6d268202ec99d5271a27e2c849d785bd15862aa451787f70ff640eca10949f136a17044c1929f231e441c5118a3714aa50bc55c8f451c7a) (ReplayFast.packedGroup 6 0x416c9d14f9d9f3a203a841d0830ff14e569ca87fe9fe73fcc40752b7a56e1ff28b8d1710ff94d2e8d9934aa8eb51d440652c58e4e4b12930d261101d370ea468dc2a6870cf49a150e98b7a4eba925c89b275d4a560918ee79dce1fe43f4823d22464a546c5d13f1eda3e346c588049dcf3b9c92587e90d76201c19e90e9100a048c950921d05e60bac798838f0d1a1acc77486990ff21ae411e9123050e4fa43008ce5202a42e467a92f325ea0f6c0c481911d9e1ff48798e7f1abe1fea773c7f902721fda874d24b0d76397c403524ba93e1fd272fc12305de0ce495053d98272362c9ec8ee127ae20429ecd4050fd216fca4f87f527b24d7c40387f7024646729ecd13f280a09046ae540588861fe411e844510aa50143f493d9100a1bdc8a78e5f03961fda9ecc445280a1fe43f493d91b16453a9ecc8551cbe072c3fb4e5f9cbe225c3fd88110eb244fc3f48f99293e1fd489393d924d6492c87987fd0d7248346bace7f1ae9397ea0287e9088a3db44028f8d1b161fe2a02c445293e501489f88550fee072ca445405867a1fa4408949f0fea4d7c4038855280a397c34b90e90fd2527c3fa935f100e20447cc88551dce3a648e393470e364b8c8f4880505de1fe43fb81cb1cb6383c3d493092911383e0e587f5207206dc3fc8e0f28ba3f6c798839122ca4bf4a448d2f042a08742918e6d1aca3b128b2c7fd09be169c7e991649d331fa440891c7268e1c4ca4f87f51df23a643fe879d09be169c6ba93831b5d3b9e3f4949f0fea4d7c40391e9100a0bbc42a881128ba3e647678ee707221e743fe8d931c1e527c3f488551d321fdc0e5903925fb1fe43fa948925fa4e8c736809720993a663f491e9100a3a643fb8ef90ff240e480a818b0306478c76f4e999df216649ec87f70ff640e474c875b25f249ac87e925b1b05501640887e9293e1fd49af88070ff2501440286f71c964f5c76a87fb1d1a4b8c91c8ecf0f3a43cc3fb8ebf0ff93a364089405100a1bdc9eb8ac30ff61fa4725926916e6527c3fa8e8d0d721fe46388c83283e21548e3833d28ba39646c98ecf249a43cc3e187f704f61d2c81c8ed30c1a1fcc803946a9cb3527c4da87f51b3246448838983253e38f47498e370fd22044a2e8ee90ff22154609833d1f324d7c4038aa91e7e1c6c389934714be4c54a199465157228e47a28a55219e42fc55a8f4b2196522c70f8e29230a1fdc51781cb1cb2381c81c8e5b20aa1fcc94c90b9200e405402994451a8e116c6ad8ab11b1a439c52394371c4e43145b490dd27b648ac76b863b16ba45fc60391cb0f9e05f472e5405a93e1fd47468f310ff221543f48811067a4d7c4039405246a489c3fd4cfd805e02a40625239a5c60f641ea8d931d9e37fc3ce90f3247132ce40382ef27e64dec01d82a9221e3e946598cfd1e56410c1bc90792485489e40382ef0fee4f9c0e59039007a0eec91390b91cca4dec1ea815127e53a363fc898318e2320ca0f885518261fa440891c7293e1fd4a2e8f9926be201c5548f3f136a45047ed92630e361c4c9a38f9b0ffa2bac52f9315249a48bc13d8275260a43fc55c87f32502418474691071446470c52990bf156a434486d8e1f273e267480094651472293ca228ab121a6431c7148ded100a2dd4a0291850ff62b0c94f81d121ce3d1c81690e120be05f471391a921b236dc7ca8d8b9e0a4f9a6dbc7fb100e3b546db87c51cce3e0c6a38c07195602946c591c5290d37b63fc827b21fe1fcca4f87f50dee49a46a38d8b1cb61fda9cfd39f100a51d437b869524d248f43fd539f8ffa50143fd81d11efe03b49bd803d0fed50169eb8f0527cd3f0e7828fc2a1d31a5c9ef945d1bf94d3e8d9833d09b2030a828d0cb20a132ee02d805f0fea4d7c40353478e121c4c70054898ffe448ca449126a7b34f643ff520d8e9e1c4c76750758ffe093c83a8855224d4c0689288551d3142a685487fe9bab416c7924df99bf23cd272ace4700be395440351b18ff207448d84f1d9f1e3c72924c03f1e0a45526f9d101210539e68728e2125522baa781d341194a3c0a73bc13503a6420a65bc5bd196d3e764308f9ca3374824408505b8b824eba77ac7eb101d45463ac868d22a137266e48dcf1de941ae835899c9c9339449a083ef28ea392c3fd87591c9234329c5cca50ff138463ff82431ab951466978d29071d3ae69b290079c8e122c0d75235867248d2a44c44529124d04408926b04da09d4a46880d0eb6110c40790071f3643cc92685bf238e3ae487e869728a1465697c8a4519ce444c66c500790222034a46926b200e1cb4395826f04e609b413a880f1d9e1c4c39b91e7232a384492687f9101e1c64403871325c61fdc38d8e5b0272014c0db8d57271633d482d919b1ced52269a0926b291a1fd43fd824f0ffa110c222880f2496203487994610d723b3c3898d751cfe4b7696e9256a76b201c5d093b4a88f2ba43fe9447260a2ae47a290db292a3cfc85990d716da43243fb8a2f207628dca3294889b33267491d899aa6371fe4043931aa4db1d4435c91409c271d4435c8fda9ee3480c9d7949f0fea16f42e087fb0fee1fe46b08ca511363b4c3f98f711c2633fc04b835d24563ff493683911022178c3ce92e91cfe4e0c8b18d99268235247b7945d1cf2351c9718df31f4a391c6ef91e69ee3480c7b893411dd9)))) (q (q (q (ReplayFast.packedGroup 6 0x397e4028e5f203e1fdc3fe87f91eaa39449758ffd194a1feca3a8810a6c34bac3fc4e5f9bc2376c72f8ef90cc24d844084e5f8ffa378c69287f71c32397c1da87f91a9651d44084e5f8fee397c8ab4d79887e4026a3a88109cbf055c3fd87f9194a51d44084e999eaa407a7dfd49f1369407ea4f87f4a3e747cc8fd4f538342066c0cf8d42a3c7478c7a94ce99a9e3994674901e9b7b1ffc2cc8e6a9ec3093c7964d3b99b234ec9e050979bee425c6fd5419a8321fcaa05d40b1d51368685087f29b471ffc2cc9394a0eb08c483a4dd59baa1ffa94ad16b227e1862707c24108863572980c7ff047a072c980527da17e3aa452f9317149d3ef626f84e51f7a39fa879d0f3047a1fe2879d49f0fea20343f5934121e644fc30188110ffa1e7492b8d5f2366359413a927d0ff64dfc707929520e21c4c38488071aea0d846d18da1277a3db4402527d902243cc3fe879d2682183489f91b3101a1fac3ad927d1ec21cdc7ca50f390224d0440691b304664fec3fd875b1abe44fc3f58cb30ff14fee1278d649ec320343f58f610f820cf49505295a80a4a543e093fb21e635926bacd750ff9443e063884b019532ce7258f95100a3c1476f547f8fee04e440392f91dbe48d4a3f815119653dce4038f73221e0bac7954db59b6a36f47df50918ff21fdc09c8ed3248200cc0489091018d4dfe35d88070d661fb489f812326fe141c74c880d280a4a546b28e5f0f5249ac40286191eda1ce48048d789d3332943fc537fa6fe44fc3f68e990c1a142c97a8ca50ff14bd609186bb100e1acc798880d280a4a546b28e5f25c61c6c38988051c963db497a8f8f0dee3e2417582f3071e3c0467287f921fe356c69291149d334dfc091913f0d76201c79887ed1d322034a0292951aca397c971871b100a4bd47c782eb05e60e3c3fb8ce52072445274cd37f024644fc35d88071e621fb4222833b1d3241a41c7926b05d60bcc6728f790fee3b0c81c92e307aa0f6485c90151dce421c0c2928b1bfe4e44817537f8fda416c9bf93a31e4a3f246af90af211608f43fc50afa15e1aec40387ed20b64dfc792880d23d2501472f8804a15f1fe4291949f0fda42bc3fd937f2746416c7928da5249220348db87fd263a447c723915b1abe3f240e88ca91b164bec34b8691228248ec2169170a63b39447fe87f6a36f148c9bf87ed2746416c7928da5249220346af91b709621fe43f98d8b21fe1a443e087a3263946de3f6949f223e456c72385c90f821fe465492fa9b4b08f43fc52498fda416c9bf8f251abe4e8c7e4908aa15f4dfc29190af10214dfe82d87ed1df216643fb903926fe49248f488051b4a1ff43fc8237007a350a6d2cef920b61fdc81c8da51e621aec9bf87ed249247a440291b7100e0bbc2cc94031ad61fec78787f89ad7201c3fb947f1ad64f02787d05b0fda49248f48805101a1fdc77c93d91e1d492665287f8a6ff369435d88070d72416c3fb90390b323be429187ed00be1fcc258937f2492424c6dc8dbf0ff2416c3f68f02a4933694a4f85231c8e1aec403805f0fe612c482d87ed1df2166435c87f7207248843fc87fd046e40540c1818b19b2201465291e8a6ff017c3f984b1106a391c82d87f72072148ca4f847b007e4dfc92488051a9e45549a983bb24421fe474e87fca127136c348868f212620326d2c7f72072166477c87ed1b4a1ff49c18eed2282201c9719309262206ba9c1cda50ffa1fdc81c85991df2148ca4f93832716447c7238437035d4e2e82d87f72072166477c87ed271612c4a06843723d21fcc7668805006e353a6d2d05b0fee40e42cc8ef90a461fb4a4f8da51d8a4e0c6d7938b096612c421b91e90fe606bc4028e55006e4e149a94daf8fee166477c8523293e447c7238eb91a8600cc3f9538384921fe2762c7ed24c620426b2d4051e59334e04b8f890fda39ac7e48ebb23663cc41c8881119a6347c79b8fd920f234bc8b84e7995862aa4a10943315723d144da87fb253e463c8838a23146e295485f8ab51e96432ca4a948b289252743fa9467288a2ac487393cd287a2da49178e79289e507a6a5cd4f0fee1fec0e890231ffa3f346a580b91eb548666a58f5a9a9f45546a78e64a56f1fdc3fd92b71bfe3f3490c8e670172352c7944d45a6821fdc09c8ef90b3245547328d451a9e052c74e9319203e3bb440352fd8fd24872680cd011a0e021c686545d901e1c6ca2e5165901a1f8c8e3545d901e1fa494a91409cf338e4a328e3320be46a473c4e0f901e44ac4548fda9e5b357c1434fab9f560e22892c7ff0396090c8925353a6a63e327b6c80d1dd23db27bec5991df23df442d8f2c9cb73f343fd85e710213a668458d5f83961fda96fd34125bd4bd67c78388a77b0ce49de52a18fd6527c3fa86bb2542487440352df867a4b7a67aca191dd6286a9edcb6927b5330e55890d2a7e74fcc4034ccd999a330a709ce13101d45e68bc87fe9e1f3c3c3ff4dd58b323752a30d461101d4fa640787091d9d3eae7988361228150eea33943a9be337c440353f386ae4fca717ce2f0ff1395602d8e54a0931f9482451a78f9a469a6a1cd430fed330e6618faaa41b48344074e779cee1fe265bccb70ffd45468a8880ca7bb4f74407526da4da203a7afcf5f101d45e682d9178a3a7474c3ff53d7a7ae2032787d0e91e1d4f969f2880ca747) (ReplayFast.packedGroup 6 0x4bcc9fd90a122c640c46ba52cfa03e1fe412181af03764b3c3fe8df31cfe15a47ce9162a59f3d8440887fb259e4d049eb4df3a03e527c3fc87fd1cfe15a48a1916f1ca237ca770d01f0fde1fdc3fc8139048644fc6af8f791dc2391c75c8d4300661fca770d01f04861fdc8fe87f90fde44fc7bc833d0246374477088050d1a1a6434a8ed30fe641dc7978e49102141dea4f913f20ee488497f87fd049e466a770d49f203e090c3fc8dd10246110c3fb813923fa0cf489f8d5f1dc200f497c8d5719ce134c9ef86970d22447c7cf8807243e4f0c3fe8f5319d23ed468993d499cf00f406281f90ff64d049eb88109aaf4be46ab8cd919ce10a40db51fda6821fdc89f91fd007a201479793e4a3fb1fdc89f90391abe45547828f2f101a3e34a46c7e510213e767988f9b0f5a3e726e8c44302463cb29e1d3c3203d4eb634693aca153048c7964f1d86763c729ccd399215220146e887fd291a1ffc8fe8ddd101a1bd470c87ef1f2a3b54804944c9ba33efc80f87fd100a47f4a4687ff273242a46e8880f1bba31c45908b73245e38643fb9021145e5084a1190b714a62bac874905b0ff22aa43fd8ac3130604e455c8fcd23624a7c8598f4507de39943f9946721ae436c0e481cd21423aa4a4a871514be2ad48c294451e962ac486390e728924384a1e949f293a3a2c5d088070fee1fec7e687f903a24ce409c880f04764c6c8d88c85204228bc6098df71cf2507c74090ad2316521c0068dfe9ba337446e99346a15320149cc880d0dea52343ff91fd1c321ff4854874f0fd64f746d08f951daa5134a3a8810a89b1fdc3fc87fb1f9a07446a28edb1ccd368687492030ff646c46d053dda03e527ca468b2115d61ff49178e190fee40845179421284642dc5548ab920c2435c3fc8139046e4e6440687ff21521fac3a788050dea31c48fe8b7319064f748a08ecf24da201c60986b31f365134874905b0ff62b0c4c18ff123623d1404b87f321b63af431192912142525452f91851cf24a648568ee91bfa11846da9136a89b1fdc09c87fd046e20343ff87eb1f1a0cf434c944d1df24e5c8e49223269e334c062544d8ffe1ff47328d4f1bfe4c64a268fc91b7942a68548805273252348fe8e1926821fe43ff87f7027239947e687fb28ea2042854cfbf203e1ff4407823b190a20149cc880d0dea31c4a468b210ffe2dcc9178e190fee40845179421284642dc5758ef910b207240e687ef182647243a593690cce197c4038ba11022507c398934128ea1fec5618fcd2166435c3fc8aa903a22ae41f790a922163d144c190db23624c6c94f9339292a1fcc6fb91852142297c8c9943b1ae626729ccd48d0ffe32943fc548da682407ca4f87f7291a1ff411981cb23fa201470c8dd10ff204e49cc8d4f22aa3b2c6ff8f05229607646758811259e203c3ef902926be3b3ca0091b3100e3e6c98c913321421fcc7a6809d1976394493a91591f3e4c7c2c5912ea053407c0e5914126fe40a2a46c7f7100a203437a9341293e20343fe82330396048ca4693fb227e5222a46d48d04664ff46ae53fb901a08cc7ca812327f61fec3ad8810a7f74fec7b08443101d47f63fc91fd101a397c3fb87fd046e492c0e5913f1c1e203c98090750ff620442df87dd249a08447224e0f839644fc707524b9f7e407c3fb81390ffa08dc40291fd101a1bd46388e5f16e648bc70c9021145e5084a1190b714a62bac3ff8b2121d2416c9258aa90ff62b0c4c18ab926823f340e88ff121663d140198039005a4a7c98d8097017e02e4060933921ae436c3f994671e663d6ca4a8ea904ba3b548c28ab5229e3d2c34a90c720d6304ca248e3d1bee5274a3294551562439c870943d16d2378c9628c85283e4284a278a5f23014b169a0924b0872480c21992c50b321c941c49103100d378e80f8c8327ba521ca0f51fd8ff247f465287fea3fb397c3fc913f23fa1ff272fc7fd1cbe1fe465291fd8fee08dc3ff8123293e1ffc0e594889cbf1fe4402880d0ffa1fdc72f880723fa378c692900b1c961d6c408500b901a1f8c4084d259bc6349440686f51c321fec7e691258ff608dc7f881d11c8a02e4a3b88111daa1f9c7ca51fd900a47f49a0948d101a392c76a80330fe64a448928e511ffa1fec3ad8810a24b407c3fc8139224a4b8c3f98623007e37446e9900b23de401c0e581650ffe4d1c6e1880f1af21fec8b38e66a3fb47f4892c2370ff147f640693411ba2374c01987f3252247f49a3880ea3fb4d0440687f9027200cc3f992910c4600fc6e88dd323fa402c7288ffd1cda1fec9a38f5f04222044a3a9124a3fb407c09c92e3101a4d046e88dd31c8e122c8f78eb90362072c0b287ff268e1fbc7af8e4b25aa47f410e94529cbf1fdc01f88050ffa186c72f87ff04663a648919127101a1bd43308deaa24f1ffc0e59028a2471ffc11981cb22465234893824f10221fec814880d11424d8483f4e9982461ffa722d49f0ffe08cc0e58fb5017e522272fd01f100a186c3fb803f1c321ff472f8e451d9637fc74c8de11bc6376c19e87f9046e076473980330fe6123476b8e57012e02fc652880d0d1a1a549658efb1b02362422e917302963bac72d9148a597527c80f87f3091a4b2c8a18dcf1b9a4f54895865d084a10ac7274ddb8ff2378c6ed8ca51dde204274cc7fd1d3239443fc82371cad)) (q (ReplayFast.packedGroup 6 0x4d047ec94750ff6494c3028b211c622ba45618aa9145e1ff44c1903b253e519c1f793a7006632d49778d0319ae51947538ab121ce4384a1e9421242e441c5118a3714aa3aa455a8f4b218e51249ed8b731e7e42cc86b942f15723d1486d9495230a49a488091091a8e3d446fb8c8518e2304ca0f915322fe41a43308de5283648c48f95253a4a607d49c3534b8fee04e412491b31fca4f9c99480c302da3ae40b480c926963b4c642900f100a1bdca468c7123fa2c8460992cf1e5e2aa466a940d21064d041f791011bee3f5c84693530d2a366493e8e171eda351c40893d71fb21fec8928dbd1cd202b43fe8ae914be165c73f916f227635bc227881510222014a0f9479254e377c730527d87de4d049f391b31a1a4cdc3fd4fd79fca46cc3fb813904924ca49f38cd507de37dc9a08aa91e7e28bc0618169143250840b68eb901924d2c7698c85201e201437b8b73291a31c48fe8b211306304c87486050ff62b0c7eb929f242e343405587fd15d2335ca3391071c2e42cc74994651d4e204486b8a37156249a4a0f8a5521ce351ca17927d21c22ae455a943d1e8a35b486d90c7292a51248c2915323b619846f293a0a65332148d987f727ce403c40286f716e6523409c8249145e31c48fe8b211306304c19e832906664ca48c891071d362aa48468f3f26824d0c30287fb15863f5c62a929f207632d480e87fd15d238f4a338a2328ca37dc8598ea7146e204480190d71562295483390e7285e49f48708ab9156a50f47a28d6d21b6431ca4a9449230a454c3308f1f2836297c7df4f35a0aa3a9a99bc7f702724cdc8fe90e910224bae4068f1527ae3be47e152099cca07f40624d71810e02849ce4cb58ff2341c6828d01014207549bd833d19693eae68e8edca6d3203c3f59140a7cb20349f287ef0dee0cf49b48743100e3e249e88faa9faf1fe46bf8fd7210534163fc8d051a0e35c28ced1b3233935fe6bf91fd231935fe2f388109d07416c94a518d8ffe43a4735517d9a0241328ddcfc9049207442e58e31237647942f388109c63074412481391cd9375e4078f611bad512e5c7944b2186305c718917d231a3a0a99bcca50ff13f9665287f8a70f4e1c73454199c8e3ae4a0c4dd78f463f6a974c7fd101e2044974879d241a384c6ba8dd70e123f9499b91fa9be34e0483c837706f2204a6c2cd851be1474677c8d5f1d7544263fe923b2211511e3ff85991d75407e6ff813726313ef67de901ea6ff4dfc80f4dd59baa407a6bacd75203d3ae675c901ea6cb4d9480f506ba0d6407a7dfcfbf288d406e80d901ea6b34d6480f4e879f7e3a1c80f4e139c26407a936d26d203d4d5e9ab901ea33f467c80f51bba376407a9e6d01f1f7e4f32a21cfbf2885519e80f8fbf28cd527ea4f91d0a507407c7df92829b33366480f535fa6be407aa32cfbf28c93a4e7df8e92a20f3efc8834e959f7e3a52a3ccfbf28f13bf677e901e9b5b527c6d64f39a93e3ce2747ce8f203d4c9e993901ea42f485c80f5329a652407a927d49f249d4aa6954901ea58f527c9635255a93e495291ed23d203d37966f2901e9a8f351c80f50579f7e415a7a3cfbf1e8d38867df8e20a17b3efc85e5033a066407a838d071203d39fe73f901ea0f741ec80f507da0fa407a793cf27203d361e35b901e9df73bec80f5143a93e450a6e4c6b1203d392635c901e9ec31acc80f52ad8d76407a834c48d203d3386245901ea7f3142c80f52bb8a0e407a967c525203d3cbe28f901ea7cf148c80f4dd189c6407a770c4dd203d33a627b901e9e4b13cc80f523b89ca407a6abc4df203d3e7ea4f8f9ea243527c890511fa93e447a910c811268248846ab923b0ffa203c3f681cb24c63c9411e87f89aaf11140e58d5d047a1fe291dc445039608cc6ae8ca50ff148868fe84410486072c6ae5179a93e447a753d4451d4e297c98b8e32a3d31ffc6ae8d65888a50144064f25a03e47f49bf880ea0b7179c4084feba03e3fac40687f920b6148c79285991baa18649e891fd047a3f2440793411ac93c9682d87f71fd63c9401e8805268247a2792d05b1e4a45e43fc87f702723fac40692211a1e4552910d49f203e1fdc3fc81390a46134c34c86910d2e201401e8edf07760edc6a18e47223e3e7c910923b0ffa4c6474e8ecb100e1aec4078d5719d244ca8bcd01f0ff208f411b87fd22f220427f5cca50ff142a6127823321513c9680f8ef91abe3c92790cf21265e3fac06151fd84861fe48fe8ee124d637428fecf0523fa4f9c40288a1194a2032770cee11e5e2032770d01f0fee1fe409c91fd067a090c6af87ef08863b848d985230c1a3cb485c92cf100a00f49f3919d257603149fc880724220bb417b8ce10e3e4bca967d01f293e090c6af87f70ff204e48fe833d1dc246cc2918ed30fe63ae430684430fde44fc346869527364fb49679069255a3d8440887fb0eb639248a18dc91dd2361c6bf92089c93407c8fe833d0ff21fdc76987f3227e3cbc72452ada93e407c8d987f91da61fcc09c824319aa3cb43fe8e7f255a450c70b8e5125d63cbc064908307de07cc8808dfb0ff63cd46fc916f1a3e49dc6e58fd31dba3f8c7008715100d41a680f860d0fde4e6c8fe86950d1a0cf48d987f70a463b4c3f981391abe42e412184431e5a44fc79884f71d6a3e7487d906926fe33946678cf9200a) (ReplayFast.packedGroup 6 0x4d0478b8ea71ac23f94402803d265e4e6c0628d03102241a4956907122863e6c3ce8f270ffa467c89981f90306062c8f14fe58fee3f94a46934b268246cc9f3900f1ca202440438f171d4e358404b8139049247f437b935907b6381c9bd881128ea10cc87d838928a20dcc1b8917d2156480c7ca8e691daa3be485c81b7035e4bcc6588faea6f70f6c9a08097027209249f391b320f243dc9bd802d102251d42198e0727ce46cc87d83891a3a0ddc9238ce52156390c9794f179e620d841ac8877100e3c5c9bd922b20d200f48a1880527da18746f28d851dad3a9e7538aeb0ffa32143fb934b26824f9c4c18a2f253e40eca33900f010e025c7288fe518e247f459091b319fa20145b98cd720f2385440894751586333471e946528aa4ddc5548ab1283e439ca1f8fa8999b26746cc8ce924dd3ea6575903b2842025c9f38983242e441c5118a3714aa50bc94f94671d522aec5618f4521b6525455a8f4b218e5124a4e90b720c2435c8c291b326f600e401690f720f21ff491780871bee304c5b493db289e45fc8728b5d16b646a414f8d211f524c84666899d1336097c075881299af46cc9f38fe5201e025c043934b1d4e33f45b991fd164228bc3fb903b2842260c90b9107144628dc52a942f253e519c7548abb216e2bac83090d70ffa02446818cd728ca515455b90d121b652548c29377264e20149178c85268237dc6388c13102251d45618aa91e96507c55890c721ce5124870949d287a2da47d492aa99fb1ff43fb813904920ce467e803d269a4cbc062945708364ddc7659393226609740fc8d3101d24be41c881cd25713a9e6428a2f0fee40eca10900f012e4f9c4c19217220e288c51b8a55285e4a7ca338ea9157642dc0438df71fca523409c8c7123fa2c8460991b3255238f4a328ea7156e434486790d71c6220145ba8339007a4d349978c5506b2400c40885e3213a35b4a4a918515522ac48698f1b289248d4a1e8d7f1df216646a29209232a297c5748ac3250535fe51793e713064a7c3fb903b28ce4aa471e94651d4e2ac48d9803d201e021c04b932f273620442f18359012252348fe92cf1e5e35fc7358ac321ce50dc86f8a5f23524c5c38f90bd250242b4740904908a611647c4906d248a476a78dd0c7219a2ba48738d451afe2b0a6b6cd6d21954276a4691b307ae0f4c7e6909d1e3648442178388a46b4f6c19c91b327ce1fdc01e8087012e4cbc1ac8a2f207650844c19217220e288c51b8a55285e4a7ca338ea915762adc8688df723fa2c846099235173e425c1c893db0fee04e49bb8aa91562434c865949522fe43045ad8f65054a51f284bcd031826425ca4a8aa91986432a91ad1b327ce1fdc01e8087012e4cbc9cd833906b2515c67e8a2f207650844c19217220e288c51b8a55285e4a7ca338ea915762adc8688df7027247f45908c13246a0fb417783711a5a2aa455890d3219652548bf8b5b234a4be476f815105463cac17051a5a7ce1fdc01e80872366025c99792351a5a0dc469782ef234a381c408833928ae04e467e948d1df207247358df11e560b841518f291f9a063c70e873323b7476c3bb915ea7370d6419c8cfd0fee201ca3f83db246a0bbc0e493f29c6347f45908a2f0fee40eca10900f012e4f9c4c19217220e288c51b8a55285e4a7ca338ea9157642dc9548e3d28ca3a9c55b90d1219e435c642934b2682021c6fb80911ca23f94a46813918e2304c9678f2f23661bdc718939b10ee2044a0f926928ea43ac561943d1e96432ca4a8aa907da2ac487390cd28922da49ed949d16da2e64864944f1d1642147d491a921ca2ba468a93b51f9a479268ad2a920d2345452f8e2125323bec9378e7f228534562cc8d14a3cb021c04b8df7100e2e848a98e07218241e49bd91e5005a4eca7d4d03b253e4f9c4c18e3d28ca38cc04380971bee0244a468c13236642f482f928114be16648508d151f52454c9da8f891e2e41e487b8fcd274a0e42842ca47148a444c84285730ade37fc9a68ffaa1d728bc554881128ea2b0ca3392a91c7a51947538ab121ce43849e690df15d2297c8d4922f0b32428485e9281253243ac7ae8fa71ff21d5c6e38ee8a73747f45908a2f0fee40eca10900f012e4f9c4c19217220e288c51b8a55285e4a7ca338ea9157642dc9548e3d28ca3a9c55b90d1219e435c642813904923f9463891b310224e6c4038361277a3d7ca0f8b7326822aa4a3a8ab11586434c87390cb219a5254a2491851a3650f48708ae90432334268dd1b3100e4ef45b98087012e37dc60993db22a645fc78b907916b6346c87d539b90224e6c7f2900f1c621bdc72890690c3a37248a18d5724763ba49a09269293d372633088110dee3944a46824927ce46cc7988dc919d23ad46c38f9d278649a4a3a8dfd25b64dec9b1937d1e3a363c302941b23ee47ea96dc0870122025c72891b31ea2030476b90fb26c64b6c8e6821926414e6e37b900f012239443fb8fe5291a04e49678f2f25c60f6c1eb83d327364d948eb9357209e201c7e686051b92361c30e8f3d22a23d449098dfc9c63178c408534b83d2403e3fb813904923f949f391b3201e201437b934b0ea6204493494750ff638c43fe85e30f3a39b492f8f2519d249bc73f4d619ac23c729a5c81123664f9c8fe8fe50fee04e4a46934b201e201437b90830492))) (q (q (ReplayFast.packedGroup 6 0x1d4c6594f79a3a245b47bc823d1a86391c83d8dad26fd353e75c87f8a7b332943fc52f99826513a9f3cc0706ea3012807d00f100e1fe475c8eeca01f403c3fc8ef5994a3ae477a880ca01f403c8fe880f1abe4f9c40687f725f21fe43a993d89ddb4d047764edf8fee04e476f8d4f07764c62807c7f7201e00bc6608cbd198a331c66487f919561fec8218fb31fd63be419c80c523664a547e48f331fb22042655d3e7201e3be440690e91e2a2042807d3e7101a403c97c90e90fee0eec1db8feb005e33246628cc1197a1fe409c8e651956409c1ea8e9d0ffa4cfc8d993329d3b3fac74e944723664cca97cc7f7199233146608cbd0ff63ecc97c81390ff1403e76f87f8a7cf32943fc4eb9994a203412493410fee04e475c91b327ce403ca4687f30122490401993b1194a203480787f301224d3c9f391b321f2201437b8d61265249cc9d44eb99d7239dc91d8d549cef39dc1e982490fee04e47e8949b1a7239b48808d4526824f04402947522de33444084d559aaa47f45908ca5101a1fbc7f58983155209249a083ef0fee04e49e0880528ea1fec94f8fd10b32297c5178ac32076519ca228ab121ce4f34a1e9217220e288c51b942114aa42fc55a8f4b291651249ed8e771df20f4c0db8d6317122e4c6a28ae91d724aa471e9465222638cc82f91a921ca38945c78eaf28662ae47a290cb292a52745cc8eb11a7239b4a4d910116e63cfc86790d7230a3a2c68285970b3a31c47708d571ba23db482285f9235a45348d787ad190a430c6fb905d18aa50c48014d55a3fa2c84652880d0fde3fac4c18aa904924d041f787f702724f0440294750ff64a7c7e8859914be28bc561903b28ce511455890e7279a50f490b9107144628dca108a55217e2ad47a5948b28924f6c73b8ef907a606dc6b18b89172635145748eb9255238f4a3291131c66417c8d490e51c4a2e3c757943315723d148659495293a2e647588d55189634e45b98f3f219e435c8c28e8b28321bdc2cb859d18e24484963923b1eda480c80d87f32122212c71752039c4a16643308c551826480c5d08c85289539de1248ca50fee04e469c91fd26820fbc9e0880528ea1fec73b8eb9164220343f78feb13062aa494f8fd10b32297c5178ac32076519ca228ab121ce4f34a1e9217220e288c51b942114aa42fc55a8f4b291651249ed8b7328662ae479f8f45219e435c8659495230a3be4a0c86f707da3f348118dff1cca35340198b5b0fe6493c89091792476351c9348810a49f1fec65280330fe6341440688050dee2dcc638924f24d22042927d24f182632146fb917f283d34e675c824926821fdc09c93c1100a51d46528fd10b323be440687ef283239440f491791f3e34e46a092189a8b3ae412493410fee04e49e0880528ea1fec6528fd10b323be440687ef28320fb40e891b11fe2351469c87f31ca202e481191791f3e4cec6e2868d0d2a495275cc24926821fdc09c93c1100a51d43fd8ca5101a1fbc7e88ef907da1ff475c81d11b463fc2a3acca528ea20426a0cdc51aae35029e0cfd123fa329440688110fca32dc77c83ed0fee04e465287fb27824be440687ef1fd600f469c81e903ea443a7e8c2491fa2204275cc7fb0ffa07443fe8249194a20347368e51012e02443f9900f1d721fdc8dd92950b320fb490c8d3f1e7210a466d51bb994a1fec3fb82491cda394440680910fe6403c75c8f9f0ffa46ec0a592189a73329440682491cda02443f9900f1a72368c8fe8b21049234f469c83d3211e3b345748a5f22264aa45178feb13061fec3fb903b2886431ca248ac3253e519ca228e3d28ca38cc82f8ab321ce4384a1e8b69231e441c7498e372846294c85f8abb1e8a436ca4a90b72166435c5b690c9293a4d046528e6d1ca2203404887f3201e3ae47cf8d5722f2021c04b8c71155243348d4915521ca3c146878da71cfe304c9a992031bee513c62a8c852465343e1248ca51cda2034043809718e2343c60992031bee513c642941ea11f09246528e6d101a02443f9900f0b323f444084da387a634f43fe8ecd0832368a866c7f70ff6329409c880d291a4d041248e6d017200f440280910fe6403c7288eb922f23e7c6e28ee923fa2c845618aa91fd6260c517903b253e519ca10911314a63aa455a8f4b28462ae47a290cb292a3cfc86790d716e6461404b9217220e288c51b83d31a7a0fb40438c71255238f4a328f351c662ac487390cd289252747e1908f229e3b547c18fc9252a166452f8e9d20be4f3457491a9287a43945b48c13240637dc642944f283d4cee7828169267548661f682490fee04e47368dff243202e46a74d418ff64d0412487f7027239b44068d41029635ec8128e65100a3c1405c8ee92675368e8fe85991b464a547e49236a4330fb43fb87fb204a3f3490c4f398ffa34fc0c1931922663ce440352378ff648dc95b4cd18fee04e46684fd1994a20343f291fd196e1fdc09c929519a33f242f18fd90ffa39b466883ed1fa24ada8f8d20d23cd40ce4078719206543ce734861923fa43cc4074e87a8ce50848c79107144628dc52a8ea9156a3d2ca459449288a2ac487393cd287a2da4a178ab91e8a432ca4a949d1e7e433c86b8b6d21923a2c3fe8aeb230248bc74391f0a01f403c3fd9341266d403e80780870122025c72887f7291a09249f391b32696) (ReplayFast.packedGroup 6 0x72438d92611f72364c7988ebb25fa444465287f8a5fb3be4403880f25fa1ffc0e4900f1b8639a4911839110224fcc79b8f150f963f3c3fd874b1f46404c9f58f21100944463ff8fb91e623bf4403880f0e364bf48888fa51ec249b46ea90e90ff21fec6708f7b24ce344492e8e51007a3522728ce510ffe403c40794571ac238248b58f9f20f23f2470a923ca4cf1fe487487fb1ef63e946a4926727393dee888880700663dec048925d018d338687487fb0ff23cc4888880719c21fcc0198f7b0122497496f4ebb9fe63c726e1cef90ffe370c75d4fa19df21ffc7d08e93101a4d048ce8edd0ff61fdc3f78feb0ff23ae49af8807285e3c149f586f71a46201479191b31ae245ac7e491b521ee37ec0638d2103d23e0aa17cb211dba2b0c3fd87f720761ffc749880d0fde3fac94f8983231e441c8e18a231f4246745178a3714aa50bca338ea915763d145548ab51e96432ca4a87f91d72203c85b90cf21ae07346388ef926d21c6c9a38a5f29165114a248ab1293a2db487390c9279a3a2ca1e93db17323ff49fb803d02ca20145b9923116c62de496787fb0ffe1fbc7f58d0126823ae49af8ba1100e320c80790f71a1a07a4828941f1e664ecc99e4ffd8ffe1fe475c87f71df23a4c406919d1dba3e843fd87ef26d24d1c9a0935f100e3fac8d9916b1f923ff487b88110eae3f643968ff91e663e0c3a28e8902ce05940ac90792272348431e8f229ffb46cc3fd87ff0ff2025c7fe87fd213220429b4c7ff0fde4d0475c880f26d23b3c3a592a1236645ac3e58810a68f2c8476e8ac30ff61ffc749880d0fee1fbc7f5929f130640ec7d0919d145e519c8c791072386288c51b8a551d522aa455a8f4b0ff23ae4407871b14be522ca2494451562439c9e6943d16d250bc55d8f452196525485b90cf21ae2db4864949d268e320c6388ef91f5646cc8b58fc91c8635c474390f71bf64e7404881e92502491c71c8c051022507ca32909923024be2743c7ff0ff2025c7fe87fd21322042721c7ff1df246cc3fd87f91d72203c38d8a5f268e390c04b8ffd0ffa42644084e43900a46cc55487f90ff61ffc40687ef1fd64a7c4c1903b1df243dc72180bf20f20244743910f1c2a4a046cc8f409c871fec3ff8ef91ffa1ff484c88109d0f1fec3ff880d0fde3fac87b8b73100a46cc9a08eb926be2e84641929f130640ec5618c71164202fc8878811283e42646098e869f571ffc9a087f71d2620343f787f91d724d7c4038fa1233a3b743fd8feb1df2340496790f71bf634340f48fab1c854b3e3ff93410fde1fe475c935f100e025c7fe90509d771ffc75d8eb90ff13aee749880d0ffe1fdc3f78ef91d764b3c7f58fa1233a3b743fd922327ee00f440292d502ca4d049f58f951daa3d3c87b8d0b238243cc3a28d9f1f1a1a547c387f31e5e4d4c8d38fbd1bd202b473393e51ea2203c6eb87f9268e40f46a39101247d4fde9fb80c29dbb1ffc77c8e93101a43a478a8810a33b1fe49a087ff1dea3ae47f98f1c9a473c149f586f71e46030c0628d2320f141463fe87ff101e1fac82888112132178c8ce8edd100a1bdc9744e938ffe32943fc4fa18ffe3e8465287f89f433e843ff8e931fe6203c40687eb26823c72749ce931a662e246978d291f36304c7d08c83101e4c9c8c8910727ce1ffc5908ef921f60e4c8c6880d18e241443f58983272a1fdc51787fb15862aa481d8e9b253e288c71e9033146e51944038ba114aa4874177942f0e362dcc55c8a5f20aa507a8c6c7ff194a1fe2749c7f90ffe3be477a8e930ff646342f388109d271fdc3ff8ef51d264b549118ef91cd632944068fa1101e341c67f900f039a072479f87fd046e07448268f7f01c603a4695881323b20e3440282eb2146201a79fc80f1e6e2042749d3272322441c3ff8ef51fd6260c94f8e3d1d2638dc7d08c8316423be48748ff315522b0c3fb8a2f1e7e40ec0e681c928ce28dca328a55285e3aa455c8ab51e8a3d2c86790cb21ae525471987fd15d2431ca248b6d21923bb459090c728923cd455890e721c250f43ff8ca518e2304c9f39153283d38ce3ff8ef51fd6260c993929f1c7a51946528c7119064f9c8078b21046e46c40e8922f1c664d047c88d312702507c0c490e322653e4677a934126be201c1ab8ca5101a203c8078f911dba0bbc97e81151a924b8c7048f729f431ffc75c87f899eb286c50c8cf51f4141463f58feaa813463c8838a2328ce28dc52a948b1d52502282acf3f20aa3aa455a90d1219e511455890d320a1403e807880527b2203437b93ad01521fec874934127ae20429d6c7f727b220343f78feb005a4eb489f90e90ff21fec09c81551e7a474494a8fc91e66074493787fca3a31fe475c91b31fe60312937d099102135867f591b31ac20312887ceb9101e1fbc7f587511c92443c728809124de1fca9d6d3ad1ca24f6401692df901a1fbc7f5910ea75b4f6440687ef1fd600b480788050dee4eb48d992df01894eb69d687f90ff605549ec880d0fde474401681391cc94eb69ec880d0fde00b49d687f91a9e04e40aa8f3d1d054eb675c87f89a9f403c40293d9101a1fbc0168d4f0dee4eb48e8880f0ff23bb409c88071d06166479e815d20b632dc408505b847a416c6a1914920f6392483e4d4f901a1fbc37b93ad23a2353c40787f91dda04e44038f790b5a)) (q (ReplayFast.packedGroup 6 0x3594910935f23fa1fda910cd650fee48844064d658ffe359477a87f89acb4d046b28eb90ff147f622191fd039638429afc80f0fd235966b287ff26be32943fc535fa6be3594590946115d63bf452f87fd245e4c143ff8fc315522ae48748ac31e8a436ca4a8a2f0fee1fec81d94211fd64a7c4c194092892519ca228ab121ce4384a1e88071c0e42dc85990d721921fe411b813926363fc404b8df718e2403c641949d04ba097c6099487283d52766418efd14be51847f589831aca1ffc5908c710ffa1fe411b8fc321d21fdc5178aa90ff604e498d8ff1012e40eca10929f15865024a248aeb28ce511455890e721c250f45b4922f260a42dc85990d715723d1486d9495219252746fb880d18263fcc7cd8e1320d638f4a329181289e507a7f9cfc31aca1ffc7f98c1319063bf452f94611fd6260c5908c710ffa1fe411b90e90fee28bc55487fb03a204e498d8ff1012e201c703903b28424a7c561940928922baca3394451562439c870943d27b648bc98290b72166435c55c8f4521b652548648df7201e40b40be9153264241e46908b5b283e45fc7c59486a2a7454ca0f4fc39f864d7c4034fc38fee3f0c7ca880d25c61d6c40852e3a5c640e47e18f951daa1fe4a3087fd0ff607440ac94771cce39b476d80b91e794b8e6098feb1dfa381c6b287ff201e4b8ca3087fd0ff208dc77c929b207206dc0be91cb0306062c7e1913d26a63b4c9af8ba118e22c8452f922f260a42dc5758c8314364bb4109899b145e33649cc91912842441c5298a23217e28dc55d8a4f20c2511486b8ab721a2436ca4a90c910224f5c8e387fb25024ecc74a941e9cdb3bf4a3087fd1df21fe411b92e3207206dc1068e6ca38f471c7cc8e00a5db3bf4a3087fd1df21fe411b92e3207206dc0c5817d25364d7c9a98fc31f2a3b5489e8d650ffe403c40893d70ff64bb40e88f8d1f06399ca0880ab1f9a32b41c893f307e64c8277cc8111aca3be473487ff1b86203c9a98fc31f2a3b547f5913d0ff24f5c3e68fd90f8e1d147c18e671fb6334c06181650fed3e363fd80a504be3e0a9a9cd65164251845758efd14be1ff49179305216e3f0c9a98f8d101a1fe48d98feb27a24ab44038edf100a1a546cc9191220e203c64192e30ffe31c47ca9223024204548b68ba11ede3f6c7b0901713063df47749299206e38dc82b8a3914aa502c55d906121ae293ca228ab721a2436ca4a90c9046e4a6c609900f27d248343fb8a2f262a40e40db817d23964a3474a941e9edf1f1c4084f7d828a3df2956d4610ffa08dc971880f255a3dbc7479121258e36a488f4edf9aca1ffc91187f928c21ff477e87f7007a3b7a7e1c7f71f863c743fc880d1aca1ffc80792e31fd6488c0e4935f0dee201c4028d2305de0d5c9f983909f8740e47e1880c9acb203ca3087fd0466359489f8d5d03961fda89fd13f28c21ff4091880f1aca08cc796881124d642a43fd8d5f22824dfc9eb873f21e54dfe91087f69abf357c9bf50a99aca42a2971d4610ffa4b8c11b87f8a5c73fac9718ecf1f3649348a087f9194a364c73187fb21d238ec97588109c7704e43fb4e638ff2398c09c87f69cc751843fe87f903a24b8c8a08feb1d9e3e6c9268d93194a203c956880707b239b404b8e631c76112c72492791f413926a308aeb1dfa297c3fe922f260a42dc5548ab920c23fac4c1880f25c645047248f61202e463c88392ad100e0f541ec8cf52386294c85f8ab521a2436c70f8a230ff20744736809720d638f4a328a39149e511455890d3218e38a48648ecf1f3649346c98b21289252747458ca51cc60fe48cc8ebd263646c4638900f106a2e846098c831c0640540c48e711d023d1c82f91ab21c250f480f80971a762dcc8c5941e9b27357c6c94feba8c21ff47f587ff0466203c6b28d5d03961fda864d0c9230a4e3c5b54f8b9f16515aa30c7f726be201ca3087f91bae3bf440788110f3a498c7678e490e26495c8f48ef903961ffc65293af0bc643a484c92dd23ce35d43fd91b327f24aec6748dfd0b4e46c47b885df05de366c6c68f68a3d3203c408879d1d9e1c4c9318e490ff23bf43fb813926be201ca308dd723d232949d785e325ba479c6ba8dfd1cfe169c11b85df031a405292bc80f10221fdc92b8ef903963cda92bc80f10221e74767871324c639243fc94611bae47a465285e3101a495c6ba8dfd1cfe08dc9bf9164a3d31ffc11e91e8a2cb51843fc87ff194a203477e880f10221e748b285e31d9e48343fb91f125c604e42d381b7244a177a6c9c23d26fe203a77ec7f71dfa364c4079221101a5014a2e51e9a3d2203a77ecd931dfa203c3ff8dd5201e1664a2390e90ff21fec3fb8fb91e623fcc38d9261236651fc769880510221fcc6ca90a1266149863ff92610b32203c38d8ebb0ff21fdc09c8d931f8645ac3a587cb10213ee67dc87fea88f1ffc7dc87ff24c2511c90e87f927f2203c3d492e6a43b3cc43fc8f1d0ffe32942c68ecf1f36166475d8efd100e48742c18e691f92511c8d98dd50722204478a932d23a61f1c7ec87fb046e392c816917d100a068c0d28db2a5cf3e6c3ff85991cd23f24973858f0b8e1ff411b902d1fb2204275dc7ff101a32943fc4d938ff2364c4068ca50ffe48843fb5017a02e4a7c3fd4d938fee3be477e880f03961ffc7d08dd50352069c0d5819d039a) (ReplayFast.packedGroup 0 0x2682))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2000100000000101001000000000040210002000000000100200002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000100000000101001000000000040210002000000000100200002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2000100000000101001000000000040210002000000000100200002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 45, 56, 97, 112, 117, 126, 168, 180, 188, 224, 241] 0x2000100000000101001000000000040210002000000000100200002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 58 ≠ false
    have hv : Q7.OrbitH7.ext p d 58 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 57) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 63 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 62) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 62 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j11.mp hpred)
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 90 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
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
  · change Q7.OrbitH7.ext p d 112 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 120 ≠ false
    have hv : Q7.OrbitH7.ext p d 120 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
