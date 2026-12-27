import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1fe3bc5f87f)) (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0x148689288))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1298a2)) (leaf 0x1aa32462885))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xbbd702de)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x113e2026a)) (leaf 0x1ee3bc738e3)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x19a32c2684b)) (.fork (leaf 0x19e2bc4780f) (leaf 0x152874))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12f8ae)) (leaf 0x1c236464859))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xd4da2342)) (leaf 0x1ee2fc5b8b3)) (.fork (.fork (leaf 0x2e83d03e0750e41902a034) (leaf 0x12be50278)) (leaf 0x1fe3e47b8e7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3205404805)) (.fork (leaf 0x14a23442805) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xf45e1258)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x120810)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x11fe3846e)) (leaf 0x1e23bc7586f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0xb0d5a2b2)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x63e))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x10960b414)) (leaf 0x1c237c6d85f))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x12689c)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x13f8ce)) (leaf 0x1fa3ec5d87b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 127 [119, 95, 63] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(prev h 3 3 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(inc h 28 4 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 108 [112, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(prev h 10 4 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩,⟨⟨(low h 58 [57, 62, 50, 42, 26, 122] (by decide)),(inc h 35 3 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩,⟨(up h 66 [70, 82, 2] (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 19 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(prev h 31 7 (by decide))⟩,(up h 119 [120, 117, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(finish h)⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(prev h 25 4 (by decide))⟩,(up h 111 [112, 109, 47] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 125 [126, 93, 61] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x64048)) (.fork (leaf 0x1021fc3e861) (leaf 0x14785e))) (.fork (.fork (leaf 0x28c1982b04e09011c21006) (leaf 0x12b826)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x11e88c)) (leaf 0x1762ac4582b)) (.fork (.fork (leaf 0xea19431825) (leaf 0x1378be)) (leaf 0x1de3ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1da3345688d)) (.fork (leaf 0x13a25442815) (leaf 0x15687c))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x104e02262)) (leaf 0x1c23746d8cd))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xd9dac248)) (leaf 0x17e2ec598ab)) (.fork (.fork (leaf 0x1021e43b869) (leaf 0x130e5a27a)) (leaf 0x1f23d46c879))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x420740c815)) (.fork (leaf 0x13a23445885) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xf8dea25a)) (leaf 0x1b634c49853))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x122814)) (leaf 0x1722d452835)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x126e46274)) (leaf 0x1e23b4688b1)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x11b806)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x10de14266)) (leaf 0x1c236450861))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0xe2dbe24e)) (leaf 0x1141bf)) (.fork (.fork (leaf 0xfa1ec3a85d) (leaf 0x13ee764ea)) (leaf 0x1fa3b46e87d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 64 [63, 62, 48] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 51, 3] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 85 [93, 69, 21] (by decide))⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 24 2 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(inc h 11 7 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨⟨(up h 60 [59, 64, 52] (by decide)),(inc h 36 6 (by decide))⟩,(up h 124 [122, 108, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 20 6 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 33 7 (by decide))⟩,(up h 120 [118, 104, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 26 6 (by decide))⟩,(up h 112 [108, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(inc h 14 4 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩,⟨⟨(up h 62 [61, 58, 46] (by decide)),(prev h 40 6 (by decide))⟩,(up h 126 [118, 110, 62] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x42004)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xca15422805) (leaf 0x12a8a4)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xbe57523a)) (leaf 0x1ca2b452885)) (.fork (.fork (leaf 0x1c218428821) (leaf 0x13683c)) (leaf 0x1f23c4748c9)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1021f43c875)) (.fork (leaf 0x1a626c49883) (leaf 0x154878))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1015fb260)) (leaf 0x1ba36c698cb))) (.fork (.fork (.fork (leaf 0x2642c83903a0680cc11012) (leaf 0xd75a7248)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x12de544a6)) (leaf 0x1fe3dc5b877))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x11e22c0780b)) (.fork (leaf 0x12e23c44887) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x12d8aa)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x121812)) (leaf 0x1722d4598a5)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x13a844)) (leaf 0x3dc3f8778ea1cc3385706e)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xb3d60234)) (leaf 0x1422744a81d)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1338b6)) (leaf 0x1c237c6c8a1))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xe05b924c)) (leaf 0x1822fc5b83f)) (.fork (.fork (leaf 0xfe1ec3585b) (leaf 0x139e6c280)) (leaf 0x1fa3ec7a8ed))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(filled h 1 (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 2] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(inc h 4 1 (by decide))⟩,(up h 82 [86, 66, 114] (by decide))⟩,⟨⟨(up h 48 [40, 16, 112] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 23 2 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 29, 17, 9, 57, 89] (by decide)),(inc h 11 2 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(prev h 35 7 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 33 0 (by decide))⟩,(low h 119 [117, 115, 127, 103, 87, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(inc h 1 1 (by decide))⟩,(up h 78 [80, 74, 14] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 112 [111, 108, 80] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨⟨(up h 61 [63, 53, 45] (by decide)),(inc h 39 3 (by decide))⟩,(up h 126 [125, 122, 118] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x2702e03c04005006)) (.fork (leaf 0x14622c42883) (leaf 0x148860))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0xf15db3b4)) (leaf 0x1b63346584b))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0xc4581300)) (leaf 0x1de2fc5788f)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x11d633270)) (leaf 0x1e23b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x1c2364688c9)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0x1b216424819) (leaf 0x106e0640a)) (leaf 0x1c23746689d))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xdbdb035e)) (leaf 0x17e2ec4d83b)) (.fork (.fork (leaf 0x1021e434859) (leaf 0x13365f4bc)) (leaf 0x4007c8f61e83a06c0b8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x620b414825)) (.fork (leaf 0x3183305609c1202344500c) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xfb5ef3dc)) (leaf 0x1ee37c6b8d3))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0xd259d338)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x1ea1f43c875) (leaf 0x12964b276)) (leaf 0x1fa3e47a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xb9d6c2d6)) (leaf 0x1c23045089d)) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x110e1a268)) (leaf 0x1ca38c51863))) (.fork (.fork (.fork (leaf 0x1822042083f) (leaf 0xe5dc4386)) (leaf 0x400608be1702c050040)) (.fork (.fork (leaf 0xfa1d43685d) (leaf 0x143856)) (leaf 0x1fe3ec778bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(prev h 18 5 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(prev h 5 6 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 31 2 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(prev h 24 6 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(prev h 12 4 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨⟨(up h 60 [64, 52, 44] (by decide)),(prev h 37 4 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(cycle h [18, 20, 22, 24] (by decide))⟩,⟨(low h 70 [69, 72, 78, 86, 102, 6] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(prev h 21 4 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(prev h 9 6 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 58 [60, 62, 122] (by decide)),(inc h 34 5 (by decide))⟩,(up h 122 [124, 126, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(prev h 2 6 (by decide))⟩,(up h 80 [78, 96, 112] (by decide))⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(inc h 27 5 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 64, 96] (by decide)),(prev h 15 3 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 62 [58, 54, 46] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 127 [125, 119, 95] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x1021fc2f83f) (leaf 0x14585a))) (.fork (.fork (leaf 0xca15426845) (leaf 0xea5cd252)) (leaf 0x1ca33462885))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xbd5732e4)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x1c22043085f) (leaf 0x114e2226a)) (leaf 0x1f23c4748e7)))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1021e430859)) (.fork (leaf 0x1a625449883) (leaf 0x153876))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xff5f725e)) (leaf 0x1f236464859))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xd5da4346)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x12ce524a2)) (leaf 0x1f23dc738b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x9a11406805)) (.fork (leaf 0x3105209411821441004) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xf55e3258)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xca58d240)) (leaf 0x16a2cc51893)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x121e3c272)) (leaf 0x1fe3c4778cf)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xb2d5e2ba)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x10a60d418)) (leaf 0x1fe3846f85f))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xdf5b724c)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x137e6827e)) (leaf 0x10f1fb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 16 5 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(prev h 3 6 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 48 [47, 64, 112] (by decide)),(inc h 28 6 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(cycle h [44, 48, 60, 64] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 22 5 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(prev h 10 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(prev h 35 5 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 19 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [90, 81, 73] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(inc h 32 4 (by decide))⟩,(up h 119 [120, 127, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(prev h 0 6 (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(prev h 25 6 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(inc h 38 6 (by decide))⟩,(bitC h 60 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0xf3)) (.fork (leaf 0x1021f43c861) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0xf05d93b0)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0xc357f2fc)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x11b62f26e)) (leaf 0x1e23b4758cd)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x15787e))) (.fork (.fork (leaf 0xc216424819) (leaf 0x105e04406)) (leaf 0x1c23746a8cd))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xdadae24a)) (leaf 0x17e2ec5589b)) (.fork (.fork (leaf 0x1021e43a859) (leaf 0x13e84c)) (leaf 0x4007c8f61d03605c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x14226410819)) (.fork (leaf 0x19a27446885) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xfa5ed25c)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0xd159b244)) (leaf 0x1ea2d452895)) (.fork (.fork (leaf 0x108a0f) (leaf 0x128649276)) (leaf 0x400788ee1d834058070)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0xb8569236)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x134838)) (leaf 0x400708de1b836050060))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x128820)) (leaf 0x1822fc50841)) (.fork (.fork (leaf 0x1fa2043e875) (leaf 0x14167b284)) (leaf 0x4007e8fa1e83b05e07c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 64 [62, 60, 48] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(prev h 18 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(prev h 5 4 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 30 5 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(prev h 24 4 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(inc h 12 2 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 37 0 (by decide))⟩,(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 21 2 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(inc h 9 4 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 34 3 (by decide))⟩,(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(inc h 2 3 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩,⟨⟨(up h 62 [64, 58, 126] (by decide)),(inc h 41 4 (by decide))⟩,(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x5d03a)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xae12423807) (leaf 0xed5d3254)) (leaf 0x38c3986b0ce18e30843046))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xc057923a)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x117e2826c)) (leaf 0x1f63b4758e3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x13a25446885)) (.fork (leaf 0x16a2744a893) (leaf 0x15587a))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1035ff260)) (leaf 0x1be36c6989b))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xd8daa248)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0x1021e43b875) (leaf 0x12fe5827a)) (leaf 0x1f23dc748d9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x15e23c1780f)) (.fork (leaf 0x19226444885) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xf7de825a)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0xcdd94242)) (leaf 0x1ea2d4598a5)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x124e42482)) (leaf 0x1e23bc768d1)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xb55632c4)) (leaf 0x1ba2744681d)) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x10ce12266)) (leaf 0x1c23746c8a1))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x12781e)) (leaf 0x1fe2fc5d83f)) (.fork (.fork (leaf 0x1021f43d86d) (leaf 0x13be70280)) (leaf 0x1fa3ec7687d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 3] (by decide)),(inc h 17 4 (by decide))⟩,(low h 99 [97, 103, 107, 115, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(inc h 4 5 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 29 5 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 23 6 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(up h 60 [59, 58, 64] (by decide)),(inc h 36 4 (by decide))⟩,(up h 124 [123, 116, 108] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 20 4 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(inc h 8 4 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(prev h 33 3 (by decide))⟩,(up h 120 [119, 118, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(prev h 1 4 (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(inc h 26 4 (by decide))⟩,(up h 112 [110, 108, 80] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨⟨(up h 62 [61, 64, 54] (by decide)),(inc h 39 7 (by decide))⟩,(up h 126 [125, 118, 62] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x14621441803) (leaf 0x1576a754c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x12c8a8)) (leaf 0x3943a86d0ce1963084504a))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0xc6d8630a)) (leaf 0x1e230458831)) (.fork (.fork (leaf 0xd219424829) (leaf 0x11ee36270)) (leaf 0x1fa3c47686d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x1c237c6e8db)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x2b9))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x108609264)) (leaf 0x1fa3746689d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xdcdb2362)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1346614c0)) (leaf 0x1fe3f47d87b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0xa213424845)) (.fork (leaf 0x15e2444780f) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xba15429815) (leaf 0xfc5f13e0)) (leaf 0x1f23846c8d7))) (.fork (.fork (.fork (leaf 0x620b414811) (leaf 0x123896)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0x12a64d276)) (leaf 0x1f23d45a875)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xbad6e238)) (leaf 0x1c230450821)) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0x1358ba)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xe75c738c)) (leaf 0x400608be1782e0580a0)) (.fork (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0x145e84286)) (leaf 0x1fe3dc778df))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(prev h 47 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 101 [103, 97, 109, 117, 69, 37] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(prev h 6 4 (by decide))⟩,(up h 88 [96, 120, 24] (by decide))⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(inc h 31 5 (by decide))⟩,(up h 118 [120, 126, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 25 2 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 12 6 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 37 6 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 71 [72, 87, 7] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(prev h 21 6 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 8] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(inc h 34 7 (by decide))⟩,(up h 122 [124, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 3 1 (by decide))⟩,(up h 80 [96, 112, 16] (by decide))⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(pinD h 28 1 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 15 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(inc h 42 6 (by decide))⟩,(up h 127 [123, 119, 111] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x1021fc3785f) (leaf 0x14968b288))) (.fork (.fork (leaf 0xca12422805) (leaf 0xe95cb252)) (leaf 0x19231442845))) (.fork (.fork (.fork (leaf 0x420740c811) (leaf 0xbc5712e0)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0x1be1fc2f81f) (leaf 0x11462126a)) (leaf 0x1de39c718a7)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ae34c2b853)) (.fork (leaf 0x1a625c4a893) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xfe5f525e)) (leaf 0x1f23846c859))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xd55a3344)) (leaf 0x1ee2dc59837)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x12c6514a0)) (leaf 0x1fe3e47b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x9211404805)) (.fork (leaf 0x18a29442805) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xf4de2258)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xc958b240)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x120e3a272)) (leaf 0x1e23bc738af)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xb1d5c2b6)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x109e0c416)) (leaf 0x1c237c6b85f))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0xdedb624c)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x136e6627e)) (leaf 0x1fe3ec5d87b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(inc h 16 3 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 8] (by decide)),(prev h 3 4 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 47 [63, 15, 111] (by decide)),(inc h 28 5 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 22 3 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(prev h 10 5 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(prev h 35 4 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 66 [82, 98, 2] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 19 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(inc h 7 2 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 32 2 (by decide))⟩,(up h 119 [120, 115, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(prev h 0 4 (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(prev h 25 5 (by decide))⟩,(up h 111 [112, 107, 47] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(inc h 38 4 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x78070)) (.fork (leaf 0x1021fc3c861) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0xefdd8256)) (leaf 0x3a06c0d019231844048))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xc257d23c)) (leaf 0x1da2c45682d)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x11a62d26e)) (leaf 0x1f63ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1822e450899)) (.fork (leaf 0x1aa2d44a885) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x105603404)) (leaf 0x1c23746d89d))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x12581a)) (leaf 0x1f62fc5d8b3)) (.fork (.fork (leaf 0x1f22043c877) (leaf 0x13165b27a)) (leaf 0x1f23645c879))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x13a2540e815)) (.fork (leaf 0x13a24446885) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xf95eb3d4)) (leaf 0x1ba35469895))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0xd0599244)) (leaf 0x1722d44a835)) (.fork (.fork (leaf 0x1de1fc3784f) (leaf 0x13b846)) (leaf 0x400788ec1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0xb7567236)) (leaf 0x17e27c4d88f)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x10e615266)) (leaf 0x400708de1b034050060))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0xe3dc024e)) (leaf 0x1822fc5c8a1)) (.fork (.fork (leaf 0xfa1ec3685d) (leaf 0x142854)) (leaf 0x4007e8fa1d83705e07c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(filled h 55 (by decide))⟩,⟨(up h 64 [63, 60, 48] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(inc h 18 2 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 5 2 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 30 3 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [76, 80, 92, 96] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 24 3 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨⟨(up h 60 [59, 64, 124] (by decide)),(inc h 36 7 (by decide))⟩,(up h 124 [108, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 70 [72, 66, 78] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 20 7 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(inc h 9 2 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩,⟨⟨(up h 55 [63, 39, 119] (by decide)),(pinD h 34 0 (by decide))⟩,(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(inc h 2 1 (by decide))⟩,(up h 79 [77, 71, 95] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 26 7 (by decide))⟩,(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(inc h 14 6 (by decide))⟩,(up h 96 [95, 92, 80] (by decide))⟩,⟨⟨(up h 62 [61, 54, 46] (by decide)),(pinD h 41 0 (by decide))⟩,(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x54028)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x14685c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xecdd2254)) (leaf 0x1ce32463847))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0xbf57723a)) (leaf 0x16e29c51827)) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0x116e2626c)) (leaf 0x1e23a464869)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x1021fc3e87b)) (.fork (leaf 0x1a62cc49883) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1025fd260)) (leaf 0x1be36c698cb))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0xd85a9248)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x13d8ca)) (leaf 0x1141f7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x12223c0880f)) (.fork (leaf 0x18e23c43883) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0xf75e725a)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xccd92242)) (leaf 0x1ea2e45a8b3)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x124641274)) (leaf 0x114a27)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0xb45612c0)) (leaf 0x1ba2844e81d)) (.fork (.fork (leaf 0xfa1842e855) (leaf 0x10c611266)) (leaf 0x1c237c688a1))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xe0dba24c)) (leaf 0x1fe3045f89f)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x13ae6e280)) (leaf 0x1fa3ec7a87d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(filled h 19 (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 17 3 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(inc h 4 3 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(inc h 29 3 (by decide))⟩,(up h 116 [120, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(cycle h [61, 62, 63, 64] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 23 4 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 36 1 (by decide))⟩,(bitC h 58 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(inc h 20 3 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(inc h 8 2 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 33 2 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(prev h 1 2 (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(inc h 26 3 (by decide))⟩,(up h 112 [111, 104, 80] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(inc h 39 5 (by decide))⟩,(up h 126 [125, 122, 62] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x14624c42883) (leaf 0x156ea654a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xf25dd3b8)) (leaf 0x1d63346584b))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0xc5d84306)) (leaf 0x1e2304588af)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x11de34466)) (leaf 0x1fa3c4768cd)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x1c2374688cd)) (.fork (leaf 0x1762744d893) (leaf 0x2b5))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x10760740c)) (leaf 0x1fa3846e85d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xdc5b1360)) (leaf 0x1f62ec598ab)) (.fork (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x133e604be)) (leaf 0x1fe3f47d8db))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x7e0ec1b833)) (.fork (leaf 0x11318d) (leaf 0x150870))) (.fork (.fork (leaf 0xba15429845) (leaf 0xfbdf03de)) (leaf 0x1ee35c698c7))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xd2d9e33a)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x129e4c276)) (leaf 0x1f23d4728b5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x11c808)) (leaf 0x1c230450899)) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x111e1c268)) (leaf 0x1d638c51863))) (.fork (.fork (.fork (leaf 0x18220420831) (leaf 0xe6dc6250)) (leaf 0x400608be1782e050040)) (.fork (.fork (leaf 0x1fa1f43a85d) (leaf 0x144e82286)) (leaf 0x1fe3ec6f87f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(prev h 47 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 18 7 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(prev h 6 2 (by decide))⟩,(up h 88 [87, 96, 120] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 31 3 (by decide))⟩,(up h 118 [120, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(prev h 24 7 (by decide))⟩,(up h 110 [112, 126, 46] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 12 5 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(prev h 37 5 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(prev h 21 5 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(prev h 9 7 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(inc h 34 6 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 80 [76, 96, 112] (by decide))⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(inc h 27 7 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 64, 96] (by decide)),(inc h 15 5 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨⟨(up h 62 [58, 46, 126] (by decide)),(inc h 42 4 (by decide))⟩,(up h 127 [125, 111, 63] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0xfe1dc3785f) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xca13422805) (leaf 0xeb5cf252)) (leaf 0x1ca35462885))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x11d80a)) (leaf 0x16a2b452885)) (.fork (.fork (leaf 0x1c220430859) (leaf 0x11562326a)) (leaf 0x1f23c4748e5)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ce38c33863)) (.fork (leaf 0x1a626c4b893) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x1005f925e)) (leaf 0x1151d9))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xd65a5348)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x12d6534a4)) (leaf 0x1f23dc5b877))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0xb21240c809)) (.fork (leaf 0x3105208c11021441004) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xf5de4258)) (leaf 0x1be33c6388f))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0xcb58f240)) (leaf 0x3643c85d0b616628849032)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x122e3e272)) (leaf 0x1fe3c47786f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x11a804)) (leaf 0x13a26c4a81d)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x10ae0e41a)) (leaf 0x1c237c6e8d9))) (.fork (.fork (.fork (leaf 0xf60ec1581b) (leaf 0xdfdb824c)) (leaf 0x1822fc5b8af)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x140850)) (leaf 0x1141fb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(inc h 16 7 (by decide))⟩,(up h 98 [106, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 82 [86, 90, 66] (by decide))⟩,⟨⟨(up h 48 [44, 64, 112] (by decide)),(inc h 28 7 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 22 7 (by decide))⟩,(bitC h 43 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(prev h 10 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(prev h 35 6 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 19 7 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(inc h 7 6 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 32 6 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 78 [77, 74, 14] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 25 7 (by decide))⟩,(up h 112 [111, 110, 108] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 61] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 39 0 (by decide))⟩,(bitC h 60 1 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x7e07c)) (.fork (leaf 0x1021e430841) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xf0dda3b2)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0xc3d802fe)) (leaf 0x17e2bc5588f)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x11c63126e)) (leaf 0x1fa3b4758cd)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1822fc5c8b7)) (.fork (leaf 0x16e27c4b817) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xf216424819) (leaf 0x106605408)) (leaf 0x1c23746a89d))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xdb5af35c)) (leaf 0x17e2ec5583b)) (.fork (.fork (leaf 0x1f21e43a869) (leaf 0x132e5e27c)) (leaf 0x4007c8f61e83a05c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x1422741081d)) (.fork (leaf 0x19a2b446885) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xfadee3da)) (leaf 0x1ee3646b8d3))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0xd1d9c336)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x128e4a276)) (leaf 0x400788ee1d83a068070)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0xb8d6a2d2)) (leaf 0x1c23045089f)) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x10fe18268)) (leaf 0x400708de1b8360680a0))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0xe55c3250)) (leaf 0x1822e450841)) (.fork (.fork (leaf 0x1fa2043e86d) (leaf 0x14267d284)) (leaf 0x1fe3ec7b8bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(filled h 61 (by decide))⟩,⟨(up h 64 [60, 48, 32] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 18 4 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(prev h 5 5 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 30 7 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [91, 92, 95, 96] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(prev h 24 5 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(prev h 12 3 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨⟨(up h 60 [58, 52, 124] (by decide)),(inc h 37 3 (by decide))⟩,(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(prev h 21 3 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(prev h 9 5 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(inc h 34 4 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(prev h 2 4 (by decide))⟩,(up h 80 [79, 96, 112] (by decide))⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(inc h 27 3 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(inc h 15 2 (by decide))⟩,(up h 96 [92, 80, 32] (by decide))⟩,⟨⟨(up h 62 [64, 54, 126] (by decide)),(inc h 41 6 (by decide))⟩,(up h 127 [125, 123, 95] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x43)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x15069928c))) (.fork (.fork (leaf 0xce12423807) (leaf 0xee5d5254)) (leaf 0x1d2364648c7))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xc157b2f4)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x118e2a26c)) (leaf 0x1f63bc758e3)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x16a2944a885)) (.fork (leaf 0x16a2744c895) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x131832)) (leaf 0x1b634c6589b))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xd95ab248)) (leaf 0x1f23045c8b5)) (.fork (.fork (leaf 0xf21dc3a859) (leaf 0x13065927a)) (leaf 0x1f23d4748d9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x3205c0a813)) (.fork (leaf 0x11e23445883) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xc214426849) (leaf 0xf85e925a)) (leaf 0x1e238468851))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0xced96242)) (leaf 0x1722d452895)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x125e44274)) (leaf 0x1e23bc748b1)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0xb65652c8)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x10d613266)) (leaf 0x1c237450861))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xe1dbc24e)) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (.fork (leaf 0x1fa2043e87b) (leaf 0x13de744e6)) (leaf 0x1fa3d47687d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(forced h 32 0 (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(inc h 17 6 (by decide))⟩,(up h 100 [99, 108, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(prev h 4 7 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 29 7 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩,⟨⟨(up h 60 [59, 58, 44] (by decide)),(inc h 36 5 (by decide))⟩,(up h 124 [122, 116, 108] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 20 5 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(inc h 8 6 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 33 5 (by decide))⟩,(up h 120 [119, 116, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(prev h 1 6 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(inc h 26 5 (by decide))⟩,(up h 112 [110, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 14 2 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨⟨(up h 62 [61, 64, 126] (by decide)),(prev h 40 4 (by decide))⟩,(up h 126 [122, 118, 62] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1201c02803)) (.fork (leaf 0x12a23444885) (leaf 0x157ea854e))) (.fork (.fork (leaf 0x1961342580b) (leaf 0xf3de0258)) (leaf 0x1131cb))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xc7d8830e)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x1d21e434829) (leaf 0x11f63746c)) (leaf 0x1fa3b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x119882)) (.fork (leaf 0x1b62744d81b) (leaf 0x2bd))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x108e0a412)) (leaf 0x1fa3744e85d))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xdd5b3364)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x134e624c2)) (leaf 0x1fa3ec758bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x19231c24847)) (.fork (leaf 0x15e23c4580f) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xfcdf23e2)) (leaf 0x1f23846c8d5))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xd45a1246)) (leaf 0x17e2dc598a7)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x13c848)) (leaf 0x1fa3d46a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xbb56f2dc)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x11361f26a)) (leaf 0x1ee3a4738e3))) (.fork (.fork (.fork (leaf 0x9a12422805) (leaf 0xe7dc838e)) (leaf 0x19a32462885)) (.fork (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x144858)) (leaf 0x1fe3dc6f87f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(up h 66 [68, 70, 74] (by decide)),(prev h 47 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(inc h 19 3 (by decide))⟩,(bitC h 36 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 52 [60, 20, 116] (by decide)),(prev h 31 6 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(pinD h 0 1 (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(prev h 25 3 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 12 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(prev h 37 7 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 71 [69, 87, 7] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 21 7 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 10 3 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(prev h 3 2 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 28 3 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 2] (by decide)),(prev h 15 7 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 127 [123, 111, 63] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1fe37c5f87f)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xaa12422805) (leaf 0xe8dca252)) (leaf 0x1ca32462885))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xbc571238)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0x1be1fc2f84f) (leaf 0x113e2043e)) (leaf 0x1de39c718c7)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x1aa34c2a853)) (.fork (leaf 0x340580a012223044010) (leaf 0x1528f4))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xfddf425e)) (leaf 0x1f23846c899))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xd55a3246)) (leaf 0x17e2dc59837)) (.fork (.fork (leaf 0x10a175) (leaf 0x12c651278)) (leaf 0x1fe3e47b8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x5209404805)) (.fork (leaf 0x18a2944a885) (leaf 0x14a864))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xf45e13c0)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0xd20c414825) (leaf 0x120890)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x139842)) (leaf 0x1fe3c4778e7)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0xb155b2b4)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x109e0c264)) (leaf 0x1fe3846f8d7))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xde5b524c)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x13666527e)) (leaf 0x1fe3ec6d8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(up h 127 [111, 95, 63] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(inc h 16 2 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(inc h 3 4 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 47 [39, 63, 111] (by decide)),(prev h 28 4 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 22 2 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 10 5 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨⟨(bitC h 57 0 4 (by decide)),(inc h 35 4 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩,⟨(up h 66 [74, 82, 98] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 19 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 52] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(prev h 0 3 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 25 5 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 13 2 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(inc h 38 3 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5204404805) (leaf 0x6604c)) (.fork (leaf 0x1021fc3e841) (leaf 0x1478de))) (.fork (.fork (leaf 0x107147) (leaf 0x12b8a6)) (leaf 0x3a06c0d019231044048))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0xc1d7c23c)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x119e2c26e)) (leaf 0x1f63ac718cb)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x1722d44c895)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1568fc))) (.fork (.fork (leaf 0xb215424819) (leaf 0x105603262)) (leaf 0x1fa3846e8db))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xd9dac356)) (leaf 0x17e2ec5989b)) (.fork (.fork (leaf 0x1021e43b859) (leaf 0x130e5a4b2)) (leaf 0x1f23a46c879))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1322540c815)) (.fork (leaf 0x19a23445885) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xf8dea3d2)) (leaf 0x1b235469895))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x122894)) (leaf 0x1ea2e45a895)) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x126e4648a)) (leaf 0x1e23a4688b1)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x11b886)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x10de14426)) (leaf 0x400708dc1b034050060))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0xe35bf24e)) (leaf 0x1822fc5c8b1)) (.fork (.fork (leaf 0x1fa1f43d875) (leaf 0x13f6774ec)) (leaf 0x4007e8f41d83705e07c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 20] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(pinD h 18 1 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(inc h 5 1 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 30 2 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(inc h 24 3 (by decide))⟩,(up h 110 [109, 112, 126] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(prev h 11 7 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨⟨(up h 60 [59, 64, 44] (by decide)),(prev h 36 6 (by decide))⟩,(up h 124 [116, 108, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 70 [69, 66, 102] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 20 6 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(prev h 33 7 (by decide))⟩,(up h 120 [116, 104, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(pinD h 2 1 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 26 6 (by decide))⟩,(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(inc h 14 5 (by decide))⟩,(up h 96 [95, 92, 88] (by decide))⟩,⟨⟨(up h 62 [61, 58, 126] (by decide)),(prev h 40 7 (by decide))⟩,(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x4e01c)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xec5d1254)) (leaf 0x1ae32463847))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0xbed7623a)) (leaf 0x1ca2d452885)) (.fork (.fork (leaf 0x1c220430821) (leaf 0x11662526c)) (leaf 0x1f23c474869)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1021fc3c877)) (.fork (leaf 0x1a62cc4d893) (leaf 0x1548f8))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x101dfc260)) (leaf 0x1f63746d8d3))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0xd7da8248)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0xfe1dc33857) (leaf 0x13d84a)) (leaf 0x3ec3f87b8f21cc3585b076))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0780b) (leaf 0xba1340e80d)) (.fork (leaf 0x18e23c44887) (leaf 0x14c868))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xf6de625a)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x121892)) (leaf 0x1722d459895)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x13a8c4)) (leaf 0x1131ef)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0xb4561234)) (leaf 0x1422744681d)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x10be10266)) (leaf 0x1c237c6c861))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xe05b9370)) (leaf 0x1fe3045f8af)) (.fork (.fork (leaf 0xfe1ec2d83b) (leaf 0x13a66d280)) (leaf 0x1fa3ec7a8dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 17 2 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(inc h 4 2 (by decide))⟩,(up h 82 [90, 66, 114] (by decide))⟩,⟨⟨(up h 48 [64, 16, 112] (by decide)),(inc h 29 2 (by decide))⟩,(up h 116 [120, 124, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(cycle h [59, 60, 63, 64] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 23 3 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 36 0 (by decide))⟩,(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 71] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 20 2 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 33 1 (by decide))⟩,(bitC h 54 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(inc h 1 2 (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 26 2 (by decide))⟩,(up h 112 [111, 108, 48] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩,⟨⟨(up h 61 [63, 45, 29] (by decide)),(inc h 39 4 (by decide))⟩,(up h 126 [125, 122, 110] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x670ae13c24045086)) (.fork (leaf 0x11621441803) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xf1ddc3b6)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xc4d82302)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xd219c24829) (leaf 0x11de34270)) (leaf 0x1e23b4728ad)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x1e23a4688c9)) (.fork (leaf 0x14226444819) (leaf 0x2b3))) (.fork (.fork (leaf 0x1b21e42c819) (leaf 0x107607262)) (leaf 0x1fa3846e89d))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xdc5b124a)) (leaf 0x1f62fc5d83b)) (.fork (.fork (leaf 0x1f22043c859) (leaf 0x133e6027c)) (leaf 0x1fe3f47d8eb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x15a2ac1682b)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x1706d95b0))) (.fork (.fork (leaf 0xb215429815) (leaf 0xfbdf025c)) (leaf 0x1be35c69897))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xd2d9e244)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0xf21d432855) (leaf 0x12964b494)) (leaf 0x1fa3e47a875)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xba56d2d8)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x11161b268)) (leaf 0x1ce38c51863))) (.fork (.fork (.fork (leaf 0x18210418821) (leaf 0xe65c5250)) (leaf 0x400608be1782c050040)) (.fork (.fork (leaf 0x1fa1f43a86d) (leaf 0x1438d6)) (leaf 0x1fe3ec6f8bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 65 [66, 69, 1] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 18 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(prev h 5 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(inc h 31 3 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩,⟨(up h 76 [80, 68, 12] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 44 [60, 12, 108] (by decide)),(inc h 24 7 (by decide))⟩,(up h 110 [112, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(inc h 12 5 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨⟨(up h 60 [64, 44, 124] (by decide)),(inc h 37 5 (by decide))⟩,(up h 125 [126, 127, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 54 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 21 5 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 9 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(prev h 34 5 (by decide))⟩,(up h 122 [124, 126, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(prev h 2 7 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(inc h 27 6 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 96] (by decide)),(inc h 15 4 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 62 [58, 54, 126] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 127 [125, 111, 95] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x1fe2043f83f) (leaf 0x1458da))) (.fork (.fork (leaf 0xaa13422805) (leaf 0xeadce252)) (leaf 0x19a31442845))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xbdd742e6)) (leaf 0x16a29451885)) (.fork (.fork (leaf 0x1c22043085d) (leaf 0x114e22442)) (leaf 0x1e23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x1ca38c32863)) (.fork (leaf 0x1a62cc4a893) (leaf 0x1538f6))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0xffdf825e)) (leaf 0x3b03e06c8d61a83204c058))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xd65a5246)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x12d653278)) (leaf 0x1f23dc6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x11e21c07807)) (.fork (leaf 0x3105209411021441004) (leaf 0x14b866))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xf55e33c4)) (leaf 0x1be33c6588f))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xcad8e240)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x12263d272)) (leaf 0x1fe3c4778af)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0xb355f2bc)) (leaf 0x1ba2744d895)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x10ae0e264)) (leaf 0x116a2b))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xdf5b736c)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x13866927e)) (leaf 0x110a1f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 63 [64, 31, 127] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(prev h 3 7 (by decide))⟩,(up h 82 [81, 90, 66] (by decide))⟩,⟨⟨(up h 48 [46, 64, 112] (by decide)),(prev h 28 6 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(inc h 22 6 (by decide))⟩,(low h 108 [107, 106, 100, 124, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 10 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(inc h 35 6 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 19 6 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 32 5 (by decide))⟩,(up h 119 [120, 127, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(prev h 0 7 (by decide))⟩,(up h 78 [77, 74, 110] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 25 7 (by decide))⟩,(conC h 10 (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(inc h 38 7 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x7c078)) (.fork (leaf 0x1021f43c841) (leaf 0x153ea053e))) (.fork (.fork (leaf 0x1a02c05009211822008) (leaf 0xf0dda256)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xc3d8023c)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x11be3026e)) (leaf 0x1e23b4758ad)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c817) (leaf 0x1f23d45c8b5)) (.fork (leaf 0x16e25c49817) (leaf 0x1578fe))) (.fork (.fork (leaf 0xf21842c819) (leaf 0x106605262)) (leaf 0x1fa3846e8d5))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0xdb5af24a)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0xf21d434859) (leaf 0x13e8cc)) (leaf 0x4007c8f61e83605c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x13a26c0e81b)) (.fork (leaf 0x13a2344280d) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0xfadee25c)) (leaf 0x1be3646b8d3))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0xd1d9c244)) (leaf 0x1ea2d452835)) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0x128649490)) (leaf 0x400788ee1d83a058070)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0xb85692d0)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0x10f617268)) (leaf 0x400708de1b836068060))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1288a0)) (leaf 0x1822e4588a1)) (.fork (.fork (leaf 0x1021f43685d) (leaf 0x141e7c284)) (leaf 0x4007e8fa1e83b06e0bc))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(prev h 46 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 4] (by decide)),(inc h 18 4 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(inc h 5 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 30 6 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 44] (by decide)),(cycle h [90, 92, 122, 124] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(inc h 24 5 (by decide))⟩,(up h 110 [112, 106, 126] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(inc h 12 3 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(up h 60 [58, 52, 44] (by decide)),(pinD h 37 1 (by decide))⟩,(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(inc h 21 3 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(inc h 9 5 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(prev h 34 3 (by decide))⟩,(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(prev h 2 3 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(inc h 27 2 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 96 [92, 88, 80] (by decide))⟩,⟨⟨(up h 62 [64, 54, 46] (by decide)),(inc h 41 5 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x60040)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0xeddd4254)) (leaf 0x1131c7))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xc0d7a2f2)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x11862926c)) (leaf 0x1da3ac718cb)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x19a31446885)) (.fork (leaf 0x16a25449885) (leaf 0x1558fa))) (.fork (.fork (leaf 0xb215c24819) (leaf 0x103e00260)) (leaf 0x1f636c698cb))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xd8daa352)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0xf21dc3a869) (leaf 0x12fe584ae)) (leaf 0x1f23dc74879))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x19e23c2780f)) (.fork (leaf 0x19222442809) (leaf 0x14d86a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xf7de83ce)) (leaf 0x1e2384688c9))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0xce595242)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0x1da1f43682d) (leaf 0x125643274)) (leaf 0x1e23bc768b1)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0xb5d642c6)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x10ce12422)) (leaf 0x1c2374688a1))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x12789e)) (leaf 0x1fe2fc5b83f)) (.fork (.fork (leaf 0x1021f43d85d) (leaf 0x13be704de)) (leaf 0x1fa3d4768dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(filled h 31 (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(inc h 17 5 (by decide))⟩,(bitC h 34 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(prev h 4 6 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(inc h 29 6 (by decide))⟩,(up h 117 [118, 113, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(inc h 23 7 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(prev h 11 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 60 [59, 58, 52] (by decide)),(prev h 36 4 (by decide))⟩,(up h 124 [123, 116, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 68 [66, 100, 4] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 20 4 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(inc h 8 5 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(up h 54 [62, 22, 118] (by decide)),(inc h 33 4 (by decide))⟩,(up h 120 [119, 118, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(prev h 1 5 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 26 4 (by decide))⟩,(up h 112 [110, 104, 80] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨⟨(up h 62 [61, 64, 46] (by decide)),(prev h 39 7 (by decide))⟩,(up h 126 [122, 118, 110] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x18a25442883) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xf35df258)) (leaf 0x3943a86d0ce19832c6108a))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0xc758730c)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x11f637270)) (leaf 0x1e23b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x119802)) (.fork (leaf 0x1762744d81b) (leaf 0x2bb))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x108e0a264)) (leaf 0x1ba3344e85d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xdd5b324a)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x134e6227c)) (leaf 0x1fa3ec758db))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0xda19426845)) (.fork (leaf 0x13e23c4580f) (leaf 0x151872))) (.fork (.fork (leaf 0xea15429845) (leaf 0xfcdf225c)) (leaf 0x1c23646a8c9))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xd3da0246)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x12a64d498)) (leaf 0x1fa3d4728b5)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xbb56f238)) (leaf 0x1c62cc528a3)) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x112e1e26a)) (leaf 0x1de3a4738e3))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0xe7dc8250)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x146685286)) (leaf 0x1fe3dc778bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 66 [65, 74, 98] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 19 2 (by decide))⟩,(low h 101 [102, 103, 97, 109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(inc h 31 6 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(pinD h 0 0 (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 25 3 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 12 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 37 7 (by decide))⟩,(up h 125 [126, 117, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 21 7 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 10 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(prev h 34 7 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 3 2 (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(inc h 28 2 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 15 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 42 7 (by decide))⟩,(up h 127 [123, 119, 95] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x1021fc3783f) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x18a12422805) (leaf 0xe9dcc252)) (leaf 0x1aa33462885))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xbcd722e2)) (leaf 0x2c8550a614828c41022)) (.fork (.fork (leaf 0x10aa13) (leaf 0x114621440)) (leaf 0x1ee39c718c7)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403805409004) (leaf 0x1b634c2d853)) (.fork (leaf 0x1a626c4a893) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xfedf625e)) (leaf 0x1f236464899))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xd5da4246)) (leaf 0x1ee2fc5b897)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x12ce52278)) (leaf 0x1fe3e47b877))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x11221404805)) (.fork (leaf 0x3105209411822042804) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xf4de23c2)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0xc9d8c240)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x12163b272)) (leaf 0x1e23bc7386f)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0xb255d2b8)) (leaf 0x1ba2844e89b)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x10a60d264)) (leaf 0x1fe3846f8cf))) (.fork (.fork (.fork (leaf 0xf60ec1982b) (leaf 0xdedb636a)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0x13766727e)) (leaf 0x3f43f87d8f21d43685d07a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 16 4 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(prev h 3 5 (by decide))⟩,(low h 81 [82, 83, 85, 89, 65, 17] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(prev h 28 5 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 14, 2, 26, 42, 74] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 22 4 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 10 6 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(inc h 35 5 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 19 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 32 3 (by decide))⟩,(up h 119 [120, 115, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(prev h 0 5 (by decide))⟩,(up h 78 [77, 80, 110] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 25 6 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 61] (by decide)),(prev h 13 3 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(inc h 38 5 (by decide))⟩,(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x73)) (.fork (leaf 0x1021fc3c841) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0xf05d9256)) (leaf 0x360680c918c31044048))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0xc2d7e23c)) (leaf 0x1da2b45282d)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x11ae2e26e)) (leaf 0x1fa3c4768eb)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b815) (leaf 0x1e23b4588ad)) (.fork (leaf 0x16e2644b893) (leaf 0x188f0a612))) (.fork (.fork (leaf 0xf21842c849) (leaf 0x105e04262)) (leaf 0x1fa3746d89d))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x12589a)) (leaf 0x17e2ec5983b)) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x13165b4b4)) (leaf 0x4007c8f41d03605c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x13225c0c817)) (.fork (leaf 0x15a27446885) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x12e8ac)) (leaf 0x1ea35469895))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0xd0d9a244)) (leaf 0x1ea2e45a835)) (.fork (.fork (leaf 0x1de1fc3782f) (leaf 0x13b8c6)) (leaf 0x400788ee1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0xb7d68236)) (leaf 0x17e27c4b88f)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x10e615428)) (leaf 0x400708de1b834050060))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xe45c124e)) (leaf 0x1822fc588a1)) (.fork (.fork (leaf 0x1021f43a85d) (leaf 0x1428d4)) (leaf 0x4007e8fa1e83705e07c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 64 [63, 60, 32] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(inc h 18 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(inc h 5 3 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 30 4 (by decide))⟩,(up h 118 [117, 120, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 44] (by decide)),(cycle h [86, 88, 118, 120] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 61 7 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(inc h 24 4 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(prev h 36 7 (by decide))⟩,(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(inc h 9 3 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨⟨(up h 55 [63, 23, 119] (by decide)),(pinD h 34 1 (by decide))⟩,(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(inc h 2 2 (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 26 7 (by decide))⟩,(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 14 7 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩,⟨⟨(up h 62 [64, 58, 46] (by decide)),(pinD h 41 1 (by decide))⟩,(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x5b036)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x1468dc))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0xecdd23a2)) (leaf 0x19231c43847))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0xbfd7823a)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x1c619431823) (leaf 0x11762726c)) (leaf 0x1de3b4758e3)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x19231444885)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xf21842c857) (leaf 0x102dfe260)) (leaf 0x1f637c6d8d3))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xd85a9350)) (leaf 0x1f23045c8b7)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x12f65727a)) (leaf 0x1f23dc7a8d9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x13e23c0f80f)) (.fork (leaf 0x19222443885) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xf75e73cc)) (leaf 0x1e2384688cd))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xcd593242)) (leaf 0x1722d459835)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x124e42274)) (leaf 0x1e23bc768e9)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xb4d622c2)) (leaf 0x1ba2744a81d)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x10c611420)) (leaf 0x1c237c50861))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xe0dba372)) (leaf 0x1fe3045f83f)) (.fork (.fork (leaf 0xf61ac2d83b) (leaf 0x13b66f280)) (leaf 0x1fa3ec768dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(prev h 17 3 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(inc h 4 4 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(inc h 29 4 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(inc h 23 5 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(prev h 11 4 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(inc h 36 3 (by decide))⟩,(up h 124 [123, 122, 108] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 68 [67, 66, 100] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(prev h 20 3 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(inc h 8 3 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 33 3 (by decide))⟩,(up h 120 [119, 118, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(prev h 1 3 (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 26 3 (by decide))⟩,(up h 112 [111, 80, 48] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [96, 127, 31] (by decide))⟩,⟨⟨(up h 61 [53, 45, 29] (by decide)),(inc h 39 6 (by decide))⟩,(up h 126 [125, 118, 110] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x790da1ac35061092)) (.fork (leaf 0x12621441803) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x12c828)) (leaf 0x19a32c4584b))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xc6585308)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x11e635270)) (leaf 0x1fa3c4768ad)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e23b4688cd)) (.fork (leaf 0x13a26c4981b) (leaf 0x2b7))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x132834)) (leaf 0x1fa3746a89d))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xdcdb224a)) (leaf 0x1f62ec5989b)) (.fork (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x13466127c)) (leaf 0x1fe3f47d8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0xfe1dc1f837)) (.fork (leaf 0x13e2444780f) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xfc5f125c)) (leaf 0x1c23646b8c9))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x123816)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x129e4c496)) (leaf 0x1f23d46a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x11c888)) (leaf 0x1c230450891)) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0x13583a)) (leaf 0x1da394718a5))) (.fork (.fork (.fork (leaf 0x18220420821) (leaf 0xe75c7250)) (leaf 0x400608be1782e058040)) (.fork (.fork (leaf 0x1fa1f43685d) (leaf 0x145683286)) (leaf 0x1fe3ec5f87f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(prev h 6 3 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 31 4 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 12 6 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(inc h 37 6 (by decide))⟩,(up h 125 [126, 127, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 71 [72, 79, 7] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 21 6 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(prev h 34 6 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 80 [72, 96, 112] (by decide))⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩⟩,⟨⟨⟨(up h 32 [16, 64, 96] (by decide)),(inc h 15 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨⟨(up h 62 [54, 46, 126] (by decide)),(inc h 42 5 (by decide))⟩,(up h 127 [125, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0xfe1bc2f83f) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x12a824)) (leaf 0x19e32463847))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x11d88a)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1c220430851) (leaf 0x115623444)) (leaf 0x1e23a4728c9)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x1d638c35863)) (.fork (leaf 0x1a62cc4b893) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x1308b0)) (leaf 0x1be3746d8d3))) (.fork (.fork (.fork (leaf 0x6e0cc11813) (leaf 0x124898)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x12de54278)) (leaf 0x1fe3dc6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1322240c809)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x12d82a)) (leaf 0x1de37c6788f))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xcbd90240)) (leaf 0x10f1b3)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x12363f272)) (leaf 0x1e23bc5786f)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x11a884)) (leaf 0x1ba2744d88d)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x133836)) (leaf 0x1c237c6e8a1))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xdfdb836e)) (leaf 0x1fe3045f8b7)) (.fork (.fork (leaf 0x1f61f43d83b) (leaf 0x1408d0)) (leaf 0x1161fb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 48 [40, 64, 112] (by decide)),(prev h 28 7 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 9] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(inc h 35 7 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 7 7 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 32 7 (by decide))⟩,(up h 119 [120, 87, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 78 [77, 70, 110] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 112 [111, 110, 80] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨⟨(up h 61 [62, 29, 125] (by decide)),(pinD h 39 1 (by decide))⟩,(bitC h 60 1 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x7f07e)) (.fork (leaf 0x14621c42883) (leaf 0x1546a1540))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xf15db256)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xc458123c)) (leaf 0x1de2bc5588f)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x138840)) (leaf 0x1fa3c4768e5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fe3dc5f8b7)) (.fork (leaf 0x16e25c43817) (leaf 0x158900))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x106e06262)) (leaf 0x1fa3846e8cd))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0xdbdb024a)) (leaf 0x1f62fc5d89b)) (.fork (.fork (leaf 0x1f21e43a859) (leaf 0x13365f27c)) (leaf 0x4007c8f61e83a06c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1c628c31823)) (.fork (leaf 0x19a2b44e88d) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xb215429845) (leaf 0xfb5ef25c)) (leaf 0x1be35c698c7))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0xd259d244)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x128e4a492)) (leaf 0x400788ee1d83a0680b0)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0xb956b2d4)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x110619268)) (leaf 0x1d639471863))) (.fork (.fork (.fork (leaf 0x1821041f831) (leaf 0xe5dc4250)) (leaf 0x400608bc1702c050040)) (.fork (.fork (leaf 0x1fa2043e85d) (leaf 0x142e7e284)) (leaf 0x1fe3ec778df))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(prev h 46 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 18 5 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 5 6 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 118 [120, 114, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(pinD h 63 1 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(inc h 24 6 (by decide))⟩,(up h 110 [112, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(inc h 12 4 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨⟨(up h 60 [58, 44, 124] (by decide)),(inc h 37 4 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 21 4 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(inc h 9 6 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(prev h 34 4 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(prev h 2 5 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(inc h 27 4 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 96] (by decide)),(inc h 15 3 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 62 [64, 46, 126] (by decide)),(inc h 41 7 (by decide))⟩,(up h 127 [125, 119, 111] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0xc3)) (.fork (leaf 0x1021fc3e879) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x18e12423807) (leaf 0xeedd63aa)) (leaf 0x1d2364648c5))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x11e80c)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0xea19431845) (leaf 0x13783e)) (leaf 0x1de3ac718cb)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x1ba3344e88d)) (.fork (leaf 0x16a2744a885) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1318b2)) (leaf 0x1f636c6989b))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0xd95ab354)) (leaf 0x1f23045c899)) (.fork (.fork (leaf 0x1f21e43b875) (leaf 0x1306594b0)) (leaf 0x1f23d474879))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1a624c29813)) (.fork (leaf 0x13623c4688b) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xc214426811) (leaf 0xf85e93d0)) (leaf 0x1aa34c49853))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0xcf597242)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x126645274)) (leaf 0x1e23b4748b1)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xb6d662ca)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0x10d613424)) (leaf 0x1c2364688a1))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0xe25bd24e)) (leaf 0x1101bf)) (.fork (.fork (leaf 0xfa1ec3a86d) (leaf 0x13e6754e8)) (leaf 0x1fa3d46e87d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 64 [63, 62, 60] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(prev h 17 7 (by decide))⟩,(up h 100 [98, 108, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(prev h 11 6 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩,⟨⟨(up h 60 [59, 58, 124] (by decide)),(prev h 36 5 (by decide))⟩,(up h 124 [122, 116, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 20 5 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(inc h 8 7 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(inc h 33 6 (by decide))⟩,(up h 120 [118, 116, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(prev h 1 7 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(prev h 26 5 (by decide))⟩,(up h 112 [108, 104, 80] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(inc h 14 3 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩,⟨⟨(up h 62 [61, 58, 54] (by decide)),(prev h 40 5 (by decide))⟩,(up h 126 [122, 110, 62] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x10a20c02803)) (.fork (leaf 0x18a25446885) (leaf 0x15aeae55a))) (.fork (.fork (leaf 0xa213425845) (leaf 0xf3de03be)) (leaf 0x1151cb))) (.fork (.fork (.fork (leaf 0xd20c414827) (leaf 0xc8589310)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x11fe38270)) (leaf 0x1fe3c4778eb)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xb0559232)) (.fork (leaf 0x17626c4981b) (leaf 0x2bf))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x10960b264)) (leaf 0x1fe3846f8db))) (.fork (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x12681c)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x13f84e)) (leaf 0x1fa3ec6d8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0xf21a42c849)) (.fork (leaf 0x19e27c4780f) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xea15429815) (leaf 0x12f82e)) (leaf 0x1f23846c8c9))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xd4da2246)) (leaf 0x17e2dc59897)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x13c8c8)) (leaf 0x1fa3d45a875)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xbbd70238)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x11361f43c)) (leaf 0x1d239c718a7))) (.fork (.fork (.fork (leaf 0x18a13424845) (leaf 0x129822)) (leaf 0x19a32462845)) (.fork (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x1448d8)) (leaf 0x1fe3bc6f8bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 66 [70, 74, 98] (by decide)),(prev h 48 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(prev h 19 3 (by decide))⟩,(bitC h 36 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 52] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(inc h 31 7 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 0 1 (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 25 4 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 61] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 10 4 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 122 [126, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 3 3 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(prev h 28 3 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 98] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 127 [119, 111, 95] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x27a44df886d1381392671b8e3b199638d44f589e9136e26e44d289a7133226147238927127225244ac896912c2258c06b84c31025391e4d389a513d627a448f892101b213144094e459c7a39144f34e3d93b238344ed4e459c8a38fc72189d513ae26fc4e08e3d12d6262466389b71c83269443589a6998f331c4ce4e3d938226fc4b0886512c5390e71f8e4312e138fe71f8e3512b538fe71f8ccb129538fe71d8e3f1275391671b8e449c7738dc71d89289c6f38dc70489149c6f38dc7038e3311fe240447a88f711ce234c4668847119d39167228e3b1c7e390c71a8ccb137a331c4ce89bb134e2694494893b1296256c4b8898912d625b44b0896312b2252449c8927123e248406f84c91025331e7218e371c1238ec71f8ccb1c6a35a46638e3912de23fc4c38915133e24a44c1893b12d6252c4ad4e439c8638d44ae4e439c86332c4a64e439c7e390c49e4e3f9c7638fc4964e3b9c76382448b4e3b9c6e38ec4824e379c0e38dc4744e0791c2381c4714e399c72263a722ce451c6a332c7218e3f1c1238ec4d089a3131e35a44c38cc712de25744a6893d125a245c4818e3991ea213c47b4cc7931e258443189629ad3263c4bb886712f139167228e3f1c8638d46658e091c6e262c4c6897712f235a448b892d127a25344ae896f12e225844ad894b127624a448a8cc711d223fc05288f4998f238466388e29ad338ec71b8903120a23dc4748d6911c539167228e351996390c71f8e091c7638dc719897312ea25844ae894d127a24ac496891f122e240c48288f511d6003c46688d29c7f382471f89189c132434704890e9c8b38d4722895e9c6b254470989529c8b332c722894e9997250470589429c8b390c722893e9c87390c71f892f1262247c48c890d1996243a722ce451c8624ca722ce451c6a2472722ce451c72242a722ce451c7a23ca722ce451c82237a722ccbf197a232a721ce351c7e246a71ace391c6a242271cce3d1c7223c271ece411c7a2372720ccbd1976232271fce351c76241a71ace391c6a23ba71cce3d1c72236a71eccbb1972231a71dce351c6e23b271ace391c6a236271cccb9196e231271bce351c66235a71accb7196a230a719ccb519662302717ce2f18fd38c663e8e2f904e31ea711ce23169d38b67118b4c9c57388c5a54e299c462d22713ce23168d38965a28e23903a2d0a710c009111e002a70fc009111a002a70ec0091116002a70dc005110e001a70cc005110a001a70bc0051106001a70ac00910de002a709c00510be001a708c00110b6000a707c00110b2000a706c00110ae000a705c00110aa000a704c00110a2000a703c0011096000a702c829103e20ea701c827103a20e2700c81f105220da6ffc81d104e20d26fec725001537ee391800a9bf31c840054df78e3e002a6fac71d001537ce38d800a9be31c640054def8e2e002a6f6c707001537ae382800a9bd31c0c0054de78e02002a6f2c6ff0015378e37e800a9bc31bec0054ddf8dee002a6eec00b0dea00226edc00b0de600226ecc00b0de200226ebc00b0dde00226eac69f000d374e34e80069ba31a6c0034dcf8d32001a6e6c697000d372e34a80069b931a4c0034dc78d22001a6e2c68f000d370e33a80069b8319cc0034dbf8ce2001a6dec66f000d36ee33680069b7319ac0034db78cce001a6dac665000d36ce33180069b63001c33080049b5f001c32f80049b5b193c0014dab8c9a000a6d4c64b0005369e29880029b4b14bc0014da38a5a000a6d0c5050015367e281800a9b3b14040054d9b89fe002a6ccc4fd0015365e27d800a9b2b13a40014d9389ce000a6c8c4e50005363e24a80069b1b124c0034d8b8922001a6c4c48f000d361e24680069b0b122c0034d838912001a6c0c487000d35fe24280069afb000c24080009af7000c23f80009af3000c23e80009aef000c23d80009aeb000c23c80009ae7000c23b80009ae3117c0014d6f88ba000a6b6c455000535ae22980029ad311440014d67869600226b2c3490011358e1a380089ac30d140044d5f868600226aec3410011356e19f80089ab30cb40044d57865600226aac3290011354e19380089aa30c940044d4f864200226a6c31f0011352e18e80089a93002418d800a9a8f002418c800a9a8b002418b800a9a870b140024d418586001269fc2c1000934f615f80049a770af40024d398576001269bc2b9000934d615b80049a670ad40024d3185260012697c291000934b614780049a570a340024d2985160012693c2890009349614380049a470a140024d218506001268fc27f0009347613e80049a3709ec0024d1984f2001268bc2770009345613a80049a2709cc0024d1184e20012687c26f0009343613680049a17001413580069a13001413480069a0f001413380069a0b001413280069a07001413180069a03095c0004cff84aa000267ec253000133ee128800099f3093c0004cf7849a000267ac11b001133ce08c800899e3045c0044cef822a0022676c113001133ae088800899d3043c0044ce781fe0002672c0650009338e031800499c301840024cdf80be001266ec05d0009336e02d800499b301640024cd780ae001266ac00100aa000a669c00100a6000a668c0390001333e01b8000999b00d40004ccb80660002664c0310001331e00f8000998b00740004cc38036) (ReplayFast.packedGroup 6 0x205c0c681ba9fef195c32e8ff58482208a7f9c76b11661da27f8c59d055620aa768c6b31da13fbe27088129fdb011c16e80f09fd70a946ff4fe9905602640468dff06da0a941dd4fe786b60d647dc87649eeb3924023804b1eea208a7f2c07b1bfd3f8e7f183d5105d3f8e3dc87c5105a0f3c40c4fdf9fbe20b27f0c36d07693f7e39387e89fbb090c4114cd999b221147364fdb8f5a20aa7eccef5072220aa66cc81119b2338c0094fd781f6204a68ccd191a7233646ff4fd5902e3f242a3818d10313f4e41586891f613f463d3882a9f9f3e747c58ecc9f9b19644114fcb8166210405b4fc98372205a7e3c5cf0b92205c40c818d03713f161db882a9f87205c66d8cd703713f0629d85411f7f075c40c4f099e1220b27dec823041609027ddc2ed05ba0b9c3718fb98cae208a7dbc3710ef220aa7dac67b0cee38027d9c81309be226426e4fb190561c443d34faf81e2204a7d6c8230e5a37ec3244fab80ea019c6ff4fa98a16150c2bd4fa7905e1edc2e4880a9f4b0ab415988210cb618927d1c22510413e8640984df113e13827cfc35907f93e763a1873f1c093e6e37186e50d5a1b0c7004f9986de0dc42b74f97836e205a7cac8131eaa380425a84de9f27206c29b85ee9f23394c03c85789f1f20442348f8d8bfa111a7c5c7470e8238127c4c81703da3de27c3c12710293e0e0908f829f0b14ec40c4f838246049c408849f0add3e0641587710f4d3dfe416817108013df63448f7b856220827bcc1b5102d3cee79d88149cc339844154f779022212400a88109eeb204c35884f109b53dae7b58bf69ee73dac5fa4f699ed2313a7b8cf6b17f13dbe7b58bfa9edb3da46284f6b97e238645f94f699896387c6264f0f8a363c3a791cf23181d3d9e7918c0c9ecb3c8c6084f639e46304a7b0cc2105f6308a7afc5c50b92172c40b882f071206d27aec3c307f93d6e70e83229eb317242fb4f578b7e20627aac499094638027a9c1bd102d3d4635e86bb105a0ba44114f4f9c2e0db41404f4d828e20527a5c4bb01aa20627a4c7710ef23d1e1fc882c9e8b0f141fe4f43903613c42f74f418452208279fc2a3053637fa79ec5c50bed3cee38981469e733b0c3d38de30e1a381279bc2a1053237fa79ac81b1e67173c2fb4f31905e348469284169cc7398c4154f2f87fe20b2796c7710ef23cae1fd882c9e5305441a981729e4f38741ab83229e4b1a8c3558e009e47302470d8c0a9d97147c7654d618826358420b4f2182fa067278fc33d10293c763d5882a9e371d9c3b28de71bde381278cc82d0d5e1cf43f14f17824e06642b74f158d8a3802789c17b10293696417880b101236946d688329e2320244174f0f8a323812786c53b0aed3c2e078804710213c261b683f89e0738743988f029e0f35547014f0588d21902781c6090df13c0638688249dff1d9c4124efd82ee205277dc6bf1c013be60ee81e91cdd3bde35f86a50dd13bd63c68787102e0e5c4174ef385da0b9c3718ef18ca6208a777c8250e2a196c3b24eed85d21acc1fc4eeb8a1e14247024ee9905a1dc43f44ee786de0de4772c7e910593b8e15582b30dc93b86278881300923b7e03880f09dbb0f1c3e2882e9db7052c0a88e029db320643df8ed7898216fa76ac6850d0619fc058802d10413b4e72980730ae53b4640986b50d5e03d4767c04f10453b3620c882e9d97148c0a68e051c3e380a764c417105d3b1e40d810b0bdd3b162f7881a9d871eac4154ec199623302708ce1117953afe7088bc89d7b38445e34ebb9c222f1275cce111785331e6638a8c9d6f331c5454eb5998e2a22759ccc7150d3ac66638a849d5f331c5414e459c8a287a723ce4714153ab67238a089d57391c5034ea99c8e2812753ce47140538f671e89e49d4b38f44f14ea39c7a2782750ce3d13bd3a7e71e89dc9c87390c4e94e9d9c86274271fce3f13693a6e71f89b29c7738ec4c04e999c7625fa72ace5512cd3a5e72a89649c6b38d44ab4e959c6a2552665cccb128d3a4e66589449c6f38dc49b4e4f9c9e2492748ce4f1245382670489129d1f38244884e079c0e239a746ce0711c938ce71988d49d1738cc4694e89996622fa743c8290f8d3a1641487929d07207c31d4e81903e18e273fc81f0c3139f6414854c9cf7209c1c04e79903a088273bc827032139d66da86a11c0139ce37186e51b6a22e47004e719022004441e80129cdf17dc40d4e6d80322042735c53b1cd20e2440b4e698a76151c733c1bb102d3996415859d0ee21eb2731c7710f4d39863c287a89cbf0264039829d016d397641086570cba208c0fe82249cb720b435987e29cb3209432b873b0ec9395e3db87e49c232efc7088bc0998f29fc7078a809c8738fc4dc8e43198d394604d809d102e37fc2588e171c0138fe71d8e3f1ca1390e71f8e43131138ee72a8e3b12d138fe71d8e3f12d939564b089631ca701dc40984a100fa2042728c9851332266c6b4897e9c7738ec71a89589c7738ec66589489c7738dc71d89389c6f393c71b89269c9f247c4908e4980a2204c235804d102139167238e451419391e4ff8e15140139167228e431c7e27ec4f48e4d1c8e26744c3898912ee25ac05189609c8f38f47228e371c76332c71f8e3513f639344fe89e51c9627444db8e47124e24e4724894912b225b2726c9eb13d221a44c74e4b93d6)) (q (ReplayFast.packedGroup 6 0x204a8b8c245104545be70b8280a2db03cc409516b802e20428b4c0111021382e7058482a2cf189c41051658c4a20828b1c6231041458640986b309e2137a765c1571d95457e0c1854b102d457682487ef0dd5456e40982e72005456640d84f10be9455e41587750e1a3f6a8aac6411045454e32d876e9dbb3f8c76e8818a2a320b43b887e2a29f023404c8dfea29b385c334514b83ba078440c87b7105d45263a4874b10653f661c490dc9deb3bd47ec51479c3e0cba8a2c53b1fa9381e70388fca287381c47d50b9a1722a428a0d0b9152544fe85c8a94a27b2ba4576513b95d22bba89ccae915d544de5888b14a26b2c4458b513396222c4a85bd0b7164944c685b8b26a25f42dc59150b3a1662faa896d0b317d142d685a8c1aa25742d460c50b1a162311a857d0af18ad42b68568c5ea10f421c6425089a1123232848d091193944a685c8a96a24f42e454c512595d22bc2891cae915e544865748af4a23f2c4458c511d96222c6a88dcb111639446685b8b28a22f42dc5955115a1662fb2889d0b317dd444685a8c1ca21f42d460f510da1623122885d0af18b144268568c60a20f42e454d5105a16e2cb2881d091193d391e7238a1ca203421c64350ffa112323a722ce45146943f66988d25016d3bd61c58ef5105543ee41586830b321eaa87cc35f06c6380a87bc8311a5634c41b28410a1eb39240278047104620442fe86af0c8143ce39c87351d9e05ca878c6030e661be2877c431085e20ca876c02d005e188a875c819013206a4874d03503ad439e40982d1019a03da872c1771029438e41287370a6e1d92870ce53093e02c486fc025102143761dd882aa1b7144c2858e049e3f3c7c41250d980e202c286bcccf106143563c28fdaa1a71d9441250d18aee36142b750cf820e14344088815005201c405850cd9c92013c26d50cb9bd63812864c07f1bfd373e37384db09ba373c7aa50c78e6a208a862c6bf0dcd37e66fc8e04a18720bc1e288189b0f361c6c48f56a18301cc05850bf8cae208c02490baa17b14ec2bc4cdf99be37fa85dc6571fee07f44114e9d896a12e47004e4388962042745c1e30bb6205a719c6af209135a641182cf207639361168235106134de69b8d4301f138f62bc88ab0ae138260bb88149c9f03446ff4e4ba06e20ba71cce39132939167228e479c8e392c71d8e551c6a332c71b8e4f1c12381c47d88f51c7a27dc4f48e99015225da725ce4b1c7e38f44fb8e4d1329392e71e89f91d4a27dc72589cc9c7338e46b48e99132d38e671c8e0711f638247278e37199638d472a8d6912f9381e7038e331d1222f445d8e8b119a20fc4674e3d9c7a390c74d89a7134a3a744df886b138142e67898a8ea16f42dc40c90b910362c840ef8b1ea16f42dc4178b210bb22c7a85ccb2120422c7a85bcb21203e2c7a859cbe51c2e2f9a85ad0b5104642cc41686af182d42ce8598813182a0bb460b50b5a166204c60b82eb182942ce60b8f51182942c66218e1d188942be62a88251e3e314a856cc5b1c423172848d091103242b44168c9b1dba3262856cc9919364244855c7c11031424664d8fe31931421e6409087105a1dfc64150899912322c8448fd99fb220ba844d089212220aa854c2dd05be4122853c12b023e380a852c8250e221db2851cef50f0a3b22850cb510bfe2d4a84fcb6516ce185c3078832a13b024404a8830a137163440b5099903212fc2a28f56a12f204c724846d1f5e01c4408508b9032171484550959c363802849c541031a205a848cc890716322a847ccab195942361c483bca11714ec7ab508999123bd4645508799023edc641502f8a7640ba842c82b05560eda841c82b071a0ee2840c77f07e63b9283fc1d9103141f66728dfea0db01cc836507b843a20c283cc575088615da83bc5750aee394c44e8f0aa0eb04c409d8e029f9b09847e6507386aa380a838ce131c0141be154906d805a02c2835c447102141a64178fd920c13c7e3898f1f1055419e7048e4ea0cb20ac15583baa0c71dac41250539026011c8295061901620ba82fcb510c162d4a82ecb6516ce085c10f8830a0b717f44084ff39fe62092826d04d208d41664098faf01ea021481a5057894e12a470050559c92013c823505381023eba828c80d105d413e3c18f1ca09b208c44d8648a0971da441250498fca20b2823c64310454116403882ea03b204c03780c701ed4086810901ca08720b416483f8a0830de41b7903f8fce20b281ec65b0dc540ee41182451092092a81cc5c90b9e20640be8816a06f0bbc1798dfe9fcb3f9404c80b2a06b03140668dfea06720ac3418ef50f5540c639d86570ed140be40b85c50b26163a816c137025e380a815c3fd10593f967e580b110ba3f92814c82b0b263fc440b902787120eda812c17d031a15e2811c62b0c6620ca810c1e90b9620626e2c8231b8a372c324501f83ca07b440d901d8ba2205a80dc04f01e1406604680690175405e41687b71dd1405639b87e2a027034c7a58dfea0231b9c6dc86e2a01f175c2e78817025e06247a9500d826604d4418500b849221ec12250098b9217d2803c8171f9206ec04a81331061401624d85450ae1353e40a8d4f066e3d32801c81301e6218407a50019022113c44b84489fff009403480b49fb33f643c888169ffb1db445387669ff7204c02480f29ff3) (ReplayFast.packedGroup 6 0x289a753ca151459419e8338ea69d3f3a7c7535105a20a3a4e7498f6b9ed63c8e79190b5a16a4446888910fa21e442e88590ada15a44267549108a0ef41dc4094ea99d52421a6e7d0111b9d3aa67549101a0ce4402878c70f21e1419e71c9066a02b40544164e079c0e479a8a1d1431c6d3a668a18e989c77450c71d51fba286479a882d14322093a4e8a18e929ed7450c7b54f23a2863c8a85ad143216944468a19110a21f450c887510ba286442a856d143215944268a19108a10f450c8434ea9a2863aa2880d1432201419e8a190669c73450c71c51f98d961a328fbc6cb0c7d47d63aa8752a3e71d5431e51f18eaa186a8f7c75508e947b63e587c8a3d71f2c2a751e9860e022271fc369044538ee71d8e3ea3cf38ec4d74e999d32479a71bce371355479e71b89b09c7338dc71c5103a206329a855d103194938be6398e2ea27f31c4717510da21a31a2883d10718d1444e889913ea26744cc89f4e89a22630b2747d133185938465d38e10a16f2e9c85b4e91974a42da665cb7b171d3a565bc8b8e9c6b2dec5c84e239c462d8a88dce2316c13dce7b98b60a243448488d4f71a2423dc27b2cf651ee13a5e55a8acaa1132acc5654ea595662b32663ca65198d3da65328f689c8b39145264e9b9d363a9271fce3f2111395674d90889c6f38dc4c94eaf995232b2746c8cd1d1945064678e8ca1ff233487f5127919e43fa858d0b118cd445688a9126a27f44546175129a22a30a2859d0b3184d449e8598c2aa25b44b46124e379c6e25f271dce371c75440e64b9102a12332548484e2f98f238ba718cc771c61443661e910ca20f30ec886511397b6444a899cbd9222538465de8e10a16f2eec7084ebf97723afa898cbb71d7d3af65da8ebca2332ecc75e4ebb97623aea88bcbaf1d753ae65d68eb8a20b44145b54e939d262d62882ce9316a9388e5a08e229ee72cfc7114e2d967a38b2713cb3b1c5938ae59c8e2a9c532cdc7144f6b9ed6389a712cb331c4d3a4e7498e249ed73a4c59a511b961e446a7b8cb0d22354476585911c9edf2c2488e511f960e447a7b3cb05223d44d65819134a26f2c0489a4f239e4644da897cafd226d3a4e749912e9e473a4c57f512195ce44827b2cae52241448e57191229ec72b84891512595be4492895cadd224944ee56d913aa27b2b6489d50b5a16a44f289ccad522793a4e7499138a16b2b5c749ce931571444655e8e939d262a82887ce931549331e53d8cc69ed329f46634eb794f23ada7b6ca771d6d3ad653a8eb4a15f29cc75a4eb394e23aca758ca6f1d65442e8858eb0a17329ac7584e939d2642e2885ca6d1d273a4c52950ad94ae3a4e7498a3aa21328fc749ce931449421e5148e939d26284a754ce93142d3ab64fa8eac9d5727cc7555101a2023aa2753c9ef1d513a4e7498ea6a2033a4c4f84ea5939e3a92844c9cd1d493a8e4e58ea29d4327247515067a0ce3a8274fc9c51d413a4e7498e9ea0cf271c749ce93135138e674989ac9c7738ec71c4e999d3238e2749c9911d2625ea703ce0720cd450e8a190669d8332bc7604e8d91763a3287fc8bd1d1938be71790fe9c6338c48444e2f9c5e4402718ce31210d44368869108a16342c4856510da21a442a858d0b1215d44368868f6ca16342c47b4510d98824432858cc3f2161444e889910ea22b445488850b3a16642d2896d12d2255444e8898f62a22b44547b250b3a1663c8a896d12d1ecd444e8898c06a22b445460250b3a166300a896d12d1801444e8898f6ea22b44547b850b3a1663daa896d12d1ee5444e5f19112a22b2f8488a50b397be42ca896cbdd225938965988e24a237446c882511da23a445a88fd11f223144d689a9130a26f44dc85b512fa25e2bec899513995a644e2663ccc7220d3ade75b91269d6b3ad48944eb39d6644fa758ceb1228142e685c8a691d5d3a9e4f68ea69d3f270c74f4e379c6e3952749ce931d2d38de71b8e349d273a4c74a4e379c6e332a749ce93126a3a4447c8e8e9d1b3a3474488d09fc73f8c85551e58d0220828f1c7731f373edc4164dcf9b9e204a875c1a321d543c628890f0a05316748144f1b9e36209277bcef71f353ce679c882a9de70b74779509788de425a870c49d21c138ce719882ca013402440d5031a06220927e3d0211f8d478679e881aa3bf392423951dd9c9211c272ec65b1cb9476e72980869dc313e477051d9876a20aa69bcd3710253ff67fe8824a017402c41151d78bee206a7bbcf771cd935866b0882ea3ab386c16351d39c420d328e8c1db1031473e0ea8818a39b074440c51cb882620ba8e4c5c31031471e2fa881a9c1f383c29951c58eda20928e1c5f3103547062f8881aa37f16ec40c51bd8b7a20628ddc247104546e61138820a36f0ed441551b5900a20ba8d9c4df102546c60098810a35f162440b51ad8f5220aa8d5c7af105546a62e08818a34f164440b51a58b1e205a8d1c58b102d46863f1882ca33f191c411519d9c2a141a8cdce13092d39460478e509c1b383408051999c320a528cbc415105d46560e98818a32710444175191883620ba8c7c645104546363148820a317387437c518988922042742cef51d09461e1dc882aa30b0ef441551838f4e20aa8c0c401105945fe26e8812a2fb136c409517b889e20428bcc44d102145de07a8812a2eb03dc409517381f2))) (q (q (ReplayFast.packedGroup 6 0x3ed29afc2e710453a2e80f8e8aa6bb0b44172914ea0370b9c80d535b871a399a9acce4922d14d5e2a28574a6ab194436386eaa62b0cdc98a53538dce22c43745351a2fa36048bf534f9026119c24f917ca69b43e4766534ba0961fbc37353498dce40446e68f54a543205c18082ff25414a2e40c818925154d1e9579317011637fa999cc3126654d160a8907ea6872d9c43e8b649c1713bc705534196a2083c5a9533f934e12ec4d2533d954e2afa99dca511d96293a99cc1731e52052c70153379842308c99ac30105fe37fa999d2bd24454cc64bb809b12f14cbe5ca888117254cb677d86e6a65702740595329a60220ba993d0ff086e3a32992c82308da4a92991cf1f230d4c865a8860516a5462e387860323154c7e410833b005a02cc697931da37221e47a0531b9f6a453498c4e579cae20b298ccefb1f6a1baa98bcb95172608f41188830a62b0cc470152e9805a4ba2989d3132089490e9218818a627379c788531181a23eaa987c38f1f914c365b3821b16c94c2e32e865b19ee2082984c04f260f4b9c81a9176a60b3b447928e1920694c0e81a9098a59f4b3c41653019cae20b297fd13717aa38a488c8b5b173e2db45c14e518956394297ed0ff08723a3297dd03525e54be626c8faea5ef1fbc37552f59f5e21ac07e52f39fae214c8ba52f1a06a4652977c03b01923f5a976c6b50d5e1acc975d01b10454ba615680b0a5cf0b3c1718dfea5cb081c8b452e3811e37fa970d14f01754b7e6e586c1172a308491152dd972a08ec5c952dba29e02da96cc977095625e296bcd1720694b5689e9136a5a7205c8a78fc9072a37fa968cd391bfd4b3e3db903ea54b208c32992a49d1338945c48ba3226244e45c28b9f1d114b362868810a597386470050f19c3a43c2964c7090f123f6a963c60122994b160168f3f01614b0e01f804510614b0601e804310614afe41687b71dc94af661086c918454aee79f906ca5733ecc40852b7813a37fa95acefb1e214ace8098fbea5633c3c8de4e8b9d1620ba84ac4b1212a37fa953c517254d4a7e94f882ca55f2e5411b8b92a55b208c7268cf710f23f72955c43520014aa66108c2305e20bd46ff52a78a2a3812952c5fd22a94a8e154906c99ef208c8b88ff503f23932668cfdd1fea334467b8830a54337fc8a781811f914a7e3db903e9c1711947054e4d812a0244726914ea53b31b487c8c6aa537206c0bb8814a533127c4085297816e4a4c7e98820a52b19fc81e5293816e213405d52919b1a46ca947ce9d103238040be84b71f7d4a3625e84b71c013c2e24d8f0aa517052c83f51a5a35e36248d25289a27e42aa943d263227d4a165a881ff16a53fe65288153149d35fe0fe804b22d136166c28d7f2135370640b878b1b8246ba734ce691ff22062941c813206a45d2940c5c9207220640f48e66a4ff07ec7ad527d8a46147c702527b83f245ba93cc6831f7549de3bb86a90c0e453293acefb24a149ce77d86e8a39720bc80f91caa4e33f547e3901f105d335e66b8d311bfd49be0f98ec4a4db31b4635836724d70d94418526991ea00bc47b5267953a424c54f5265972a2e4c929862d1065498e6368f8b18d5498651181391441497e40c814b0312474292ec8111c92013c835860b1045496e1bd82011eb548e61bd9238a0f7085483d524f829e493a77dc6c31df54966050809f1bfd495e8b6815b23a149564d380cf1349494e5ca8637172546766db8e011b0636148ce52518dd222d437251478e9a451a91fd23f20c5366e6cd91aea49f00ec0b9524da05a3de28bdc8111c86226c8bd524b8f0a426a924c5fd22c5491e8618e6ea0c33e748e24de3905e1ca43988e051f3a3bfc6f19060a48b1ca470252219c92013c02392209f1b3e3440852439c0a150c28c91a89c1f3f446f18f1ca44341ac2fe8822a3ff1cf43f5510fa05a399a7c6c4591f193a5e090819ca4830ce41998e02a313462430592409cab31b43a68c6aa2031c247024e079d52381c7508eab143244047538a4123ce3ac472a8ead143628bc5238e471c8a28cc5248cc714c23db474b910f14ba42bc5588aad23fe2b1c5618abf1ee2448c892913b1ee63dbc7b391371d2a4882781c7750e1a3c0a910ce271c5638a45af8b5d16b62dd45b88b6d17162e1c5c190b717462e7c9104d9f9b3a10c46cf842f21de45247075241a00245ec0178fa2a47f22dc77f523d841a3d6a91dc1cd02e548e6100916ea46f19544115235840a3d6a919cf9d209548c67ce9044a423208434388210bfa1c4422c9210a45f3c6c7ed522d8a162042915cd131bfd48a65ca86311725488e5bb8b731d22488a913c7090f021ec2912c047009e208c408872921b5488e5c58b8717422e74910d1311d1344645eb8bd51d1244a461b9106a43f0e3c7e250c38b8a173c861521d88c620ca90dc3c10796486641785c91031485e2e985c7218548567ce9060a42700a440852118caa458a907c06d010637fa906c38f21b935b6410845722ce35b4721520b905643f4904c29d230d481e157868510553ae675c8bd0a40b2e045cd520397022e5a89ccb5716d13a4e7498b6e9c4b2d5c5b74f239e463892897d12f1c4944ee55d913aa223444489c5201957644e2885d10b154542e685c8aa2a3ff442c5545109a21229528feca3d14a938de8848a5aa3cf28f452d5087942a) (ReplayFast.packedGroup 6 0x4c1e9838812a73f031c9cf535fa6be204a940c5cf250135b66b68810a46748cc4124f8f804a3e3aa18d431105d511ea238812a59b01cc9664e07805a205292ec04724b949de33e9276a1e71cdc87951e3a3c6381a8d5d1ab10554bce9798812a47f48fc4124f038a263c0a97ed2fd102151761e48402a8b7424c83f5459871a380aa2bc5430ae149163989244a8ab1cc47ce54538e6a4682a28c1af230d46c65c18b8523622dfa97fc2c905aa453aa09c5c9286d3e3e9dd802d1f1e20827ecc82b05563f629e2c389289d3aae8fd8ea11d564f1440b8ad1266244ac8a18f671d3e38ac753941316ba29645b88eb1170e2a9c5d18abf226244f497f93e8a89f1dc43bf90dca863079ca18544d8782474aa25d19710ee4642a24c33b054e46da78ac6c11e29511e24f846922f951160918810a1434d048508822a88713c435886e2a8831dfc1f18fe31dc94c163599305102550fe8598c38a8773bd4a1d543d9fc640faa1dcfe30fda50daa1cc81b09ea167c7625437905e407c764543590461abc9925433905a3c948d052fba5f6204a693c0b11a4e02ea9fac81702fa4fd2926d24d102d343e05880bb1a1e349ca0a52cd9ca601c4966856ea8630e24766542fa4e215d28b5c84322d546c65be9343227139c64088e7122d246c40118ccd10614dfe672937ea4972f549f44d9b902e1e146cd924aa85b0834816542b818e393aa14c7ed1e39509e75f93e917aa509688c8ebd265e2e62a11c7bd1c095086439852aa497492c40b541f9c2637faa0ec8190f6e46a2a0dcfe320fd506641582ab236d3c1641185fd1e09505e412865b21a5505666e8dfea82729045218a3724c2421a6b5d1631ad64632a08c82d0d6641228d5d1ab115646b2a07cd571aaa3b329ffc81309e24ffaa06d14f1e7e02caa05c8131f5e3f5c1729034a8134eec0595407a36e34948c24d69812a0264046809110464b9c6b480491f7a453aa02c77f0ee24612a01c6b30dd150063598812a7ff1acc8be4f619d222e848988bd7173a44645ea91131732445c5e99115221a30dc61c8c311ec242ca9fec9a7134a4cfc80988189e97269c7a589a4a7f742c46375141902245040069126a7f325dc0478978a7ef3aac9e253f5a29e3f229f9c20f10214fc6528851d149d4fa65eb911322524fa29f7cb670c2a2d929f6c5431c794a1633c867d1c014d069a0928510214fae889911527d330dc88353e794464a9c51052b5905e1edc95a50d9804a43629f2c50d093e15c29f1c6810cfe3f129f0cefb105d4f7e35984f10dc5499e54e8a9f24ce151c40c53dd902e469c45791a29bf30e348c25313a62637e482253db8cb620929ecc3591e8d4f5e61b8e2f186642c29eacce11ccd4f4e5b3861316c94f4640b853b234d4f3e1ac923710494f2e9e58fd69db3206429d8ed8a79b3b747ab53cb85ae40d29e4c65b10494f1e32e88249d5b20bc2e78816998f17142e48817071220ba839c35120e53c1e6758f069b97372c3754e079e3e0eb47e85269905e20b41e08ecd1ab64602744c3ff10594e8e29b8824a1cb439440d53a1a7424e8c7445333a7464e849995223a7424e8c91152dfa7464e8496f5321a6424e8c93493a11c0d44569d19114a25b4e8c8965105a64249a48824f6ba64249a47b550b5a64249a485a50ada4d24c848564ea9a64249a47544e459c8a331a7b4ce451ed1450e93491429d3349a474c4e39a4d238e271bd269264238da753d3211d4d419e93490669c7738ec75651fba4d247ea899d3a322653a4e99092691d25444e9d19112a21b4e848865087a642421a883d3a1220d42c69d090b09d1f4e8c7475129a74644a2859d3a321654426934932122114446990926922213c8e93493211e45442e934932122154f169908a18a7874c8450d4e479c8e28ca863c2db218e4f0616f82dd23414efe8f1837910554ef677a83a523594eee0178814a773407c41785cf0b92205c77c8818a76f439c6ff53b590263a748d95311902645dc98892f49f9b09747e69162a7671e2c761535f9c9211b49af8faea7633bd43c28ecca75f453c05a4f079ac63c1a696cf311a5a3d029d6d32510214eae10385ff1041467e5ca86351725372e6e5919ea75304740928e02a74f17ec8a653a5a22e3aec74dd32f24053bc61738ef09c831efc824515f830e457c40c4e459c8e28e47224e3ba4d238ec4e089bf1c823a6a997cba9265e2eaa9d1cbfd274620849038bfea7472ff43408bfea7432094632937118c5391e7239321941e3e1c5085269a4d2205274dd1fb1d354a16942932110414be672492f8a6773fe499d8818a73f034425f8dff1c323c92668c0950122453c68d8cd0a73b05dc40a539b90fe46129c5c18127154e6639490cb247d49664bb925912f14e5e2fe9178a72b20b476e9180a727119c8bb539196a2081c5a950e9a1d22062664cfaf199245d29c7c2ad236d4e3641682e71e8d4e2e0468fc8a71340d48e75387875e3f429c2c0b10176349c9c1cce11bfd4e0687f84331d1949fe19c927ea6ff33747e4537d90224dee0fe9168a6f30b946ff5377a2f2360c835537589ea1b8a9b9c82d1e8e13d47dd537186b61ce4416536f934e12fc4d24d8f9b16363c7ab536d9c2a38129b4d36910314dae41590fd053a3f129b4cf0f23514d9e14e8dfea6cb33f44185363804220c29b0ce130d7e)) (q (ReplayFast.packedGroup 6 0x4c4a9dfd3bf0ace15b4a388f9128da4a8c416877b0efa156c79b88231026013c41592a328be3b649798faf059e0b8c8a5882f084e224c40d8e6f09ea4ee4a3390572416461c82c92e7015a206467285c51f91452e409945f009e3ebca30882d20920b8c16792f31cae414c40c9059019e3864700914b28ce482c82bceef1c0e20828a5c7b309ea452c40b9057233636749ee514b903620647f1817d229606740ac907e9b3b20946ce8f9d1c0a37948314ed980e6204a829c82d0d461ed48244f37a77e159ca388f9128da4a8c416881310461f449ce8e6f10364ee4039882b1026013ca2f92f31f5e13d479b80b707460a74689905925ce422c6728fc89e6f0b8c167946719ba2054973814524154a8e409882328be01cc80d4d139026031c06892e71bfe344c7d7546da8da4a8c40a546d902a51b479b88131f22208ca2f807309ea4bcc0278faf059e0b8c0a29466a8db4efca388f9110463cdc4158567230a501c789881328be013c82c8819198e4e7473752fba6e21cdc9c650599026416497382e300de4bea79bc4f125462052a40c82f1fb2205a7c8cf91254620527c8cf9129024efc2b3856b0ada51c479b877d28da517c41584f109ea13b427b881300e6414c40b8ed920e220849748814a0e3209439a8f131ddd3b6640980731056204435791b7280e0a9415688210ca61a043758ed908b62054090819d270a3c4c0bb8e6f104a171439a881921ea03347eb4ed9902220842fe8d6d102645ec910906b22ce35bc7eb8faf1b7a36ac41990351a7217346ff8ed920e1414ea4084f1102613d4039947110563e444088f370d5e4efc2b3856b0ada1df4a36945f1cbe414c410865328ca0a9434086eb28ea46141c4882f1df6384c6ff8d0d2442522e7eb94899a723eba686c45b102a02ec0d38e96a8eb20844128f130e6a3bbaa32d3bf28e2517c27a84f1102601cc05b90dd034e3a5c40a505390564ba440a4f75a06a37fc40c80c721cb1edc2e48f569f23159c2ad856b0ada3e44872945f09e213d47ba90531fae34e4a3294751a1a02c2a43c82b052e4832a40cf13277e159ca388f3728da520439a8824a903520441094191e3e209432a90d2a90320ac15391b706762052a41cfe31f7d51b6a2f929b09ea13c4a368f1329065202a42c2a52709520e4098073290620bc81c8e971029520e40980731056224c41286570e6a434c78f920b230e0a94156882121ea3f5c40a8d39024237fc672819ca90307d4737547d9db641faa36d45f09ea13c440980731f5e20ac41280730cae1cd487a882125d2205279bd4711056159c9df882d1e6e10ac20f881b105e13c440980731e2639bc81c819d0242205279bd4710ada15ac9df8f371e8e51b440a4f379e6e2052a3ad46528cd3cdea38856d0ad64efca3692a309e2204ca2f807302d23ebaa36c82d02424a8c27a84f128da204c724945f00e60b44172905b270a0672951c177103551b6416882b09ea13c4409945f00e60b441728fd7033a33946ff9479a1fa0a7486e54718ada15ac9df8771105a51c440d947909ea517c278881300e651b441192a31e5e460416882e51e6e392440a905b270a05bc0ce4f37902601cc7eb82e505a2519c40a93bb1daa0094016905b1022208444d8ef122c61c44412546d902620b41ac938ca5471dc4a38881b09ea13c44098073105a517c2b6856b102a4a8c1f291751f5e350c724905b0162519c15188211e2651b282dc02d20b62082951d2a3277e1dc4a38881b28f213d4278881300e62054a2f8ed5105a13dc276856d0ad6159c7a3947b28c20b947898e6f2186485c40b914f01764a4c9dd9465104245ec4088ef120b617f43758d6f22ce35b46d58832a5474efc3b89471103651e427a945f105a1ddc2b6856b0ab6159c278881305ba3d24797835910464a8c40a501d9dba0f347ab921987860f3490c546da6e24f3ca3652a3902601cc7d78e4922ea350c951901d1042416c05880bb011a3cda82dd3bb004a416c835501d902601cc8ba8d431dba206c40b90c3203a0f144178f131e69407640b881300e645d440c908b2132130480e8e011e6e1e2c05b84b1213551e6a3c8814a8f7204c3b8882d05a245d46a18f2ca8f351c440d84f128f220bc2b393bf102601cc40d8121033a40e47898e6ea5770094a3f5479a8e2206c27a84f128be3c4ca3c4ce180e64a4c67092baa8f31dc44168813104a107c44a881b0ace39bc9dc947928f60b9c17282d11046195c2b393b910261dc441693bf28ea3bd43cb8815102601cca3e81210b8a067440c9477030a20846ff8d2728ca51fe82d90eca8fb01cc40b914f1f1204f405d547b8ee220b47f38f2ca8f31dc4416881300e61c4440a882120da4a4c15194770b8a205c8a782d11e5a05a47d75477902641b4151802d00e6349c949881921ce40d495d8ce11f7d51d603991ad0cfe3df44108e070161336e40b914f281a4a4c66d8fc8a6bf119c9af54738cfe3df4410802d016551c60bb8814a8df134c7d7546d904a51ae38890d2a8d34f3c86954678176349ca0a5371a6e22092a32c025102938be4098f5127694c2e32b930aa16342c47174e479c8e292a9e1ce47149138ee71d93c29ca325dc4bc93311ca2205aa31c18d02fa15c2a30c6b505da20b2a2fc10b102613cc086881a9bc722dc6f15189a31220429ccc7312731) (ReplayFast.packedGroup 6 0x4284a628a611eda2abc5638ea51ee23dcc51c8a31148a29748578aab1586448c7b78e2716be332c7538a4114b23ac45538abf224a3d9c7158b5d16ee2e2c40a9341226e38a45ad8b73170e2e8c7088e4516da4cbc5c1924aa683499c9a0505f8e6e5042727ce3922863a344d389a527fa338c72788129c8b38ec9e18f69298a4284933908914c23db45578ac71ee23dcc74a8a391462291452e90af15562b0c8918f6f1c4e2d7c5ba8b8b216e20547538a4114b23ac45538abf224a3d9c7158b5d16e22e1c5d1913127d22f5488c8b9f17062db45ad8e29226e4d0689e913b159e42e4930908723f94c7698e88209ed34f0c7b49341103239149f88a66a6834f0c7fc8f68a78738ec51c93c2a1434284410934120be208a7b4ca611ed153963ba856ea9c71e8434090dc9ce71b0c7394f45905a10847a254e184b6097c4184e3b9c76537e4f5945f13d14e4674c8ea11d4626fc92a9142a67b53149338ab714b23ad45558ac322563d9c7158b5d24462d6c714913723fa44f4759933ca0bf417c9c888109aff35fc40854dda0f63b6aa6dd23d1c053fb640980711fd953667cd87712301535e8cf8e04a9ab20b43de9048a9a7308478a8c22a9a3130440c54cf9d6a3fe452c534396ee2e2c5c68b7d26862dc2a66c3871d914f669ec882ca9971dec289918aa993209432a873521a548de4129371069e48dc869534da69a20ba9f9c60527e5531e2368822a4972e745cc8ebf1d7a492aa62cbcf278e2f32915cfc32455469619d91a4a987194c41054c18c223812a5fc2d322dd4696a5e88249b8337048d28e00a97b196c41054bb9dea3c7c3cd91849e17204c7298f0aa93720ac2cb949aa973205c8a7924ca4f70a8c171927aa96f46846f8903ea96b4c541b58f5aa9674efc2fc54b18e2220840168814a95f05dc40a54ad96da44645c48b9ca9573c7c3cf91b69ef71a047bd4e8b8a6e17e2786c5931e19335e0588cd701653e6e3bf8f9aa94320ac1569464a93f12942b853d1873a06b405b4f01934e26940689466a8eb204c3589474a94b0f348154fb7902a3edc0bb881aa427484c9be53b1a8be518632b86e2a0670d441e5902aa94719fc4104f7d90561a0c7e853b9902e3d4c43b8f969f6f3edc1b7882b0b3a4ee47e88f7d10421c444124f7d902a0dbc415859d1efa13c49ee4f7d9f6e0dbc0cd882b0b3a4ee47be8815032e528c78e8ef529263f24733881706fa40b48f1903329263c4c40a836f10560dfc1be93dd02ee0d44737946107ea0fa47d7917502b65054a09907e9efb0dbc415859d24dd4ee61b7819b277220ac2ce867f104249bc7be5477905e0bf48c953b986de1a0c41554a9a0fe3efc78394150839528e41294a310420dbc415859d1f6e19fc7d854a3a94640cc1b7882b0b3a06640cd837d1f6e52a49dc881509ea3df40168f132926478c78e949b1e9a20bc2788f0728ee4ec42e284231cdd3df67be94a4a77352a4a51903306de20ac2ce819703320dfc0cd837d1f6e20947899493277241fc73781f509ea4a4ca5280ad1efa3f4478e8f011e76428c2788815254e06c4a0a881327a245d404782d125894ee62e293b920fd52a6819836f105616740cb94a9292641fc2e2949ea95352a41be8f0729460dbc415819b29421a0c90394a4a9430dbc415859d03323edc4128fd11056528479d54a9a952528c819836f105616740cb837f03363edc78985f910563a2c2e785c51f7e20bc21193b1232e43eca0a9292a9530dbc415859d1e263b12a51c36f1056167493754159a7a34aca0a503386de20ac2ce903324df517c789926ea0670dbc415859d292640caa50c02d102940ce1f0836f105616741bf819b1f6e40cc41294a1252e453c40b90c3293e528c41094a5015a519ca53c4f122e95296058802d1029528e415859d0cfe3ec2a50d2191a86527c2789174a0670dbc415859d09ea527c90d90c3102e065c1be8fb7102a40b48198e66a93f3c4c2fc549d9e2605dc8e0549b90561e1478e549983d2407c40b85db105d33ee67d9192a92f00940585495820e3b1a953d2a720e9524e0f78f13277239baa48c49f004a204294cce49009e012c409929927fd523e39686af0fd5388e212882e9c8f2b4471d8a2f1c8e29145318f6d155e2b1c7b18f6f1c8a42247b28e271c462d7c8fd8ea127ee28ac5208a5f215e2aac561912b1ece38ac5ae8b771c6a450c74f908723ce3ac45538abf227a44dc7148b5b16e62e3485b8eaaa35b165c3c591aca91b1abc8244d0d9e9a068c05d53ad804a00b49d6547588de45f29d6d3ad10415196415833b1f89513601680b4a8c3205441685e50bce4ee42f4945f28c2486ca1c8f43102651dc03985c902ea05e4949882f229e0b447d791751992056c6a0909d06ba5132a30c815024240b40168f4ca5131c44a344e55905a1cdc7724eaf905e3abc72a9288a8d34dc4a344f998ade3e643bf882c9ea33d44a308812a0e31acc81e52a79c424a9a6f2d3690e8641a26cece491b394f7678981771d8936767a880ef22f9415e9a987ff105d452e06791d11aca3efa9dfd3bf09e24a6a76cd07f1a86474279bc5cf102e20ac1c691871aa64a02951d0831c0551b65bf934316f93e46302906a9b7f1d6c7d38dbf208951c67f19048a1cb439440c4f75859e0b8c7ba53bf9e264efa989c82f105a1edc72b85190d9e)))) (q (q (q (ReplayFast.packedGroup 6 0x3f8c9b8873521e6560c05880b71046056c4088021028a3ebc24d84a510624b9c70c8d2b1c02464c6e68cfd06c234043758edb23763b546a69186ab5b3c4c73785c510323b142688e532abe4ba4410882d1f361dc4ad495852b5702c40a29186ab53196c9798fd72b4f208c39a90f4ab4b2df4410898f1472205499892612701568e77d9590ab434a4c04692c4ab3f206c2e78593238d42c67bc88751f2d556eaad90b0ab3b02a47a9559b835e02d2acccefb1e4a4d4a939cf5125ce384c9395209871e4822ac6c4d12b19565ea74913eab2b40842e48fc903162062ac9cef1276d4fa65ce911927d156464179045236a1ed43c78e00ab1f557c7298f5105ba0b9c16882e5276e208c8a780bb277600949d688111142126c25285fd1b96459c6de8e00a76f3d4416e86eaaaf7394cabd8e1309324edaabdd55f1ca639cc268928321ce3d448a786eb017655ec77d4fe1905656147f09034ab1b126425184d71df64d4aa18c82f07a650c2ac5c021012a02eaac4c04f1f5d47fe35791feab0f4a4c66e92c4a5834b0441880c92005561614e82a52069560ea4b8025054a519aab7cf252ade3802739ce730dc942564bb897925b24fe484a5581a66e384ca6955799d3e55e2abfc81903ce555a8a2cc2118464cdc36086c51c26023470091451b6e15daa93d527225d55f685c9200aaf7129486f5579a25e55de8439527aa4e4802abad3f71d423a8c4e08e71a67e450aa3fd49728fe02c288cd1192a2545ae74f90869cbb00a472e4cd5a4da44fa7a7c20b1e9d516ea2d881899a720440248cd319aa032c66680c31bfe082c8b58e70aae71ef47ef555faabe05dc40a55719dea54d2a66c82f078a5332ab7c7b5207d42ee85d8820aadb34f49bf8dfeaad73d448b65569a34a4222ab3d1851a223f12ab1d5631035542ea858824aacb3cac448902aaac713d47c9554d9756208c6a492dd253a5532aa0d541103555867ac881aaabf206c45184f51e263b12aaec20d22d1556e619951f2165555e40c955721d155268fe8e29217254849008b73225e5522aaccce51f2d4e86a9893a0aaaf062c6ff53d7a25242cc9eb5555a39e33c47df55539a363e8aaa8cb731c61553e1c283871db64e227a2c2dd1e895536a56913eaa97080c8b45549971a38c67128b8923624b2e5d18e11284d53464d294ed29a24b2a9fdd3fb1c61551ea688e0099d733ac676907ea22f445ca8f55459c56545aaa1ca5124fa293aa77c82116fa427ca77554189ea3b12a9fc77110560e24a0255379c7254daa76c9a728562692a77cb8729dd4e869d08e2528da2e24a76553d905a1abc8d0553b9d62548aa9cd1431d3d54de74f8e44aa6b34f46a19436aa670e247e255319c525482a97c0bf1fad54b655b8e991d424fdc71d8a452a3a28ac5208a5f1d6e54645638f691ec644847b9881915f249547fc8f6f2286389c74f9515210e332c850552ba3ce3ac4a918abf227a447c7159517295a54847149529a26e44d457b92011ff2549e8fe90b8aa4b2e54a5650899e3e434a723d4c91041537e7128b8923622e74a128b992a26445c894951f186e42cc619926798ea42c299ecc6d227d4286850933ca98b531493394df2142391a8d8d0a123614fdea6f93f69d57499ca6f90a1298a3aaa9f4d4c527d13d86a628f60a7434284a6293a0a66753149995223a98a488a96fd4c525bd4c86a6f90a1298a4c82882d26729be42848824f6ba4ce537c7b550b5a4ce537c85a50ada9be42b2754d4df1d5138dea6f8e369d73531475c5067a9be419a74fd4df1d3d446e850911aa273428489c5133a98a44ca749d26729be3a4a712d0a11c493a3ea628e8ea213537c8845111a9be499c8884f23a4ce537c7914f73a1423dca885d4df24ce442a85cd26721713da67b4926721113a969338f691d49548e9338aa6aa4342845ad551fa98a2f4a9e1d3c314c138ee71d8a30aa3b4f0c531551ba4ce2aaaa8cd267155d545e8508b5caa2b42845af5513a98a2f52a88d4c517ad543e71d8a2eaa1b3e6c1b78576aa1731d47575509970e2db4a76cba329d94f5640b836b06da493481693d51bfd4e6e9cd90dca9a3269c92a94d0aa0f0dac19a820506aa04b47ad4cd99022338c66c53cba7963ebaa82cf1f1cb1540e37390111b9a3802a80ccc71db62062a46c82d0e6a5232a7fcf2f1a9640aaa7ec02922d153ee4088205025245a2923d2471035432603590c8a95b53145bb8b73171a2e848988e1127d2488c5ea946d295953e61c48e66a9ef517c27a946725e553d667e9170a9e73bd478e54f18cfe3ec282ccc31257a509a9c0cf691c764f0c85094df24ce29847b68aaf158e47ec75093f71462291452e90af15562b0c8918f6f1c4e2d7c5158a4114b23ac45538abf224a3d9c7158b5d268642247b8911b199620448a18e9f210e47f485c913b226e38a45ad8b73170e2e8c708942717062db4712909f225e4e0485a4e5fa8be13d472f9058a9df2db4a76cb83284f5314a1354eb89e217e29d2d205274953a671d94df24ce4284a628a2f148a29748578aab158644ac74c8ea127ee28ac5208a591d622a9c55f913d223e38ac5ae881915f2495489b91431c523a7c5ad908716e647f45c390b917464804708912f1c4a2e0ca13cb9f284d539e40c8185249720640628fbe9b0b3bec4018d849c8b38ec7b493c324ce) (ReplayFast.packedGroup 6 0x4b46ad692d0a2275444a878a4514ba42bca8d8ac322563d9c715951716e62e1c24d8d8326de449c79191051d2646c490293a5173e3af4a8f9513222a444c61b910d24ce44fc6198c6b2166101461052d1905a20ac3b891a10d5e208c26b8f511ca6013c7d750d1a1a215dc94285431e7135fe7298f87113a35faa78d4f1105556b640a81772b5a135c41686af10463d44729804f1f5d56b64128e532abe205497488210cb656b440d8593102e49849988ad10b3a324c5978565156e158c650882d1d8240fc8d090151fc64dc439a872f14ce208c5d5804f25a220bc8478425112642ac8dd89c12b62206457b87bf1f4a385c2528db310221baca4b80252032048c99a83b107520a7405d8f4d1a1a4b9c6ff8179247a02440d4902d22e6032c8c9835d200d3e96aaf898f1d323a849fb8425186231d44128e53102a4ba4410865b16fa3e9405894972776204424d94d31f6a380437593d31b7a45948b3870b0eae10ecaa18c6d21fe54dc89f4fa59472543c522951d1eda54645638f691ec644847b98b7d1ede389ca8a8ccb1042557c4c78e991d424fdc5158a4114be42bca8d8ac322563d9c7159517268642dc2128c3118ea013c9b888250cb620547298f7b07620ea4152829d0dd653b4ac091431d3e421c8f38eb12a462afc89e91371c5254845b98b87174644c4a888fa51c02384c24d8d831bfe204489392af024648f4a9594df26763c8a7d2cf7b16fa20849e98dbd16da2e0ca13913f18da31ac3ab836306be3e948c693a92776467644b93f322d146ee24c84a309a2540a968c04f2abe394c96788192b62126425184d121c23bec77155ad9ca6205441688252b5a205c96891bb084e20bc976882d23424b3c8ce8818a3772054412882d2b5a205c96891bb233a394caaf92e91042196cad7882f084a36dc24c84a309ae1344a81903e9b6f20b472992ed102a209441695ad102e4b448dd919d2b5e20bc760908f1ca6557c57b88190e6a208c39b804f14ce1c9c3979371165e328481f8db7016e023404c92e71f5d36de51c8815102e4984a878a452a3a3db4a8c8ea515a23d947b98e532abe4ba45be898f26623a644e08ea127ee28ac5208a5f215e546c5648f631ede389ca8a8ccb084a30c463a88931756208c410882507620ecc1d482a5053a324ca7690ab22863a7c84391e71d62548c562912b1ece38aca8b9343216e36dc55b8abf227a44dc71495211d563e1c44e8811004a406491e8f4d266e4a6a755cab7102e15dc2a185b524c63814528913f27de3aac6108409228936de0278121033a3ebc0c092e6a33b1cd4411804f2abe394cad884d127b956be41692d11ca6206497692cea3774b448d084d71ea2394ca9e8823009e3eba94dd54d20594b4696881f525354b4640d882d0ee2324caaf95ad102a394c974882119423b04412865b25a246ec417908f084a42acad787350fb646746db90e11ef64f7a6dbc81b10464a645d5882f18ea224c2128a67104a394caaf881525d2208432d8b2f0ada2adc3b88db71f36205cac5926115a22df451c95b110322bdc0ba81792b6656ac048808d2a1e29144c793311d32270475093f71456290452f90af2a362b0c8958f671c56545ca8e8f6d2a322b1c7b48f6322423dcc88e8e272a2a332c6188f7b054a0a74375958129da450c74f908723ce3ac4a918abf227a44dc7149521229e4d1c72692e7266a34dc91191d5227e032c93655b3817604f47af519d9e2639baad7d1bb105e10944128e532abe205497488210cb636dcad7849909ae1344a819410ab5f206cad79021105a394caaf881525d22084412865b21ea1dc48dd882f11263e6cad688172b1627048ce8f5122e64dfc78990892096482c8c382a52ada37fc69b80cb0182464c1b3836502f220c28cecb2f0ada2adc51c88152b5a205c930950f148a54749688a671eda54645638f6915a23d8c8908f731ca6557c9748b7d131e4cc474c8ea127ee28ac5208a5f215e546c561912b223a389ca8a8ccb103656bc81091bb105e10946188c75105a1dc46498ca11d82423c8558893104a208432d877b1b6e15a47cd90491fc63c4c76290892096434c276920b230e369c6fa870b1ef60a9470286eb2b0253b470a8dcd228647b474f85b30b56550c8438af714b247f47b38eb1217238aca918ac122764804a8b9137225e4d0c714952116e638c47128b87227e46c45d1929d173e049475f94252a22544c8948c3724ce30cc859951f274a44e488293d325fa467401281391e9956be7898e6ea7034e0489f51bb903656b440b8815105a209472991bb0e6a208c94c95af061a0c2c8708faeab5f206c412873510464a64729955f102a4ba4410958d2b5e172440c95b19f5e0b8c1678fd72b0a4b6aad7cf131cdd46ee4128e532abe205497488210cb620b487a91bb061a0c2c8708faea377394caaf881525d22084ac68f1323754b464128e532abe205497488210cb6206c41687711f3656b429b87371f2639bc84484d12042482c8dd882f1126461c152816b1f5e3f5c9bf92d0a3db177474391ed0bbd46ee7378e532abe4ba4410882d1a0241243f88ff29a033d443578faf009e208aad6d29b03ea394caaf881525d2208441688251e26524c7628e6f09a2173c2e2882f10321094449865b2b5a05d40bc887125da56a481f91a10192033405f80c52b0a)) (q (ReplayFast.packedGroup 6 0x20647fc8a39102a4984a878a4514ba42bca8d955f2662263c9c893f7145629044108429083e20bcac689c124aa450c74f908723ce3ac4a918ac523fa42e456091251ece38aca8b913d226e38a4a908b7327863db4a8c8ac91ec63dbc713951526863a947b28f7316fa332c95e8c3118ea2244412865b1d82394cab48ff321a61cfc3a187ff0e221c3c64992091c0a360c8ce802510224bf424d91111b8e44bca058e3121ea4a5a6b4c8250a6e208432d8d6910561c448694d6990422094ad685370cb635a48dd882f2b1a499caaf88151ca610ac44895691fe6434c73791c30e7e1d0c3a487110e1e15742c9945f09da13dc9058e05102e406c411958f233a525c9dd93ad10223d4497c8d9f272d563e4108f7b054a563cabd9097103214642955267904a14dc41095ad0cb646ec41785cf0b92205c568926727d3196c41587110cfe1dbc3fd91aaa4cf56b440c881524c2557c9988821104a196c6b491bb105e563451c8e5308562244ab48ff321a62cbc3ff87112412360c8ce80251022126c6e3816b2815371e410865b21a61c447f987ff2b1a270495e8c3116fa557c4c7945f292a4d4c37285650cee3ed473a8f251b8e2eac6518b952a5a499a8ced4511b01360e7bd82a51dc6517cabd5451a8a202d26c0c81510e23d328ddc41f237535a621491bba1a61c44415529799463abaad6c8252abe2054729882d2b5a041c082810310364a5c2ce85931056205c8dd802d055a02d404c808d1ad21cd4411929925ce33da6b4d2972abe56b4083881b0b3a20ac8dd82ad1ca6205401680b50b26205c2b18103020a4684a9e8f511046013c67bc823012a20ac40a833b055a00b40ba88711e9a06bc8c38db5255a33dc0fc837304b23f746b4902c9b6b0d5c1a9902c9ad308e441851bbab5a041ca2f91bb1e26470a8ddd55f2b5a041c40d8825105a46ec084873510464a645d58b7d1042205494b8593102e49849988ad10b3a324c41585630aca30c45978103020a517c6508ec1131e28e4810817510e231d46b4903f1b6a135c4e08d8101520094010813d10224c5c7bc8f5f0936224ca69952d1d5d3606aaf95ad020e2cbc94b8565156e28e440a881b0b26205c930950f148a5474412882d23761cdc5338f6d2a322b1c7b48ad11ec644847b98b7d131e4cc474c856328be042408281030b3a20ac410873510464a64810817510e235a481f84d713823a849fb8a2b1482297c857951b158644ac88e8e272a2a332c3518db51ea231d45d5872f26e2196c6498553186232847608e531b023c94a698fb527a61b947398b751b7a20bc8478b8b112642ac85b8d8315ee3d9c715951716e22e1c5d19131233a3c7c3ab8f4d18da04d489f931727d146764109165233a46326c1c82310563ca48b681732b0a03340a580b5262a33448c34d819472205440b92612a1e2914a8e8a671eda54645638f6915a23d8c8908f732abe263c9988e991d424fdc5158a4114be42bca8d8ac32256447471395151996208c94c8bab1ca6126c6c08d83102245a44d39127041608348568e3726763acc8888f232a462afc89e911f226a38ac71495172a424d0c5b98b87174644c4a88934721ca3ca499c902d06623d329a3cb731756208c40b882f211e224cac090ab2a9a38c492694df01324d1a6b4c73510464dc4aaf8e531fc61f5c9a9903d0fe637347bd8fb5105e384c24d88931022009405a9169012a02646b4820b25ce08fc6ff933523aa464c6699364a37756b4083881b252e158c0848b2f02060414a2f8ca1105a3b948d0953d1046013c8dd8dc91e26470a6b9ce991d424fdc5158a4114b2479c52890870b723a7c4d391429b93159455b8a39102a164c40b92612a1e2914a8e955f131e4cc474c84d713823a849fb8a2b1482297c75b9519158e3da45688f6322423dcc5be8a67215e546c561912b223a389ca8a8ccb175636d47a88dc91fc62094410865b0b3a324c415855d18623b0472990210bc655a463a90d31fe61c2c38787f11bea3814417908f1c2a224c8558d730b6616bcaa18af7134e29647b391431d6238ac74f95232a2e421c55f934323fa44f485b90b9226e4804714912f2a422dcc7128b8717062e8c5cf94252262544ca8891131e4a534c9e98e31225244e461b93a52ab535ce3f8882f1bea369c40b882b102a20648f68e871ae635dc6bd8d950f9a45b477186e523de47d406491871f6a188430f91dd0ea24ddc1b290f9004a40346a751bb904a56b4083881b02124a5c2b1953d1046013c8d084d71ea220b47728fe31042196c2c988170b3a20ac2ae8103020a517c40a8e530a6e55a48e191bb286620440918f4d1cda45a40b6815f025e08347f9916d205a1fc4666882f201a43e48e9c22f23a550ce81091a11dca37244168fe31042126ca198fb51bfa1b942958dbd087e10f48b351bba04246847728dc9105a3f8c410802523762044295849b1bfb37f42d58da31f6a1b9473995b19b2a47b28ddc82127760094408849b087e50cc7da91671b7a1b9294bd5ad020e49bc40d5267992620ac7608c751d5e224c40091871e3e4712968c7d30fe64d4a720c82d0d463902ad6c82d2b5a20ac412881525a21cd441192670b3a05dc40d5267809e20b441587712abe394ca788821005a499c02792971a4e3ebc9798cdd25cd4346868882aa4cf394c24f8f8326f9) (ReplayFast.packedGroup 6 0x464a6b4c81903ce3efc92580cd25a5360e87392c4a7d353b48a15163a55e52e2ad6c8951e554926408802d277652c49248820aa7354e48435111a222517cad691630856206c9f4841f105e172440c85cf102e10a444888152abe360c4128e531ad2208c173804f272220440128123242645a4410820b2b1a400c0669585275d4e4641295ad1b06458c21584291122107c41793e91036173c40b85c910324444a2f8d691046013c1738bab14722054930955f2662263c9c893f7145629047fc8a59020604145978af915a2543c522951d14be3adca8c94cf2a362b247b18f6f1c4e54547528f711ee649548a192bd204230c463a93711d82394c24f849b094a27048018efb1d3e0324ac2908723fa3acca918ac522563d9c715951716ee38d46798c931e2652542b28ab7157e44f489b8e292a4239cc3f08ca31e563abc0e494ad172a2e4c1189007201a0e84ace8d809ce720543739353234a2084016919c99e710ac40d859d27b935a640d88152abe4dc4729873b116e35a44088025008e048c29c81731cda370c6798151262a46747bd95850dc63eec26b916c9ad32054729849b094a3bec6b48e73265a3b8c4108e75005a0cec33c919ca22356b48b1842b10364fa420f882f0b92173c568881708522054aaf8d831d82209472992e91042563451c881524c24cc44c7881927224fdc5158a4124aa450c4e08e9f210e479c2158b2f15f2543c522951d14be3adca8c8ea5299e546c5648f711ee63d8c7b78e272a2a4ba45be8ccb104210a420f882f257a30c463a88911ff2406c8fe88231d661cd439d91112a46328c5338c93158a3abc8958f671c56545c9a194e919b22ada8b1c82b22c6517c0838f131b85482ea9d8abe9b87206c2ce8ec4aafb55f48975163ab5a209440a916302ee20440918e532abe009402391691056206c2ce85391d8a13447d78fd705a2343a8b1c81502ee458a66cc1211e41458e40d8d83104a394cad6849f2036208c45b87290e6a4fa49b88815093e2274aaf8e5322c633641ed92192b0e45d28b1c82b1ca63b5441184a50936208438885fd235643b48b1918d016210f46e1920b1c013366810882b0b3a00b405882a319b2171440b95a11c360b44a3d8f2b1f6e434276bc81b0b3a39ba9f4d3e928be041c78991c2a7d356b46c18ec1104a557c40a8e5327d210ac214841f25d231d441788212b1a406c4118735194644446498eaf1dae20440238faf1fae0b44ac14ed79ca620bcaaf881525d22084ac6901b10461cd432d8c3126e2126c25285fd1df63b5c37593b71cea559476e8f11208a370c3ab918c9daf20bc24d8e532036208c39a8ba913824af4aaf881525d22df44108b2f10364dc44c78a391ef63ed405b8e1b24523c4c73785650aa6164c40b8ad1266249848a7952d05ca1f0cab29175039e3b5a888d2e91042196c1d98ed50e2251fa9f4c81527d205dc40d53e99056209440a859d0a7205dc737520b904639d41868dcaa12b25dc4bc809d2129360e6c1881502ee206a6c1cf131b054f267eb8faf05a2561a6c1ce532abe56b46c193c924162054974882b0b3a07d4737520b902a00b4905859d0b2620ac40b8891055a0cec8ce53c99b0656b441288151ca64f2441593e90cae208c173804f22223ebc24f88110246484a664d5a1102d44462ce926ea7d34f244158d832b5a4fa4888849f19914e0e9c190e8999320acaaf8815005a394c8378d2701623b541518cc90b9e172440b957b10313326aaf8e53102a00b405882a3204220bc44a8cd90b8a205c7898815005a02ec869904b1e3e33246c04cd99a4e206487490e72709332641795a1035e02441688faf19920104806836528ed444641285391022360c0238e532abe2054016812322d2080ca7d95ad0b3a4084412911109a23ebc7eb83db05a23364ad08dff1e7e205c05c85cf282a34c4417919321a6412c3a087470e1a4db487c5111a7ba20529f4d3c91056167493753c9aabe20546c1802d2b5a394c20f92e911220ab419d882f0b9e205c8ce859d24dd4d161e593449b0756b441288211b06206c9e4842b10561c4478990d29b072084412865b1b0620ac388853921a5482ea2f8107238d360e7898d829ad3196c9968e730cee39d26c1c8212b5a10a420f882f2b1a270495e8c3108562cbc63a8891102a557c412865b1b0635a45338b7d1d82263c51c8e532ad2434c8258e6f23861c44385870f0e921d2c2b2855d0b26517c27684f71926482c9198ab7102e2b4480d8f69266249844118ba91d32543c7508a4527ee54745158f6d1482546452f8ac7215e3d8ca8d912115863dcc895911d1c4e545466593e92a8629647589523157e44f488f8e2b2a2e4d0c85b911115ee44dc714952116e62e1c5d18f01277600944088d9f0bfa45e472484631f5e53bc1f792969e03270441792bd1042196c05880bb054a3c048a782d123763eba888d50f148a54747b69519158e3d8c4e08e991d424fdc5158a4114be42bca8d8ac322564474713951520362ea4411882f257a196c92a940b2286392487a80471d3e328c40890871d5e367c2fe952b22f2115c93253e9938220bc95e88210cb6206457c92551ff2502c8ddd0f5008e328cad28eae9b072084ad688251b063c4c32d91bb27d220ba6c1cd692b5a107c41785cf0b92205c5688f132b5a10ac5978af914ce))) (q (q (ReplayFast.packedGroup 6 0x208292cd1fb1d32269c4d280d124b14fde76d90f2aa3713c48e15179a8be45e2a8ccf0723295456317904caa27517c2788cd30161553eaa78818aa234b749ad4f6d8162349c8ba8d11206950a6a148e6e9d6f50d44105381a70242aa75dc021016135ee40d945f1af6525274dd1171d363aea8f2c22f22e1481e90391e4aa3f4cd47098f14a21b3d443578ee110454b5e7eb92d71f5d4dee9bd8810a25b3e6c78f879f2309348669080b69d1f44a488b943fa87e3a3a8bcc4f122f13ae675c912ca26744cc8864e8f9d1e4432883ce8f220d3aee75d951eaa3b547475b53c3a7863db2843d51d1ed938ee71d8a469d4f38ec522550faa1e291274fce9f1d4d419e83390869d7f3afca884ebd9d7a544a716ce2d2a293ade75b95189edb3db4a8c4eb59d6a546a857d0af2a353a8e75193f69d63204ca159174a5f34be44094d018d663402960d2c1102535a66b48816ab5356a44095179a2f2204a72fc4f11cbd55beab7882c9bc7378c4125595ab2a205aa5acd45296951ce3419472a7334e6441255c3ab862092749ce931035530e15594c2a28b119c8a2552faa5e204aa99d5331055538e7cd94e2a967159ca594f0b89323c2a8d6d1ad105540ce819882ca1034dc48404f179f363c5a858d0b1102d47468e88818a37746ec40d4f459e8a20b2ab2d5651059532e39794caa0bf417c416539ba73620aaa25d44b105d52ae7cd94aaa4f701d493d501ba036204a93bc4a524ed39ee7cd8e7a9d432be440c925523f63a849fb8a2b148229647589523157e44f489b8e292a42543c522951d14ba3adca8c8ac71ec63dbc7139515215e546c561912b1ece38aca8b8b7717163da47b28f7319963942ae1c70d0e62434a85ad4b1205a3ceaa29c82d0d72514aac7ce6f292a3a4c810958e9d27171473753eb95f24f0c7b69519158e206492a91fb1d424fdc71d8a2b148e2974857951b1586448c7b78e272a2a290452c8eb12a462afc8928f671c56545c5bb8b8b227a44dc714952116e62e1c5d193eb1ed23dc47b98ccb216e53a4749932729a554264108b7f261a5422acbca39102a4a7478095969c8b367c8bd53419472543c522951d1eda54645638a2b1482297c857951b1586448c52c8eb12a462afc892911d1c4e545440a91431d3e4d0488f8e2b2a2e2ddc5c58f6922423dcc66591371c8a38a498695211bfe2dcc7188e1b2169552655f9548ab832e2c9a18b7e9d673acca914f75a5e63dd47d75091aad22052918cefb24614fee9fd9090a6ef517c08391c0a5c74b8c14d9376a16b44bc70093272169411636a9044a26344c4a8855bf9c4e5452adec33b230d56ee7b38e2b2a2e479c7589523157e44f489b8e292a422dcc7b48f651ee62ddc71a952b29be44fc8978c6d18d648043a390b92a8647f2aa4d13d2a914b2e5c192caab7320947f9865b22b94c9e9938810a8d7209432d946aab6f45cc6d1535b902e40b49ad8e02ab6b03347d5526d9fc6473aaa3cfe321d1482e52c920b2a914dbe4d2936f2a8d42fe85f8810a61f026498752239e4a371a69bc8110092484a997c8210cb64d2aa06d2c5005a5684033940c9c2301d48a752c78cf64b1a85bd0b71c224cbc5d0500790462eac80355ab819a473aad9c30d18614516724846d22b6208a94dc02d00e240646c14eab90c251426dbd5a110414b166828d0700ea4b12955d2ab102156be96c8e0112ee12c44bc5537a50a3c728b9c8250cb61c3c8694fa58d5e195c9a54da3904a3e747f94dfd8fe2412a8e9d1d32059353e2e78d4f102d50ce40d84f50b363e4a9fac5c9103240e4810881707320ddc1ba92811f924fd481683d721d53cce40d85931e65353e1c6813725014dde04e80b89ca353a4a5692291ca14776412865b21a147d68108dff243243a2aa6c811102a0094aa64d7b915a470aaa6cf4d026e208c40a881100e200940248f771e9a45a4677820b041a5604aa68e029aef14343b8856eaab739249e4529da53a385493152c78d564b1a889c4f10d66372623384e29ceb39d4410554990322bdcaa191372a91482e905913c99a70ab4ac295a9104149969e18f6d2a322b1c7b48f6322423dcca8791fb1d424fdc5158a4714ba42bca8d8ac322563d9c715951716ee38d45208a591d62548c55f913d226e38a4a908b73295a2e34718912f240242e48fe90871d3e450c4bb8979095a12bc9325579a28655e28eacfe307ba3b92933cd0324cd4d1e8b79282a3a303240a791d0a12f2adca95504f90563804942904ea9873dec15694c30dd54e5e99190d2aa5f040ca9755779d3e55da97cc82d1a0246829f5d1311d7e4cbc5ce53a58f7e40faa12cb6729893a4ea8891051d262e145cf9425274a544ca8f93eaa6f7009c9bd4d339a6634f48ba54618d5e51829c5d38b102d563e40b92f31f5e4dfc97382e3059e499e14e92daa9a34dbca6853e9a10e4c349f48e9e9b8f1edc3f54d0d9e3e52c468651bb9cde22948e1529790462eac98b94aca2f31cd48798823038a4bca780ca23254e28829b6d585230d55ee1e990e8a1a31c2c77f547b9d424fda66ccf13299d39d632d91532b3b37a48b2d18d112e4592803d2af29593abe99b8e1729a539ce5c18f6099e7457c81c941ca99f517c8e1553d905a1cd4a9e54c9904a1c44a6453af84064cd48c9543590461cf4a1a558da04207c48e053919f16) (ReplayFast.packedGroup 6 0x1c9c879882321b6056c98f8709244e13c47d592e70f6255c480155eb80e6394c03888110b3a1dc42b7850b282e20828afcdf521b5505e2ce87710e221ec47899416a9931c4441092e910294556af791550cfe20849748814a2ab16743b895ef22aa53242b785751b2e457c41092e91029457e2ce8f130ee21c443d894178e22505c3979172a82f196c78d54c9abde5324a0b8820a9930ab470390c0a82f3c4c38894171e265324411859d0ee21c443d895ef22aa524c397939d1dae457c7c395eb0cb650ec9168f1aa2bf3bd42bd915f0b02399c40a813d1d2e0ebc058543ba18e196c16793df2b52560c40a51559e2657bc8aa943b104145569748814a87757bc2ce87710e2253243d88823273a013c77a859d0ee23b5c76284d12b1e4bcc7d7901b103203147a882e3207e3484a1d55efabde455440a55efabde20544158f1302ee50e29e0d093103157beaf78824abf33f8c3d987bd0f7620bc40c95f9212635a2af7c82b0b3a57bc729877100e615bc0388811102a15d49e08ee91042144c6cb8f872be61c2486d882b0b3a1dc4789949302ee4f740bc81751dae3d0ca47882326163b0c36f86d9209637d43f5530b805a3bd42c08817281a3cec9858fd4a91f195ca478e279bea412a985c04f059e36d48bb930b246654d2af9c8151056167473195f19e264f7436f90d29dd320ac2ce94f0a78357bc412882b0b3a394c3b880730ade01c440888150a2615d46cb87271e72436c384882b0b3a3c4c9ee86df245d57beaf7881522ab05dc40d55efabde455440a55e9a34257a43f551559056167427a93dcabdf57bc7bd9155102a00b405854f7aba64e0aaf7d5ef29ee455440a8f13105605dc41293c11dd23c4c76b859d29261dc49768f430fd641dc7d78edd2be13ba678981771dae16749ee94930ee23ba47f195f2a78320ac76b859d0ee23c747a893c123421fac17382d1285250ec7a188232b42389c4178657102e206437590550602502aaf7d1552bde3dec8368814abdf20ac2ce87711e3a398ca7b91552bde20942ce94931e261dc440a94af02424f740ce8d0d09e24bb46708817234234cc92390a2a9ef53dc40a4d7f8d821afc76481e7105d3746ae980b8a9ef53dc4158f83104953dea7b8dd122aa2094016882b0b3a1dc439a872710460b3c6bf95a1102e14f4aff8f7b1e7153de8aa882b2bde41b49ce81210546067467094f71f062092a7bc2d129ee20926e8c82b0ee21674a788824a2ab208441587710b3a53c441255e99dba100a837cf13282d57beaf7881b02ee2052af7c8152bde20ac2ce84f527b957be40a95ef104241bcaf45055808e20447248823105616743b887eb20aa45546e88dfb0c12181c83c95f90a7a440473255e9abd220526bfc5751afe15daaf4d5e9104954de415853f2bf254daaf4d5e9105657bc41087712c0257ec97691a10fd642fc40c859d02ee57247be88231a22481c14d865727be4a0a7bec82b0ee24bb42ce8f7d2c095726ae4901aa17f0fcc415859d0ee21ef43df8f0b250a42fc4124f0b9e164d5a85fc82b0b3a1dc479c85430aea15dc83b889d217e4f7a7bec82b287213d47be86830ec61b8ab02c02d0161332601680b0ac0320acb0088251f0705dc7c1560190561674b0092071cc657bc4108cc9103220940bb96038b3a1cd43af88231e860b3c97980c51e7d33260bb8cc8ac0320ac2ce95ef2bff4bac27a93dca5d7208401680b09f0716743b895eb0e6a3e0c9754cc9abde2084412882b0e6a208c1678f131c4f389ca1c8cc8abdf57bc0bb8814abfb14ec2ba55fb9ea20fd48d055f98f1657de29f8e00abdf57bc40d55f5808e204472492ed254957ce8d08ee909aa41dc7d795f18b4a056ca2d55ef90561dc42ce94f1104957b6799882eabd320ac7db81990ee24bb48d0939d2bd22094af5c81b0b3a43cc789815b1e863ebaaf4cd1710563edc3b8939d103657a4410882529ef206c2ce87712a7a208c78982cf1b863d0c70394f6abd320ac2ce94f110493b9e1b7882d0f6e3b9a854c2db10461cd4854525390424d0c85b8b7d16e652b45c39253174653baa24d4491055391e78f833b1c8d579e7c59190a7ef422419893f6a5e320641c6838f1db64bc2af2c3551e8d578e2668eb0abc344fc855908e9d835584417550baa163b02847d08f1d81577e9e390e2abbb1edc2e48f10abb70b6c02780fc9e0b208c35c8f04a3e347c43ca5379a2da07140b952b7a56e4de479755d994ba5472aebca2b1c75348669994151a4237fa95bc2d107863cba992c8110e764c927f3cfe7104951761a8945ca5f74bec39d8822a0fb3ebc7eb82d105ca41f2a3cd47910554fa63f08f46a20f1ef48ff4e91aa1e2974a8e8ac71ec63dbcadf8eb5158644ac7b3954516ee2e2c5d091311ed23dc47b98ccb1d2252b48839531186e44dc894913d22322afc5ce8eb3170e47f49f48b70a7f325dc4bc93f9256d57563de87eaaba734ac6989436aba329442908a4eab9f4dc439b8f46ab9b46d436a904aab971b6c86954a5a29e4d74a5255c99e263d0aae3c35124813d761688f5cab8b0f041e194b89ca3486c90c94b8a493009492455179ec246c671291b09c5707ac7bc4e278b2e3a4aa90c40d081e4a82714cd65269943e687c8ff29ceb20843858e74a7474e8cab451bfa73e46faa91d03d10413bbe9cd91851dde)) (q (ReplayFast.packedGroup 6 0x5614983953f07a6413440b8df71f82436c2bc53039e3e386c87a903d282e1df42c985eb0bca205ca9f882f263256e6375904b2b721fbc168930320053c2e8638eef2bde2084a55906ea18f3bbcaf78821199e01c44088815299601d40398e5322aa431c6848f0b1e3e1c2c7738f5119fe0aac05794170d5e43d47689311206a032c0608d411a8634f440c8d3b19fa205c2c995fc99fb208c6c08db522e220640bc8871201a05cc67e927d28961edc8de4cff80e201cc03a8e5329c2164c2ba853b0a7e4c1440c54e1abde46dca208811102e3d4468486b321ea4b1c7689311206a463669e88191a764632773cd0900e22044a65807500e6394c3f591a105a257c4155941721ea400c81a88190f7a515aaf8c7eb1fc6468472991b71f8a0dacaf888170b2615d429d8541292643a2af8cfe32a6620bc3db87b310324bc486d9462a5e73c4c86955eba896205a8c6c8191f8a54cc77a882f256a15148724f0b9dde41bc4104cdda39e21d48ca50c7abde333c0398e5322aa3eac70c829d218e337478f8fc5071e3c9440b853f0b2615d266eceef20de2082863d5ef199e3eac14e8e191dde20840388811299601cc72991550fd641bc78f870b1f8a0e1c41787b31fbb1ed4afb4eef9042196c667807300e2204477787db2b3a3f747684eefabde45546678eef05562084729807300ce01d40388811218e1cd4411804f0e4e2054a658cdd2b3a3e6c3be87d12956513c8db9165028a335c7858ce51e2b13c43764ce59a12386c80193072622350c69e88191a763392785c6d727b956763938e532b3a208266ed5ef22aa333c77782ab1042394c039806700ea01c440890c70e6a208c02788150b26205ca3c8fab1fba337480153e19032518c9784cdd9c36164c40b87271042532caf784f10dda33748b28f1f0e1652aca9992c71f9a4f8266ec7351046013c3939371102a532c6de8cdd1e1657dc7cd944f236e354419b8871267157de9638fcd1c013c2e6f48f1323b93f3686d8e050a9215c266ecdbd103233743be87d10aaa513c74e8cc71ead33769638cdca2cb45944104cdd9e2633727eecccf2bde45544108071102220542c9881728f23eac77782ab1ca601cc0338075218e1cd4411804f26e240d40658d4110323f748b893f31f9a3c7c3ab90852a663bd47d34fcd84be096c1558fcd281205d484e4eef8e4e2084038881100e6394c7778f0b0fb656762b790db0e163c4cace8efe9e173bbc39a8823009e2084729807300ce01d40388811218e505c80188150dd63c2c68494792bee205c3ee8575258e14fc29d8f151df62064a4994cc9e171cd4411804f0e4e4dc441080711022532c03a80731ca63eac81a942b1c3635046a18d3d10323f7469d93f31e16463438590db1c0a150c2bc4f0b903236f4785877d0fa23392785d2c71e163802777c7351046013c4108e5300e6019c03a80711022431ca0b90030e4e4dc440a94cb0b26205ca3c8fab206a50ac70d8d411a8634f440c8fdd27e63bbc3eb86ab1a763d5c6728543231a1c2c7024ce590323d5c84c8543298353047004eef9032208481e86eb0bd6179477787d10aaa3d5a777c7271042532c9638cdd231a1c2ca2bd0db28ae381266ec7271b7a380480290db1bd24772863c735104620547a8865b05b60b9c16792e70dd657de14e8e1928f2205c2c995f71f36513ca03814519ad57de81f8575258e3734afb5479853a02641c780b3028a3f12667c821102a57bc8aa8f1302ee333c7cd877d28f2431ca0b92ed0cb656a466e90f52ad23bbc7d791b71dea34e4152958528ce37fc40c813d015a384c6728cc71cde57ac95a4cdd8efa21c439a90f30fa2208c0ad8cdd1f5d431e1559419028a02c266ec2db0cb60b3c17192e70dd6519c81a942b1c263374672813d21163bec9dc882e999f21c4af79155199e431c97982ab282e196c87a8faea5e7333c0bb8f130162525c32d814510224dac9e888170b264f74749881925e63c1487a8faea5e7013c9798faf1fc213548d053d1816205148db94411f8a4dac837870b0e1e525c408865b016e3c4c7f9953327a20e340d3882f0e7e48cc86d95f11dce43d47d74ee7a1c23b9c2b855f18a862064874945b06e63b6a773c37506ee3b9c97850c79e263fcc8aa95ef1ea2431cafd865b23421faca0b947921a60fdc1728df521ea56a48b98eef281650ac38581731032381493e8cc70a864722667c87102ea05e40bb93710e6a43cc411815b25e6333caf88faf282e0aac75d80b719ce5384418917119fe0c52a0bc65b27bd57c67898f5105ce0b3c1719467028a04f49b592e7206a337467288191ebe4b3c737882f2bd7164c9dc52f3a5e6576c32d93dea2ab57bc3b8859d22aa394c03980710ade20447c385130a162054af587a30cfe3c4ca49817727ba3b5caf88f131ef601d4033873521e6208c0ad931f0dbe13c47d592e7260e3bfc8018d431032331c7e755ebabde45540398e5300e2204440a859d0ee215bc28585130aea01d403395eb055a0cec0168f13292605dc9ee94171dae489c831870921b6336c278948f1046013c98f90031f564c1c69e8d43103234ee663941299b73d44afd91a1077e0b4466b50638f62418c77a87fb0b023e2c7e78cdb1a76472a913c0731ca601c4408859d0ee215bc7c388151e2605dc76b850b282e4f7415680670e6a) (q (ReplayFast.packedGroup 6 0x1cdc9d18593102e166c2ce95632b12394c033807100ea01cc4089423236e3f14a9994412bf63bd41c7882f1f564f848c68821005a02cc0d381ad21d24014aee86c3244546367e2838f258e50d4027931122ee4c1c8c653e1a882396c359836b1b8e4f82a11d5891ca6558c6c480730ae201c4408807500ce1cdc29b92071fe20ab414e8e7510423eaca1a94cb282e0b3c027931122ee4c1c69e8d43103234ec7878543284646f2ac4d5631b12205439b93a30b36167497488212b1243648db88112bf650d40278faf25ea4bb487084f11b9156266c488150b364ba44109563240e3fc4a0b8d39102250d473e9588aac7362440a87372746164c40b859b0b3a3e6c2aa91552a7e50649049207054a0ab44178821282e34e44089435009e3dd47d58067059e3c2e983931121c9362629b9495102a3624785956321b24b3440892e9104250d40278e7d1f5e4bd487091129cfb3d441739014aac705dcab14d89902a3c2c6c482ab055a3dec9668821282e208469c8811286a4bb480d90149b1305dcab14d939b262064849857f1b12177473e91eb0bbd3c2e78588149a73011c0388fd71f5e34e4ac14f0b82ee205429b8f0b23c2205c7ac882f0e6e55a4a9f4f0b9e161cdc29b90c710294f2eaf88fab279557c6165936b819a45da785c537292a206439b82ab054a0ab47bd829d2b0a3c2c410506f8e6e0ab4410868105560a9414e95851e17505cad4865b00ce01c487a9307286a2042863d56922a957be84494189fa720ac3b88fd310423dec9668f391a6e441c411502fa05e205a6f2c8191f3615548c38893198e20bc3db8de4a2ab3e6c3b891b699cb205467291552bde431c785906e99cb208432d8ce51dde3c7c9794eef99ca57bc4108eef1ef6196c9b580711022532c0398e5322aa46dc7e28f9b288257c42c98f990aea365c29f85410a7653841c3882f0cf6564677d85cf1f3a5642a70c075292643a2af8d5ef1dde3dec410865b26d6394c0398071102245548db8f9b1f8a339403a8817071e57c4a708faaabe33f141c791b71f3657c438592f299cb339451c947899cb57bc4108eef1ef6196c9b5807110222054672814501660cdc1988f1f0e6a208c027872726e201d40398e5322aa164ca278ef519ae06cc7c28f171e263bfa7c2ce1b1f693c5e29f84ab0af2468c6f590daa89f4374a278f170aea4ce47c254799dde3dec410865b26d601cc55b8a6700e22044a6588152bde339419b933b27862b1c0a280b31e3e1cd45d588231ed201d40338e5316fa4554649898f102e2b44998926128f2496404d914f1ec6393ca8794ed1c364abc8908ea314ba28ac8578a4115862964895953b223a2afc88d913d223e38b4665943129c61f749e28ef5035a069c650882f295605dca858f9d165e385497e9545262a419ca94953126663ed43698549086a57748cd914b103150c655b8a671022532caf783372676498492c8e4f1d4628ac5208a592a762afc89e8735104653b478f8bab0e4e196ca188f131dfd50c69578e1b2bde31d419b8811299650c441787431f9a3ed2a18cab714ce2044a65933b27862b1c7b48f6322424984a878a5d215e2b0c895911d2236447c7168ccb1c3657bc0bb929d266e2cbc33b8fb52a8a57dc993934327de1d0c3a3906717422dc4847943123fa54a48988b8715ee42e4a988b9d24022db488c912f170644a489c92051ec2480c88b913f21663ae48818c39186a4fea672d5ef10423bbc7bd865b26d6205403a80731ca645548db8fc51f36339440b85930aea150429d8f1302ee524c40c8f33105e0e1cabd4ce59dde20847bd865b26d6394c03980711022532c39395ef102a45548db8f9b1b4251e4a998fab105e3394a554da19022187c310870b1c0a436c2b88da11c8552ae7898efe99cb386c40887431f9a3ed29b5c8211dde3dec8aa95ef26d63c7c387861f0c421c2c40a949719ca52ac8db88112bf64f4440b859322be3c14afa8faea2bf20440278faf1e264f7487084d309aa3fcc835915f0fd54f467bd8815236e57ec9e8536b90423bbc7bd8815292e2044a6592f319cb339478988170b2645547778f7b016205148db87351046013c9b58e9310324b5c27893dc9d27205c2c981771d2533968aa8eef1ef602c40a28fc51dea1cd4411804f26d646dc9b8802b016e54cc046882f25ce03f497a908b103243942a18f9d1f4d422e411804f019a05d46684eefa2aa57bc777908b102a431e86386571045422eaf78eef22aa3c2c8378814aaf755ec7d5506f855a4ba4a50833b005a41b486c90c71ca646dc059881110463e6c667856f1e264bcc825948f1bc2436a785d5ef22aa1cd44118815218f0ab402792e929424b1419d802d00ce335c0598d09199e3c4c0bb93dd1cde13c466393071031333e2c98d81035e205a777c8210cb63bbcaf78821199e01c4408807500ce431c7cd877d1e163d443e9906f05560a74a0b8fab21ea3b4498890351a8634f440c908b1a76205c84c8ce51e3e52eca9f92b499cb2084a65916519ca4712837d0c71dde57bc41094ab20dd33966848f510d661abc87a8ed12622208c81a8d431a7a3394845873f0e8257aa785d0c71dde57bc4108ccf00e2204440a807500ce01cc7298f0b05560a74a0b86eb1f5643d49798f1f0e1644b4981829d1e2605dca498e6f2096331c3ff8819105e) (ReplayFast.packedGroup 6 0x2eac41181091862263c998925522862054930916b14723a647518a2b14823fe456895110312380c96e952d2a1554465d5882315f22b4440a92611472543caec8a5d14b23ad45648f631ede56fc7528f65223647f47598ac522563d9caa28b771c6a2b446d1950b1c2a5444850539fa22247542b8815f28b5550640a859b1aee3624888873701624ba49768d392a81405e40a859b1aee362488887370a6e546c8e1945f2a264ba49768d3919a655069dd93ad1042204405b9221013202349738faea17b3b44a388fbe9aef362488887370a6e01c403988111aee42f440b954109e21acc233852b09c616e42d4905f0856546a85ec593217955066bb807510c2362439b9541084e10ac41792bf202e4c042e487b70ef63b449cf8e3d272646f484c93131d1555066bb954100e22044039807500ce21846c491110e6e14dc85492590b92331c417841f1d6e3e6c8df87710af23e4c2d292712092029c36d9396a37f1dec7cd8cc70e6e14dc2ce85e5102a4e8c2aa9209230e481c1569461104239d4411903d1e1e013c98387d3237e3b4275bcee50b4a15c292cc5371b12444403990a900e2204403387371cde3b5c40a93a3213220bc449841f24b23d4480a8f9b2412461c97382ad1d6d496629b8ed7192636248888073215239bc84c908f105e107c65090ab18ea01d40339337112628e44e09433131e4964a3d881524c228ac52087372746470c5688b2f266235dcaa08c3100e22044430926d01be4e4c57b90f10ae246849f885430db644fc8258c6b24c6101c1af8e1d205a39a2878c7371f361dec2aa9209230e4c4490382ad239239d478753f180e62adc9f8950f2bb22b1c7b18a5d14b23ad4561912b223a56fc7b491211ee63d9caa28b771c6a01c440887371dca15c478c91a1200a16dc3de854310462eac36d8f25134e412c8698e19228637847d5916b1c0a4abc8788b7f214142666bb8d890e6e42647a883ef260142666bb87b70e6e20549d18071102201d44308d890a6e49b406f939321324ac46e38893083e461c7cd92bea5631cdc90382ad053a208473a931129964ac26e3c737102a4e8c6e3877b1bc9371e3db8ee51b8e224435591871dea4ad29c9d0350386072c9874d7780e220446c487370a6e20646bb881727261acc23380e3284251c466e559190ea473aa38c3dd28e135de038881100e621846c491110b264b342bc8d770ef61df429e853f1f32109cac8882eab473e74ad14f999032362488885931f321cdc29b8f3320de20bc44988152746461a9c9c81900e2204403980671b12444439b8537272620bc0f3841f084e42a4aa38f5101c2454480a90491f363f8c8e7942108da205441193a324124b9a854c5931cde160c2bc5393903221849c9906f21514e4e0fa8d889c7b3624213807322221cdc29b8593259a15e42fc877b0b0a14f47ce95cca153362439b85371e6642a481095471ea20fbc07090491fc6057c8e75547903201cc03a88611b12444439b85372a8e424ca318e3d1f36205493693a3241240d2854d433103201d403388611b12444439b85371dae20549d190a928c63e6c9049187206a0694768926d1b024b9c9d650a98e6e20549d180671b1242a47a883ef01c240548248f9b1fc648248c38fbf25ce06ac9d68d80a153205440c807510c249b40669035229e0e3c059813d1f2d49b60b59002aa83362439b8537085a1094214882f2a82172498086dd238555066c48429085a01c440887370a6e550423380e32a36417ca10902124d9550640c87372a8220549d18593102e16746c48861222242a4a318f9b241205ac9e550a98e6e550440a93a30b26205c2ce8d89085210b403a85372152470c36e901520923e6c7f192091032042481a93cb02ca4652854cd89084a20bc2e49021021214dc2168f330e6e4c3c8549392aa8f4c3c9c95541aa8214dc6c4842d084a20bc7998817021210a444491110e6e3b147378f5920422064812930f2a8e4e4c05893bb29064a0c9a383771f31520e26a84d320925084a0d5347821244449e5925d268d4c3e9878816a72701c4408807510323eac81a8ed9284205949c950a9a1520384a415547a1520b5caa355418a6e166c6c4842d2a81362639b8d890b3616742c98815102e4e8cab18f870a1a204401280711e9a3db4acd8fc49edb3624ab18f87102a1cdc9d1859b0a1a20440128f4d00e215442af8593102e167429b92071fe20a94156829d1042505c7b6945f020e518481e91c310463d447fd8f772b0a50ac671881921ca37fc66395349edb01c480c80bb1bfe06bc0d48d33230a5104afd8ec91eda3ac487255639b12205439b93a30b26205c2cd859d0a6e558ca2f8107021221848e19021280a39f48db8fc52a660e3c663882f24e6414c410802d199e5132829c81110321cdcafd9441286a013c829916d239e119ca1050539022532c32d8fe1206a3b9482983770f661fc43f991530dca368424d8fb4a4e720542cd8025199e02d273ed4050a6e558ca2f8d89020e470c8108109102a1cdc9d185930b3a481c15282ad053a5184410882320e2013c73e90032b0a206466391852ada510469d54058a6e558ca2f8d89020e470c4308109102a1cdc9d18593102e16747cd877d22aa54fca029209240e0a94156882f198e51844108819104641c481a804f24e645b2ab1cd89102a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x54ec55f913d223e55149a18b7d2a5254c45b98b8717463da48908f73199642dcae88047004a01c480c948b1bfd5746408850b24c644fcad295d129dd4b9694d8d8919c94a6e40a84f527b947fe7c381210af148c641785430a8a48c2a6acd89084e3392ae5c7272b9653528e2c709245d579eaf391c4a92f3eac96d555f9ca6557c44e9497102134de6f490daa2a33f3c909ce152699441e8c381ab1b0136de8738db6a14b195485250cfa04207c47374fd39cde3ccc810930f21d1443698a92089dfb167441588150b360cec0169187199e02ca6c4cd8910561dc42ce8efd1f0e1424286881510224434a7888211fa6433c79c91071046012496692129fa73bf42868811102a362441587710b3a53c44108029221a14247c385371d8e50cc9668fd30161443677e850d102220542848f871b1220ac2ce877129e22084014910d22a234dc41191ff0cae1abc8678f3925364b947d650cfa40e1a0c867529b8a1a011c408515190561674966510d9dfa143440888151b1220ac3b8859d29e2208401488191f0e1cdc29b8dc31d8e50cc7a1910d22a21fac966929b1a6e205c411865725923bac6fd8fad208e081c9ac52c9a59220aa77ecefd1b1220ac2ce87710e6e14dc6e18ed71d8e508468094f12866208470392cd0162481c7318e0f0e1a3c3c40a92ed0a56556c8a84d0189a6134429585a10af5508629b8d8910563b5c810859d1d8e370c3b8873710325084a78943310424b3468092f90fd63f8ca0d94291c0e3744a058cef2bd137467988dd099df03940b291ceabd31fac7f18faf02ca05c4a2d907f2bd23be60cb8576a85320ac76b8dc328521fc47bd86df0ede52c4058541ba2220fbc2bd8faf02ca516aa10c81909a25084849857aa843134c26a942128361faa6c4c5371b123be47c3850d102a204402381f5286601c4012916919de4f7476384f11fae52246874cef9df2205429b87371b123e1c28785090a1a20440fa93a3004a360403880471cda33bc661816d02ea05e40af91691aee164c2af881723aa4afc417841f202a396c78c8f5125da208c8b6810326f608346668831104243e48e952bf8e6e14dc2e487b7257e3e7491991c3083e41126bbc8190e6e3be440a93a30a1a20446c48537286601c40128d812a26057c9ee91c30b26157c810881723aa473c83f9585034602d277cc5371df2205c2c98d7723c23e626bbcef9102e164c6bb8d89222214dc0fb842708564bb441790150b9e1dec3be94b30af214f429f95a29f333be440b85931aee362439b85371d8a3b1c79992ed105e107c80a9151277e3e6277ccd771b121cdc77c932f03ee109c21592ed26514cbe77c932f1aee362488887370a6e3b147638f591cde4bb4417841f209240542d293bf0af13be69978d771b12444439b85371032409477c906f03ee109c21592ed085a20bc824901528e241fca10816702ca499c7d784f129d6119c968934b21762042933c8190e6e362499785371df24444812906f03ee42f40628d7725da10ac8248427105e10b49338e8b1f4a173c411930f25cd499e9978d89222241bc40c90251aee07dc97685371df21cdc85e80cd018a13d4a89926725ce4eb440a506fa65e14dc40c8ef91b1244448128d770e6e50cc7628ec709e24bb483790bd28e202dc066928b20fe026496d816102ce05440b2909125ae502c7d791511a2a461c7ad9458a65f35dc6c487370a6e167440a93a3265e49ec98084f12a361724663882f084a107c83853019aee4cbc93d8737102a4e8c2cd85930b3a36248889301105e224c212841f202e40842f29441202a3e6c8c392072a470ab4a9154419ea24bb43578103020a208c027916d26fe51049049187054a02acab68dff1ef2032c6a19434a8834dfc411882f1f36510475b8377032e4b4c73380cb1a7a50d66a08db529eb4034a7a9192a02f36242cd88151aee4cbc93d9301105e107c80b87372746167429b91c328be4ba49768d3910424054408865b286a56a47f991731f3615546f290f521a637849048f0f1a264722980cd770e6e14dc2e491c328be4ba49768d3910424c04408901b2869405e6bb932f24f61cdc40a93a30b3a362429b90170b92331c2d685b3105e14ac20f8e49209239547a88f9b26da45b2997c8150b36362439b853703ee109c21592ed085a17b4974882f265e412293dc8190e6e20549d1859d1b12405c2f2927b105e224c212841f2a8241c672d8f9b230e481c1569071104155066c4927b105e109440c90170bca35dcaa092072ad555066c4927b105e107c4498819202e408439b88152746164c2ce91112a82461c0828f9b288257eca318f191ad241fc7df8fc91a0a05240b3816519a149ee40c90170bca408439b8815274616746bb8d89222214dc9fa927b0d6651c49cf8f9b241238f4724846708de20444118123004a45a40af820b271138f640c942109c6033c8e7527b9b1235dc40c901727ea179493d92071fe255ae156958528c22084411903d009e55aa9fac8150b264fd40be8e96a4f7166c40c95410212405c2f29021165e1cdc40a93a30b2616746bb8d890a6e49ec9cf8f9b230e544441093530ffe3fcaa88c8150b3600b4667944ca4f7270495e881919261cdc7a886af1046013c8b6939f1f361dec8419209230e40d493d916f10422df410495110fbe3282a88c8191126) (ReplayFast.packedGroup 6 0xfa4760819d22f243d2ad4d561103213d4664807309e2205497488212b52031466980b719ce544c0158ebb25de575c0908ed1219e3554a9e903f2342208c7f1939d21e645e402795bd260e3f4c0ba819d1a4243f4417883106ea464c1b08eda99933b4486784f509e2558440c8815199220448888d550aea15bc8498f8723a2505403380752b3a54f4972882306760ab4016804f260e3604059817902ea4c3c66280931a5e14fc418930504b252dc8d0822b21b643cc0fd8e1f1db5567621583dd083e3f4c41752e59aaa362427a84f12ac2206440a8cc910222084972865b16fa3b4486791110aea15bca0a807500ce144c6cb926321262adc51c8ff924aa2be44e0898f09ee13b45338ca12a7a208c02793071c32342498793f90a7e4c14ab794d3296e4684417908f21b64f9cace94d5084a477433f8b2f18ea30c43a28c93270150566cb88192126332440892e9104250541ee8ec102b6516aa0ad5a9018a196c66980b725da144ca9e94b7207e208c86d8fe3009e56f4983870b03ea505487e930f1dfe3ccc9c84cc9a1b201c466955619da2444427a8d55102a558466488111f5257547898f3aabab20ac03995d71daa575479c4f3ba9e22084016882b222215d42b785450a763e1c40b940d1c364a147c08f391e3e3cec7108727291e55cc816882307d207ec7934cc9902a13d46aa956129e220840168ed1222213c4023812300e23b04a9e957310464df47d48f39240e3322760c3ef1f5d55867898d5509ea3b4440a9561102244447d490cf1d8254f4ab98823009e563c6f3833b258a4ba4836802d00ce15d40598d8102f205d42a3853b261e205c9738db52559379eab088111da244446aa8fa91d8255ccac7953d1046013c27a84f110425304a658e130a8a38142ba91dd1bce01cc6f5902f1f5e02dc04c92e6ab1f481c15688210cb6532c70291dd0e1637a48b24ec18856107c7605561902a3b446aa84f509e2011c86c807107463c4c0fa9561105e107ca9e958f1045575639395d49da313d46c48ce4a98355cc410865b29964e949728e0529821c2c8b252e5894a4b1a9d2c6d9274a3ed2a60d4c10c223c92a60d03f296e1efca604d55a4de20546aa93dca8ff013c903830d055a0a9414e8821282e4a6a6aac8150ee220ac6aa947f25ca20647cd84f11da236a402795bd25364c7c32d8f1303ea21c49fb91872412224caf68816a7ef0cdc9fb55bd80ea0b8c7d74da99da220543b8882b1aaa51fc9728f9b10461cd435794711b5256f4962802d112602cc4178f1303ea3ccc7e981a7102d36a641186570d5e355440a87711da24364408873528fe13dc27691110ef63e6c41092a508c636a47898ff324661d2c3a491490a1643bc22b917a9a6b14f428585789b53195c415882f1126461c78f92f29da313c497288190ee220ac152829d1da2013c94d4ed1a5ca20643b8882b2b0a3b44a3f830d240e0ab4410865b0dd60a742788cd31f56386c038881110461cd4a3890f5254a413480184631b520fbc69a948d1bf63a048fb87cf1d0e4574789904a9aab205427a93dc9ab320844178d591aaa4ebc7a0547f902a362467284f527b94a6e983903500ce3f5a719c7351f4a38ca972d26f25ca20bc40a81771e265582972c8150ee220ac7cd92e5240e4a6c19d91551126461a94dc81527ba3624533877b102a1dc4415929b25ca481c7cd947f1126461c19b933b27863a9494e841f194210946188c750efa208433b936f23f62df4a6a8b2f131e324c27893bf0da2270455b8c2328f62b1c51c8ea714ba42bc561912322423dcc8ff85430a8e151429d8fb5102e2b4470d8e4124c24cc489587271456450c88e8e05148245acadf93ef14b247f46658b752a7642e45c58abf227642dc88f95292a8a54c45b88b6d170e2e0c5d19427227e42ac847840b1cd64c3c0a08fab016147fe972877b102a1dc4415929b240e3e6ca3f8893230e0cdc94e841f194231d4a6a95d1192647fc87695e0aba314d42e38e6ea1db3c4cab051ff902a51fc88891ff0ee220ac94d92e5240e43644498f9b230e4efc3688c23156e1dec19b933b084a30c43be88210cee4dbca6a8b2f21da3c4c73750ed89e2270427b84ed066e208432d8d8914ce17142f388172b4a4fdc57b547fa536362467252e5a5ca4f7440a55d780e64bb2972c77110564b94449929b29aa20547cd95bd2bae3c4c737532390560a9499190d9102201d4a3f80b1104643b4171860522dd56f641582ad2b79575e3b8882b2536535459793bf156e362453388150b8a205c930898f26623a64aba95d7210e2b1c7b48ad11ec644847b98a2b25ca107c6508c930b92423c85584f1138210946188c750efa1dec4108b7d1472290452f90af158644ac88e95bf199657442a185450b4a169c2d085a324c6534ca468af714a2269c89f8bab1ece29648a194c52a8a54ec8b593ef16ee5522ae8c8210cb6179c9df877110564b94449841f2222205494d8f9b0af2574486c918710223c7cae58eff1a6e4592ae8c7711056107c6508c930b92423c85585c515a2205c2e393bf156e13dc27884ed084a30c463a94d5165e1df43bd8d8914ce0a9414e958129a2574457b85b319a65234033930910455746930898f26623a64aba95d7210e2b1c7b18a2b1472290452f90af158644ac88e95bf104227048a1916b23ce)) (q (ReplayFast.packedGroup 6 0x1cd46fe948c9c4749bc2af85631f36196c2c988170b3a20ac40a8e230212041c4309461207a505c37288231ea21f6c02790031e26470c82590210ffe20bc1c49187288251c6ac288189c4754fc9378593102e166c2ce882b1f3648242af85630efa1dec32d88151b123c4c0fa817902ea470c711881928e2208c027947f2b7a461c84190d90d66505c78a889310220c3c185882f1df61fcc3ff941123ba4dc439393391fea45c4702820927e6393421a94091c8551c681087350d5e523482586ed28e237343f88da71bea56c2711c1f5165e3c4c8e1926f0aaa1df43bd8f9b0cb6167441588150b36331c711918710462eac7f8903d282e1f6c69c92f30e164c8aa9fcf9b0cb649bc2c988170b3a20ac2cd8d8919ca54fc8aa9419020e20bc771903d0fb63c4c8e187ff2095388e39a86af28c2395c7114e75a4de164c40b859d105620542cd8d8928be17ac2f284f119ca39d419d91a5066e55a40a28e4727ee0ec439790f3016202cc411881921b2056c76580750132453c1678811262246f48e487d90fa2530273ad45f1b1249bc2cd8ce5222217942ce882b102a39d490386d121b220446aa841f07d220bc664918710423bd433b94cb236a3c4439f87430faa3f726aace750db2481ca2f926f0b26205c40a859b1aaa00b4962940d199205e40ba80b31f3654f48d0882326e2013c16792ac9aab3284937859b28be167440a8e75240e436440886d118461b8461886d91b12339488885ed165e164c5688a671472205c930950f210e2adc5638f63131e4cc474c84f1138251ec5158a4114be42bc561912b223a56fc75291211ee617942f58c9310422df433d86772996332c6aa94b7207e54f44118bab2b7231d440c8af7274a1edc9b78d731ece4c9c7e6908f2a7655148568ddb27de42ac55f93432172498c5b8913f227a42dc9009137225e4e826aacca124c2324c4158a671f3635548c3881911263fe49f5950a9ceb517c6c4926f0b36339455b8593102e167441588151cea37a4156802d281a33240bc80b311220244a9e8823009e0b3c67b4de9956e39d4a2f8d8924de166c672911109e217942f58593102e167441588151042196c6f4842907de107c1f4882f24124bdc411804f1dc256f498888111032439496394cb0f6e48c297bc7350d5e1fac97b904a9bd32adc73a945f1b1249bc2cd8ce5222213c42f58593102e2054a9e88231dc22044adc88192ae6515aadccd89009e49bc2cd8ce50b26205c2ce882b102a51fcade838f013202cc09e90b09dc3517c01280711dc2406469392e69ceb517c6c4926f0b3633942f68b2f09ee13c427685e50bd6164c40b859d10563e6c3be8cc92412208432d8e7508521f743ef83ef083e1bac87a8faf105e3bec03a95b91f5539d693788150ef61df42af85550b26205c2cd859d10563e6c9048d391022208473a88231756013cade88191bd24c8c39390f30fa2381428f91a8ab7b56f494d53239b12013c9378593102e166c2ce882b24122b445338a39102a4984a879087158e3d8c4c793311d322704a3d8a2b1482297c8578ac322564474adf954314b254ec55f913d223e55149a19323105e3dd472b806700ea3d4478553239b12013c650926f102a31d40ba81790cb6164c40b859b0b3a20ac9048ce515a2299c51c92612a1e421c5638f63131e4cc474c89c128f628ac5208a5f215e2b0c895911d2b7e324c1c48425230e4c8c7158c3128fe393cac08ba115ee45ac89895bb2156423c72b90e51ea24c4273acca118ea49bc2c98ad11b12299c51c8815102e4984a879087158e3d8c2cd898f26623a644e0947b1456290452f90af158644ac88e95bf1d4a44847b98b7d1996208432d859d105634e4408920919ca444464987350d5e52342fe8e7521ea412c6fa8d6d1c0a4bf471c916b23ce54ec55f913d2a5254c476888191ff24f2c618915d0dd64fac417908f1b5a0e248559187227e51fc63592a50e9e4872768c59315a228e440a881724c2543c2cd898f26623a64a3d8a2b1482297c8578ac3225652346fa8e0525fa38e48b591e72a762afc89e911f2a8a2dcc8438ac71ec64474adf934319422044888859d192620acaa18ed11cae3fc415294c3105e423c61894d12b0236b48558f231c6244fc635874f21de55826aac82b1f3645548c38ed11dea224c6aa54579042532ca2b4e2b902e2e4c9578e4d1f5602ecac5813d1c564c5a664d45f0b3a20ac1568efcaac348748004ed1905655a472b9187112620ba6aac7d11e21515ea2b8de99042196c38591651bd24772a60c5450a865302937d26f1aaa4f7440a4d559aaa13d42788ed12ac22064664882b29e2208440a802d25da01ccaeb8ed520da4b146938f8125063824b0183ef23414bb67898d551da244442b792ed00e2204428980751f0e15d46cb95611032424c66494f110422054016882b219e47448e291d5217a57ccafc907f21d202fc78f870907d20fb40a4829b1c0a05e4a478823263a49fca6e51c590561c9c79c8e050dbe4712afcc82b23423b9435586d91e3a57e479c52ed9aaa3b44888856f0aea365c40a8cc929e220844159561103213c427a92ed25d60fbc760901b21ce3e0c41195a10cae415440b52eba5da20546aa8cc929e213d4a5b8f39240e4baa664cf1309ea2054ab088191da213c4664812100e64ba4410865b2b52) (ReplayFast.packedGroup 6 0x20842ce882b0b363bbc8888429083e20bc2e4954d103256e4903867b0cee4364acc881129963f367e68ddd0e4e368aadcd41728c256e4411553f8cb649bc2ce882b102a1f743ef8f1302ee470c825905722aa481ca9f50578852107c82b4e23a4de164c40b859d105620542cd8e23055a00b40bc81751b023aac7cd953d1046013c6da92ad059e0b8ca06914f10c202d2755c8150b3600b46c0859d10560ab42c988171d563bf2956c82b055a20549568861020633dca2652ad805a4b1495680b29c4739d455b926f0b26205c40a8d8910422df432d8e232a7a208c0278f1302ee470c597937f2222389cab9867b0cee4dbc40c8f292b1655bcaa68fcd102200940388d81285a45a27e6d4cb1f9955363a191dcab1749bc40a8d890b3a20ac2c98817156e39d4711953d02ee2cbc9b78af915a2299c40c8ff9147249842cd898f26623a6492a91431d4628ac5208a592a762afc89e91372a62543c52e90af158644ac7b3954516fa421c5638ea51ec644847b98f6f2b7e332c41095730cf6481c32d8f131c4e470c9bf9111204231d40ba81791942324c417908f0712109485591871862562caa688610206532c7929353207e36547f195031b9a47b47e68da723b94dbe41095730cee19ec9038ab71cea2df4711926f102a36242ce882b0b26205ca9e81771e26470c597937f222240840ba81791942166c4c793311d3249846498a3914ce55d466385c926de28ac8c3882f211e290421290ab2b162184081952b15ee16cc81f90811ea21acc9bc552b9472205440b92612a1e421c55b8ac71d4a2b447b191211ee6263c9988e992aea28ac5208a5f215e2b0c895911d2b7e332c618882f0cee19ec9b7865b1c4e31d45d588231ece55149a18f2526a640fc8d08fe32a0616942d5872f1c2615c45288a592a762afc89e91372a622dccaa68b870a16436c93193ef23ba1d1c89f8b6d23262e0c99a8f6106e64b7498b809524993c9651c881524c2543c8438ab7158e3a947b191211ee6297c8578ac322564474adf8ccb2662263c8a192071046013c5d58f510d661b3479290031382308c012916b1b0202d409a8db519a24c5c065952b19a9562e618926f0b3a324c650908f215619ec903865b1e2620546c48e2702ee39d48e19021165e31d40ba81792a7a208c027859b0b26205c998926115a228e44c78a6721b22044a658da125e63bfc879958b0d663c94adc8af6ab17532c4179353207e3f8ca818e131f9a1d1c8c9933506060c1468f82e32b16435c07e55739042196c55b8e751c463624937859d0b26205ca9e88231e2620547138b7d02ee470c597937f14ce28e4930950f210e2b1c7528ad11ec644847b98ca10b364cc4649898f2ae6206457c8ff91ede2974adf90af19962b0c8958f672a8a4d0c8ea92bd21162704adc810918621b94a7488032a15422e35995351e29475640c926f102a36242ce882b0b26205c411804f02ee3c4c8e1902102f2196c4178389084a40f437294171ea21a8c6ca95b920062184ac2918726f24dc484091d52096369c8f653799046013c801881726f2422c7e44e278e4e389c7ef5573956e39d44108b7d1c4649bc40a8d890b3a20ac2c988172a7a208c02781771e26470c597937f2222408432d9573198e1724a2b882f102210940128071207a1b94a0b8d811cda45a47a890031b6a338c105820d02e64cd4783902d1aca464a9bfcd8914ce49bc51c88150b26205c930950f210e2b1c7528ad11ec644847b9953d1046013c650859b26621674649882b131e33940848c3126fe481c9f19533198e20bca85881915f24af47fc8f6f14ba56fc8578ccb158644ac7b39545268653a44e086b326a654d63f9903ea6ff49bc2cd8d8919ca04246188a67147220542c9881724c2543c8438ac71d4a2b447b191211ee6263c9988e990b3a324c415903d282e3d444e0900328f628ac5208a5f215e2b0c895911d2b7e332cab3881915f23fe4ac28f672a665514417950b26864af4a745567a04220ac66385c91f8a559c9bf953526cd3c9633b88112996543c8438ab7158e3a947b191211ee63dbcadf8ccb14be42bc561912b1ece55149a190b70d461acc3668f252bee270461193271bb64fbc71b90ad24c62dc4a9d90b9227e2e1c55f920122762e8c89a912f284e54c48d84e2396fa20846508d8914ce49bc51c88150b26205c930950f210e2b1c7528ad11ec644842cd898f26623a642ce8c9310563e6c3be92091c46481c33b9155230e420c449882f257a37f4084810710c230c4acc8b2f1c263dcc78991c31c66542c8108cc71046206457c804f1e524b9c92a8ff91ede450c52e95bf1d4642bc6658a2b158629048958a591ece54ecaa28abf268644f4a749137138254c406e900724be37fc701820922dd37f6937859d10562084711920722aa3e6c8c38893105e4af440a8593102e420c2cd92090efa196c5be8ca11b12299c51c92612a1e421c5638ea515a23d8c890898f26623a646498f1303ea05e40ba91c3165e542c8108cc71ee6206457c92551ff23dbc8a18a5d2b7e3a8c8578ccb14562b0c520912b14b23d9ca9d9545157e44f489b95311bfa208c02795b90d6651049b8924f26723c9c10490352bb630c48629319200e507aaedc823009e0c3c184830b2bb6402c7d58e4d045a02cc7069362a883412c3f894109bfb))) (q (q (ReplayFast.packedGroup 6 0x3d1c8c0935d1f760f1490d9207105e47648079314a42f49a440c8b2f15a22be45338ff927863a947b28f7324aa47ec40b9331192620ac9378ca3105a525476284f509da13c427b898f1382450ca3d8e9f1c7629748578ac91ec63dbcadf881514724984520916b14b247f4a9d90b9158a2b04895913d1ece44dcaa2953116ee2dcc71a8b8d242e10a420f8c31105e542c95e8e31225e480455b807302423c8290bd26f194620b47a3938d23020b74168882317520f1490b8c31281a20bca8592bd24a54b8641590dd071e525a934c817204220ac937882d0b92331c417841f1eba3fa47c48fc919da49a41b5836d25c2179440a94a12b8a2084ab2934d1de23bcc77f8f1f27c54b86415926f105a0db41b58fb71f36331c2e4882f102e107c7ae8fe91f124084938950d0aea3e1c44e8811008e05cc7838ecd2b8a2052934cced24de20b4415882f083e49a48c29315102948ae8108817198e3844152829d24564b8297ac86128993366937882d1fd23eac05d4ead904a1ccc8b953ed8a163ea49df93ec9c2302c470880b2aa9f3eac8ba53b9902e380c81693b89e1b4eec25980b0a8df3924a3755fd9f3649bc41695fd2abe3c32978d021198e4bc4aa78eaca5073eac94150f39f363edc2ba55a785ba33ca978c819071e40d49784cf39ea20b9c7dc86e69b134efc2bd553d9f363edc2b7554b90420a7c12e81f91f454b56a988ac125a94ee60c793b8a41f1cfc86d55fd9f363edcafe4d039a0620440238029241e552aa7ec811008e53f273ad5c324655166926900f28b155de7db8574aa7354e48fe511b9e2648caa80c38d2a01564640c818b249549be93788249fd73bec7da86e4aabb2044094955ca09f152482755bd809e56f280cc02520323fac86c542f9ca60294a174ef99faa3be47e452f190320e349788edb2b2138b69e18ac71ec63dbc7538a5d215e2b0c8958f671c5a3da47b2911b2a8a2ddc71a8e9f14822964a9d8abf227a44dca988b73295a2e34718919f225e4f9cabb526fa4de16742c988151056205c73a8073024254f41b7819d1e4205fc6c4841f105e33ccad38f1f234a4c54979815721e5569e9378e750aae01cc40a81210b26205c2ce882b2a7a0dbc7908d89083e20bc87288190b920fbc2158eab1042569c66c92f49b1349bc2cd8e7500e6362440a81210b26205c2ce882b2a7a0dbc7908819033a05fc672945f020e388c78f91a5066e4c549798f1321e6470c77f8d652042331c2e4934c9c4749bc2cd8d891cea339403988150242164c40b859d105654f41b78f211c462062a9ed26f102a362473a81210b3601cc2b38593102e1674415953d1046013c67888191e4205f472f8f2906ea40b49fb8f132bae05dc67291c327ea35029fbd1a51e264fdaaebc1071e2636048e180a920423d4a678d26f1cea159ca9e8823009e2054090859b00e6164c40b859d105633c4aeb8f1f234a0cdc1d883a1074e0674790817f030205e40ba814525e64c5405880b526e21cbc8798d6302aa040c04a8099034235946b38ecb10624b9c8b88cf319f5575e678926f1cea159ca9e88151e2605dc6a085c9259e470ca2f95d69a8349bc40a8d890b3a20ac2c988171cea0484411804f02ee05e4789882f071235048c3819706ee0dd4843945f0206470c810938b1cce4b4c6da902d02e60f446b1815528ee4032843d26f0b3a20ac73a918706ee065c40a8593102e013c0bb8f130b3601cc86092db027a0b3c7338faf2042546a6a0d26f0b3a20ac41784250b26205c1c4881502ee05e4411804f1cea0484039920707520ab4152829d033a20840c0941725ce37fc7d790031a82040c8438d3d1a86032c6da819f29e933c66c4926f1cea20542ce859b0b263394a2f81071c4604fc678882f0b923c4c8e14cf1a8be205c4158389210e43740cb8e6720423c4c8e15087a8be02ac7898f892385388e083945f10563c4c8e19021198e3f148c280ab032e3f2273ac81510e239d2ad3c65b009e569a7f8d2071fe139d6937859d105620542c98e751c463c7c19d91a51042421c7898177027e4bcc9fb8eff23861f8487988192042331c2e490571cce33c47145087a4de167441588151c4631d419d8b7d10420cdc19891a51e3e39d46c48a671472164c40b92612a1e421c55b8ac71d4a2b447b191210b36263c9988e9919263284789817902ee05d409f92f31c8e4fdc59791c326e21c9c39788231756206457b8f732042331c2e4933b009e55d47af8f6f1cce39a4417908f14ba28ac04a8091011a0264adf929d215642bc520931725ce332c89f8ac314b244aca9d8f67157e551489e9343226e54c45b98b871ec22e0c5b68b6527de381470a93151cee064c71f8e7919f24792714c3371c524c52a9fce151f393fc67f8903c9c4739d4937859d10562054711953f055a3aac7898177112243d48e1553f9b12388c73a926f0b26205c2ce882b102a2084a9f8f1302ee470c777810928c2481c33d867721ea444420f83ed07d220bc84185c92a9a566440c8fa5104648f40279338a47b387491e8fcd10213e9639a86af1f4a1faa87ad02124de164c40b859d10563f148ec838d071e331c1f1836b10323b6c7f091cea8c3196c9378593102e1674415903d0dca505ca3087e1104643d4825915b0ffe20bc20f95332ace51c2777d26f102a36240bb8f132386) (ReplayFast.packedGroup 6 0x367ca6b4f0da71a485c8e18e6f19922df4597882b24de20b420f882f1e66205c40a92611472543c27889c12376263c9988e9928f628ac5208a5f2a3a299c8578ac91d4a2b447b191211ee62bdc7b795bf19962094410954d0cb6517c95e8c931946542c2148c3122220f6c7868f1f076255a477f90d91bde204486d8d0928de01d48b7925d1f5d342668481451c213c36937882d1dba33245be8b2f102a498451c950f09e227044c793311d3251ec5158a4114be54748578ac91d4a3d8c8908f7315ee3dbcadf8ccb1042517c415882f257a4824a378d05054a01d480c91871e1a3ebc408920fa0d2483c910546fa4de20b476e84f128be51bc69f8d43008e45da69fd26f105a3b74597881524c228e4a8784f11382263c9988e9928f628ac5208a5f2a3a42bc5648f6315ee3dbcadf945f1c9e45ac8f3953b158a44aca378d3f1a862e4c8bb9175009e01cc5d49096a8df2054a2f926f105a453c7d580bb203651bc758882320b615447ab538da42e4e3440b85931e2639ba9c6d26f271a208c4168f4705ca0b447a89395242e4d7478992e1905649bc4168e6f238646eca2f84ed09e213dc40a92e1281a481c14e94c310423eac80c8dff0daa02ec4088e1327764aec2fe8f1f297642344178efb094a4e9c2af85551ada390c82d8d6f1c923694a0591a8a42f3c4c415926f105a485c1b68f9b24d2408481285930b8a430c2e78d7b1d8a4b34ab284f509e20b44874950d0a1a205440880252b064e147df50e990320db444885411f8243a49258d2129994096415926f105a485c1b6836b112249a48108817204a559416882e726ba208c6769557053a0e3c7e28f1f1cb133b681085c9198e3d7c7e48ced269a40c2812c817105649bc416836d06d6408490c921b229e409440c83c5105e516440a5025a4de20b490c921b204220ac66394b91029485e9349021105649bc4169217083e20bc2e48f33102e4094ab2959105a20b9c1728dff10465416a829208a04b485c415926f105a107c4178f33102e172440c9269104a50cc88883db2432486c40a90251d8a56d48868861296a45bc7558f1f2746469498a8ffd0e6654fa755c861102a205c2e48819204220ac8ce8eab27760094054882110225164302850d0412531c83554b5902e172440c9021105649bc416914f201e5164a2680b5262a049441093bb004a4824a5a8811206a1814286914520d54436937882d281a4364708882110224eec286910d00ea45bc9af8f90a21b172440c882b229e525c807910cab6b205c1d1829d054a453caca8dfea04b205c810945f09e21794a0688212a9e4364708881127761434910902522ee3ebc98795b4aa9f561414e954ea4bb3c3492e5217a4d249bc7a3938d2302208c937882d1ea220ac90b8819078a20bc72c90311e3e1ffca6191d8a42f20ac66391851e3e3962934cf13204220ac937882d24d2164c2e290c30b9e559441782d105ce0b9420f882323020dac97888250cae35ec76284f1102a485c7e28f1f2ad23bfc3989150a42f49bc41688192b0a0a747df91cf1f56056c83e5269a04220ac937882d102e49a440c921711220dac1b694a51c76166c2f28815104a3d14a2c83cb206605441688fbb239e481c06d80e125b53d1640c882d105e3d741c483c51e8a55fca1b9565060233ca71dcb2f24d22be45688a6710323fe49e1926f105a485c7db8ab7158e3d8c7b795bf102e20ac448836d294a0dac7528f651ee649548fd93312042324c65194951d8a13d4278898f1382450ca3d8e9f1c7629748578ac322563d9caa28b771c6a205451c9261148245ac52c91fd2a7642e455f913b240244dc8979531236238945b98b89171a2e8c85b9271105e542ca2c905905ba40ca938c81924de20b440b889106da52947db8f9b20423d741c483c52afe49c477c829d2abe15d290bcb2f15a249a457c8a6710323fe49e18ea51eca3dcc92a91fb102e4cc4649882b24de328c41692170b3617944c788151472450c9308ea32a1e28ac52e8a41215e2964564953b1ec62b147b7912b2b7e3d9caa28b771c6a20949298429083e30c4417950b257a17542e993f5156e2afc89e91372a622dcc5c68e31225e480485c91fd22d62704833956505a203aca5e5067a662206492a859b131e450c40a92611ff228e4533882b0bca209492993f5156e2cbc57c926f105a107c41792bd085230c46498ca32a16543c52e90af23f63a8c5158a4114b254ec562912b1ece551455f913d226e54c45b993c315923d8c7b795bf1d4a3d947b98b771c6a2e34718912f240242e48fe916b1382419c2e985d52222408490c921b297a2184081810501ba03a492f931524123aac4108b7d0cb6553467290832752380c0b98e1d1eb6071c0a491411be646740108f8f252d37ce412850b21b648cc6f98729172a2eac9995141a4de20b44089141042247d2a5ed40d297a4d0a9fad26f105a107c417807327e94d0e57c93c324c2543c52e90af15923d8c7b795bf1d4a3d947b9881924aa47ec998898f22863a8c5158a4114b254ec562912b1ece55145bb8e35281a20849a190b716fa4af46188abf29d244f44e091372a622dcc7188b87225e2e8c82c9201170642e45b691fd16ce2d9483386170c1e339486c8e1110223a3487f93bb0866382c4194ce5a40e0a74152941f1ded494e415926f105a)) (q (ReplayFast.packedGroup 6 0x5254778859d24de20b47cd8fb7075e0db41cf95931032529405980b71ca650bc2c18574ab2749bc41685c50b9220bc7ae8e11285e4b6a778c815271a3b5c2ce9495287249bc4168f4723020b449ae940d28e6208477895931ebe20641e2882f0ffe20943888efe9ebf4e34937882d1e8e20542ce949526ba50e41688ed72302430c7af813d24554e369c691d926e220ac40a8f132ad14766415926f105a476420f882f1aba205c7898f329abb20ac937882d271a4764412841f105e0d64411865706a20d541f5889107b210a48888d5d26e24b8440a902d1b024eec016802510423c4c72252e1a4de20b41ac882306a20d5441590210b924a2c701838d230e481cac29443239e058c80151d99e2620ac9c691d9102e4b847cd926f105a3edc1f883df06da352c2c98d5d1cde35ec76284f12042164c41592f120ee3f14ac28fc0a5c3476440b85931aba49bc41692e1280e46147f08d5f1e2639ba6afd38d24de20b441590212186173c8e79555105e357c1c283551c0547666ae938d24de20b490f8fe123b20fc4ab395cd1e26470aae6c4f102d2400aab3d26f105a47649c683df1aba487c7f090212ace05748e751d990564e34937882d211a47647899185105e0ab41c6882122e74f6c9b8835506a2380c8b98e152235357640c8d5d102e164c2e28f131cdd4b8640b85c50b263c4c7374d5d90324e349b8882b24de20b46ae9111083e0d541ac8351105e208c2e48815205a36049dd8025005a20847898e459022209432b91c3209645ccaa684ed09ee1cfc3a48da321b639126aec8251032487cab38d5d28be3c4c8e14d5d9e2649bc4168d5d10564e346a583f11032487cab3881526e2470c27892e11dea0e241c695cd105e0d448168e031c2a3e748b98821005a3602970cfc5102a0d444388169205a3d340578fae9abb2064415921f2ace49bc416938d1e2646dc156882127b6423441782a5240e46141c6937122e6412c9198e151aba3cbc7a882d105ce4d74ac988230fde4b826aecd5d06aa380aab3d38d105649bc41690210b8a17246639567105e46147e283f107be352c1568d3b1d9a20846ad93db102a4f5492682ff0156029ca538ee2a71b20ac9c6921723764a0c949945f1e26470a949c3ab24de20b44489293238e205c2c98f131cdd471e937882d05a2471c708814510294a4e937882d20564a4c40b85931e26491a949d26f105a0f348e38e11028a2052941d2172506205c2c98f131cdd4a0e937882d25060b4490b91bb10564e341b68891294a487c7d58dff1c264a4ca2f8f1323854a4e937882d05ce208c1f082d11ea2471c1b688911f364b6c94980bb102a481c1ce94c310424eec0128ef30daa35fc40885fd22ce36f470084a52299471e2cd84f5238d4a0e8dd882b24de20b49c6836d1122485c81583cd078a20bc78991c31e66517c2788817243e4a0a8ddc82b24de20b49c6836b1122485c7898e6f238646ec2c9945f09e2205440b95e307560514ab48331016638449ae8f5d20563b741e48d431c0645dc70a8de31d9d578e412882b24de20b49c68891242e3c4c7378593102e487c40a91c309e2517c8dd881906da3edc7cd95e31ea20b7416882e726ba3eac6ff9497281a406441180bb1c26481c1ce94c31042204432b92bb0bfa4eec09e8f970e16459c2a3907d1b7a39249528dcb244a527c70055e3905649bc416938d1122485c7898e6f0b26205c90f91c328be0db4af1926f105a20ac9c6889120563b7490b8f131cde164c40b921f102a470c278945f237620641b6836b1f6e3e6c66c8fc521b254cca4b8ef5071a41a4408882f07923c44701873f0e861b3c3688e151c0a436c8028efb0c1a453266cc82b24de20b44488817243e20541b58fb71f360e7466c83c91a8640b48ba80a7015e3e5c7a685471f0e15c266cc817105649bc416836d1122453c7d58dff19b245d409e9558abc7154c729882d2056578c9e6521f90560a7490f538d9e264e32664c54523354e36415921724de20b49c68825083e20bc21491111cde470c8dd8f331992517c2788817102a208432d954d1e1a3ab49b4920f1ea20b4417382e526ba208ca82931aa41f20ac937882d2aca3b741e6954f21b2384440893bb028a483a9b4d26f105a209432d841f105e4da476e95651ea20b9c69c932510454da640c882526d2490c2a1872b24653c36415926f105a4e3420f882f104a485c8e18e6f19922084aa6865b102a3ccc40b84f128be46ec21491111e1a393cab28f5105a20b9c172935d10464c6c14e9209071e38440a090b0a6372054937882d1f5640646ff9497281602ec4088e13298639242fe86bf20b6157c98d4e4f905649bc4168825083e444476e83db079a553c86c8e1110224eec0a2920f905e20ac937882d2412461c7d5920f28153c36597882b24de20b49c6841f105e3ccc40b92171cde20549308a392a1e470c27889c12376263c9988e9928f628ac5208a5f2a3a299c8578ac91d4a2b447b191211ee6209466488212a9a2df427b84ed28be324c651950b0852444440c8af71ede56fc6658f0d2aca3d4416882e705ca4d744118ba91c9e0a7490481451c21393e930950f131e4cc474c947b1456290452f865b257a30c47d590191bfe525c72780bb1022384c90394c322d64eec2fe92bb26aa1afc387931b2a86157c2b3917b2142) (q (ReplayFast.packedGroup 6 0x49fe40a8593102e20ac672833b24fe00b47898f4d2386486c8164d879e2620ac6dd8d871ea2500441693d910261ac441183591e564e6c20f882f09e233946b891c3102e40842e490392436486498788192b6a43247908f37214d37566c88dd50b5e47b26c3c8151056361c6728daf27b2204c2788f13238620946638dbb27b6461c7bd9522a7b720ac6d793d9102613c46c388250676469441090111c6215949da4d879b0e2052718c67b2079361e4158dbb103215940908f1327b2204c2788ce51ae2470c8d9881720423c840be856700fe4c3c6c38e3125654e6e2c993d9102613c4672881727364f6c78991c2a7b720ac6dd8815271e20842b28567241a36bc9ec881309e24f6ca0093531d2e54d29edc5e3105636ec40a938f104215949068daf27b2204c4168e971ea23d1c797937127b655a476e91b69d2f40e42e4881309e246cc74b8d87a04201fc864921925654e6e40b882b1b7636bc9ec8813105e0e249cd53d999ca4e329cdd0dd1ef64e6c41088250cb64f7c2789443207a208c7a893d8a7bf49bc9ef8812a41b20ac14e920c9b1f20646c793b50d4e38026c7c8191b1e361c74e54df86762084412873b0caa4222664d03d0cf64cb29b0c2d9059a4d4c81e93611bfd3a7674e8cc899cb05dc40a5401a4de5002a2cd0210b92486490d8819229e516277bd565104a22442ce908509e252844108fc50b260dac1b6865b1dba20bcae2902103c23c4c8e14edd89e23dec76e8ef719ca12641e692191032363c6c384b519914b7e0bb8f132aca0dac1b692df2a4a206296fc59d02ee4e344098f131122487c2c9836b06da40cc1e6902d229e37fc0c58f53204213c48e155258b3a4e3440995650b26394427891c29ca340846638e50a88b11a4a225539aa625542846d08d105544968fd947b1d4e29748578a2b14822964a9d8ac5225644945678ac121724cc4a9c4db19b62374ca699524a45357045b98b87174644c470094d324524b7ca6f552790322be47fc9526a87b3e6c1f1943c9c6350f441655ad905a56b47a354438cae510a7cfc2d91f3d4d169a288189ee33a64a3d8ea714ba42bc561912b1ece55145158a4114b254ec55f913d226e54c45b993c3158e3d8c7b795bf1ed23dc47b98b771c6a570485b95091c624ff4abc4daf9b5e048440a5115a232481488b9115257a50fa832d021035a41926d7cdbb1b5e20b493788131aa2109421688250b3616742b085650aae164c2b38815102e3e5c8728f2128c601fc94f8ee5207e3f8c8b092b31e2640847784ee5a4de1acc409529f905a49bc41788130d664a7a872c82f105a49bc409881921ca1edc2e4929f1dca1adc2638e9d1b7e470a7cbc8171b7648241558817071e02640a2813f016a06547cb4e71a26e54a457c8e7122d535462ce8d50a0cb470ca2f80b29aa320546d7882d1aa2419493788131e2605dca8d50659b76419481088ad198e205c40c94871e4205f476c90c89aa336eca0c833720ca35446d7882d1db62064663941d29024c52a0ec14d283952066dd906528320cdc6a88edb1032331c6d7882d02ae50762ab8593283a52026d7cdaf0b26205a6cec2c91b3a517c66b4daf885236ec6d7859b0b3a15842b3881520ca5064a438fd928923bd419b882f104a2084a2e8e031c2a05fc74b8079219220448219371279e462c88d5043859220bc821840329963f8c90c9214a8bb10a41558dbb28ba43240ce81a7028a02d2a2ec2c928b936be1558dbb071a0efc19888149b7736ec40a52b3a56620626ddc17706de20b4937881306ea3e6c6dd8daf105e20543599041253e3f8c40c8f13238640846a7903928f94ae680992b89d7f2e7488c8ebf20b22e649548e8e9b5f20546d7836f1f3620b49378813295210943598825202a04848208fe328a6208c8d083a7075236ec1ba93df282e1d8472e4daf86de3e6c416926f102652a43598825202a04848208fe328a6208c8d083a7075236ec1ba8daf0ec222c472ecd712386208440b90211cba20447d985af10324a2c0be92991e524d6a6d7c36f1f3620b49378813295210943598825202a04848208fe323424dc4a298823074e0e646dd837706ea1b9c80887f51b9a36bc7008fb51b662084866802d02e63c4c7a68d7123863c1c81092a1232536be090926f10261acc6d78e1326a24cd472481731e2635c48e1881720424a3c8c98fb31e0e20440128f4ca9533c4c40a94a906de20b493788132b261acc8208fe31b760ddc1ba8d711d8a470c9409021286e3b34a9094038d664d4ca018821240e1e94a3254a99b760e2440b8f131ae1564e6dd95931e2635c2ac9cdbb06ee0dd440b83892b263c4c940c8172386408481c85c925023f2440c94a907a6453aac9c81707120dbc41683771f362094ac9902129f239547f18ec9271640daa7cc8152b2640847cd836f104a514c411881707120dd4090817529f204d48168db51aca35840b982f9258553e6ac99021032e53e2ac9cdbb1e26470a6b2d02d1e0e35947664dbb86de20b493784f110254f9e9f3881724c22052961c2f7258536e66dc8dbb101d514e416926f28a6204aaa8d5c12aa13bc6937951b102535c68e188ad1d8957065bb95c0a9f353e440b53ffa7fe35c48b04d19903613ac2ea91c2a8a3461ca2881a51a323efa9c7c59d10560cec9c754399e264e342ce94391dae) (ReplayFast.packedGroup 6 0x392c90682ab06d63e6c9ec8813031206940d38e031c4248dc016802529222084408946321b6553441252379e9a02d47c38e5328c539467258d870b26205c40a882b211a2244906836d06d63e6c9ec88131e3e0e6c19d88211ca2424c0c4931507963c4c91b8fc327ca537c408882305b23c7c40b8f9f2bbe40ec0ba8179027e39348584fc38676208478f881703124c5478992371db6050c09f817321624bfc8198e472532208a728d3d910263394728902109e23c4c8e14e519056164c40a908d073604fc7334e4b9e26392c40c859b10560aac846836d06d6224440a8593102e33948e1938f2042331c728882f1f8642140468f89028202d2725d3d909e2204a728c5c91ca2392ca094fff811a3ffa906c82b06620e34842538f8b92470a846c593102e20ac846882f083e0e249c790dca11b42349ec881310564834214882509e2415c1568f7b1042510c81e941710463d441ac8e88a0af415c8b99186a0af483440a882b067620848d28f1f27b2204c278908d19ca415c78991c2a0af178ca348eff20ae3d44a008f2aa2e720ac906842927b2204c2788825083e42346c388150b26205c9308a390b36263c55b8c9319ca2cbc1d0838f071a45cc7a883eb07de328ca8591070cb64d849a98e311992373c80888231752480424c8e491c5e3e84a239445103220440b98edb0a72541ca1251078b26205c415838f102a166c6728821005a360488394510b923c4c8e151738b26205c415838d241a0e84846881522e620840168d81025e41cc9d494012ac94ea62c98817241a20ac1d0881522e620840168d81034a04bca888e53220e0e341c793d9102613c48468ce523664ea42e48f1323854ea6839934525664a8c9d4925aa2e7361c2c9881710560e3490683a127b2204c21484f1104a423440a8ce50cb645cc7449417280219dc33d8cc926a643147aa8f95236612dc7898819104a470caa690210ffe473c7f98edb0fba1cd4092923d1045480641285370a52470c3ff8ff2a25f450c8b588191ff22be4a93912f14ce4804233912722153a26ab2882aa2e70e347899172a41b48349c7d08d104a4f64409882b055613c47bd8815271e20847f894171d1148364158815236e209478f938f1042164c40b920d211a40047f485e328d246042018e4726c2208a7f4d00119ca3c4c8e153619ea20b849b04e899ea23a22800d3d909e2204a846c8150b264f64409908d105e13c4800508d902e20ac20f838907860f04906908d21ba3fa419b8331054a4ee46ff5001902a21c480052a390564c549515001902a20ac80093d91026164c40b938f104235149e7882528320cdc78f8ce5234a4fa478992f323863bfc90d94591bf20b5470a8f470e5e3e729f4c593102e20ac800881527b2204c9c788211a8a4f3c4129419234a3c7c6728f1325e6470c77f87ff26a63d449f45419902a4e3c41093d9102620aca0c91b70cb63b726fcc82b262a37e470153cf902a4dc41a8835906aa4f3c8168823265a57bc0128f8f1022142c289911aabdf36047899088a65b126425184cb265a3c4caf74d45902a40049c788211a8a506478f927f1e2651a293fd0010b3620ac6a282ab102a164c40b93d9102649fc724917f1fde3d44729849f2922154c05a8811203a453c02588230d723c2293fd001102a35142c98817283220ac15590dd104a49fc19b8ce529b6178ca2c8eed21120b54ae754db9e26470a93fc82b234a2052776d50102e5351640a938f1042351432d88249a8b20549c7882127b2204c4128d4510463bb48d9849919913bb61ac8eeca00333945978d87156e28e440a8593102e4984a8793d9137e166c4c793311d3251ec5158a4114be54745638f6915a23d8c8908f731026324c4158429083e0f741ec8c31104a328c95e950b2002269c8a1916b23ce3ad4561912b223a56fc6a2882324fe20845be865b19963b74a6d88111f66127c35686a51fde3fac233932714ce42b4a9d90b91e262afc89d91c3223e54a42e495452a62549caa84d4590261ac432b8fa120221b9c35f8f54a00320542cd8593102e20ac6729001004a351419d9507055a4674789807b28b2470a6a2d0011056324c20f83dd1946542c41284291b0e20542c9881724c228e42cd898f156e4f644098ce5165e208432d8edd29b6208c5d486b10a725096a1291c2a9b7166c40a8025105620941ec83db0b26205c67285392386172490d921910323f94a6d8d45201e51640518f4ea9b720ac98a908329b550962e488191ff22be421488251042196c5be92bd1862205c99889bf102640f46648dcf20ae12dc7f98eff134a14a430e8a67284940064158c93083e0f74651950b08524af44128c3107b2361c40a8593102e49842cd93311472263c55b93d9137e204c6728b2f1022127c800934f288e45f4533882317561184232927f10422df478993531c62470c68c8efb0b92174c25b932710322be484f89a51ff24c82800cd8727b2204c408849f1056324c20f83dd1946542c21492bd104a30c41ec8ce5165e2adc51c88150b26205c930950f137e166c4c793311d3251ec5158a4114be54745638f6915a23d8c8908f730d5a1a9435884cf104649fc4108b7d0cb63fac25a84b71b164c9c40c8af9134a40048568ea91c6e3fe47b7850d1d66442cadf8a67157e44ec6659527224a447c89b95452a71))))) (q (q (q (ReplayFast.packedGroup 6 0x391e7f891c30bc633945978d870b262b4455b8a39102a205c930950f27b226fc2cd898f26623a64a3d8a2b1482297ca8e8ac71ec63fe452c8eb5158644ac88e95bf211a20b4a00881309e232847b491211ee6324c4158f1f06760cdc8d28e472ad220845be8eff21c6208c5d5872f1996369c533953b157e44f488f8e712a8a54c4ae08b73216e2e1c5d191312bc243741cd8389071e331c41792bd0baa1ffc3f88f9d26a640fc70a8563254645f49ff92dd173a44648949133187242cc88b8b99170646c45b69527213e45ac232914310224ff4105807b297d4376846882d105620548e185e32ad21cbc78f91a51dfe0cdc810940121ba3e6ca1e83a7207e3f3c3f89212a1bb470c78f85e3211a20b440a882b234a3bfc6d395690e4e3fc4810940127b2204c278859321ba364481f8fe30fe2375441791b3084a4d226c8cc93211a32848e1882b1b0e205419b8f1f0bc620b48d28eff2ad21cbcaf08e4717563394597859315a22adc51c881724c2543c9ec89bf0b36263c9988e9928f628ac5208a5f2a3a2b1c7b18ff914b23ad4561912b223a56fc8718a672a762afc89e911f2a8a570419d8b7d102639c4a988b73170e2e8c8988f6922423dcc66590b710464a646d3872726e220847f8940109e2158c3be917d23664ffc6c885b11b6220bc95e87ff1f3a4d4c70a830f06160c4c951917125ba08cc5ce9119225244cc61c90b3222e2e645c18b6d213e119440880251fc936c66c895c11b4e2eac810940109e22b4440084250bba30c437393df0bc236c46d68fb523e612dc6c58e83134a44bc5ca9516abc331d4a85929d100257827f8d08d105a50049ec881309e220ac1568ff11041470e846882d19ca3c4c778508da11a40849ec881309e2339478991c2a11b4f6440984f1105642341b588910b26205440b8ce51e26470c728882129420cec0168cc71dda4d140d28d809ddb2054410802d102e40b46c04e51a7b2204c72884f11dda38c44124eed9e2633949ec88131ca213c46c391c3105642341b6836b11223e6c40a8593102e3bb490d8e6926a64a4441783892b8a52e417f94369cd3164c40b8815105642341b5921b205a33949ec881311223bb47348f1309e2470ca2c8389204e3e240568d80a8b34f6440986b1104650047a88ce50b26205440b882b211a0db44488f1309e2470c1b5882f28b20d64815521b99ca164c40b93d9102620ac7768e691e2613c48e1921b27c60e24663881906a2351a948c81326a61afc77d86c31eaa4a442b84d479ca2209432d882f1a8e4f6440984f1105642341b58f9b1b0e2054672903d0cee566490f88230d624d4c6e792011db63924a228172a43f20944178593102e20ac8468891243e4f6440984f126c23a22accc81309e2566424c85711b1a458281ec82527b2204c72884f1207a505c7a88e88a7c74f644098e511dda39a4415908d11224f8c412865b2886208c1a78e5110564234448881527c6164c40b93d9102613c437193df1ea23bda734cf1319ca4f644098e5109e2361c8e1882b211a0db41b588911f3620542c98f1f07364694ab48eff26e239a46a4921b269a1ffca0193531ea240aa734c825102e40b498a94b91cd2399c70a92190ae233a467a8fcf1ca6127ca4887311eee208a776cf1319ca4f6440984f1238620ac846836d06d6224440a85931dda3c7c1cd91a52ad23bfc4128ddf28ea4c54a5c8e1524323f3aa3acf1319ca4f644098e5109e2470c415908d06d6224440a8d4924364d342e487ff1032500c9a98f5120653bb62ae8f871e2633949ec881309e2470c415908d06d6224440a8593102e3bb428694751022208c0128f4d205a486c1a792b31ea2500481552b38b26205c40a882b211a224490f8f1319ca4f6440984f1238646cc9598fc51fe22092959c36b205a486c1b68cc7034a4aca776cf1319ca4f6440984f1238620ac846836b102a164c40b8eed06a20d6481688231b021ac4a2390de9ddb20544128593102e20ac8468eed1ea2500496f4eed8aba3e1c9ec881309e220ac846836b1122164c40b917d1fe239247768fc4a76b40449da4e318d5a38c2728cf13102a166c415908d1122394484282ab0b26205c6728d9d004a4194415908d06d6166c1558593102e2054448920d1c9639448429029105e48dc6ce8025243e0db47ff8dff079a166c6728edb199e41fc05985c9299d367640a8871246e2054415908d11223944814882f0b36164c40b908505560dac6728d9d1ea606ac8168f8f0166517c8e185c926893e3e09e88149ea74f64409923719ca164c7a9902109e2470a6cecd8727b2204c408849f211a3e6c6ce85710b26205c41588911ca220548428e4b06da453c0d781ad079a3d347c78823102a20ac84688911ca2421477a9029105e164c40b8e4b241a0dac6728edb1f3e516caee86d7271d36769ec8813093e48dc40a859b105642344488e51210a3bd4814882f1c96164c40b920d05560db41b58ce51f0e1434289850b1db620947ce8d9d1e9a41a401692ff229e06b44108da31db24dc47d395249b3b3b6c77a812f035640b48399345079605cc7d3813d1b3a40aa834c815105642344488e51205220bc289850b1f0e20947ce9237210a164c7a98f4d204200b483488211b4637c432d90d121b548de40a859b105642344488e51210a40a44178593102e) (ReplayFast.packedGroup 6 0x4f0c79e52c18426086496053d794723a9a9b5c2d126d54a3674c947b1d464a344e04e9b9f6e15ca946d28d22853af61099198a40b481475e8e9b27ad482e2cf908ca78716748464d1f9daa51cc68f914eaa872bdc40c954327862b1c7b18f6f2b7e3da47b28f7316ee38d440a8a3924c229048b5920a99cb3edc55b528d934e4a344d252cb96ea2db45c592caa11b4234650882d19ca2cbc6c38ab7147220542c9881724c2543c9ec89bf0b36263c9988e9928f628ac5208a5f2a3a2b1c7b48ad11ec644847b98813192613c4a0091c310322bdc99f8f6f228656fc8b591e71d6a2b0c8958f672a8a2ddcae08e351fe2209463a92cf105e423c85593c5234240fc80a94530e5e1efc5338823175654ec94c8abf227a39c4a988b7328da46cc729849f29223d54408955d016a048c94e937d22d244fc4108b7d04164f4c8a78b6d255e39ca8d9cce527b2204c2c98817102a4234416940109e2470c7f8882510324b3c41793c5207e46cc2d78f131de14f1641583891f36158c3be93c5230e10948d293b4a59f2064846882d28024f6440984f119ca172496787b71cae4e3c2b1877d1b1e1d6c3b086c31b721bb27f8cff11049470e41291c30bc640846728b2f1b0e164c5688ab71472205440b92612a1e4f644df859b131e4cc474c947b1456290452f951d158e3d8c7fc8a591d6a2b0c895911d2b7e42344169401102613c46508f6922423dcc649882b1fe2391c8db882f211e0e24a9990ab230e10947cd943d18ea30c48d0903f296e4054a2993710b66299c4118af92a764a647b38abf2a8a44f45bb8e711c6a54c470b8d9518461b9c9a987591ee24cf26cacbab0b6620bc40b8d951b9a47b47438d791afa369c3e68c6d23e644fc7418b95295a308499b83011ffd385ea00943d1f36408440984f11c2e345c68d8ff70dce4f7c6e790112a0636546e68f5523da3a1c8d993ff1aea369c3e687cf1b1a47bc8fc857123be1a2c8ee90daa36f391c7f891c31ff24234416940127b2204c2788ca11b0e20542c9881724c2166c9988a39131e2b4455b89bf1926339459792bd0b922be48db8f9b207e40543fb87f314ce504461886e726a64f1c410950b005a554c7b8541199ca2cbc9ec8813137e361c55b859315a2166c4c78a39102e4cc440a9261211a20b4a0091b71f3640545338e9928f628ac5208ff914b254ec55f913d1ce254c4a878a5f1d6a2b0c89591c30b922be47b3954516e651b4a298823253240fc3f987b50fee46843979371296e50f4a08951d158e3d8c88e95bf1ed244847b98b771c6a570485b8e471fe2178c81084f11942324c4158fc527fa345c68d8ff50622438478a91b2a7fb0e3c51c881524c2543c4df898f26623a64a3d8a2b1482297ca8e8ac71ec63fe452c8eb5158644ac88e95bf15f23d9caa295c1102654ec55f913d1ce254c45b9946d17462eac4118f6922423dcc5bb8e35216e4ff48a1916b2a4e46c47ff8dff255e3afca854fff9026062c7ff92b91f7d3f16846882d1b0e208c94c8bab28023e6c81f87f723424dc42e49021194220542c9881724c2166c9988a39131e2b4455b93d9137e204c6498ce5165e3f14187830b06263fd4a858d4d1a3639ec1c191e925ba2e848b18ebf2362549c8b591431e96453c96d8fcb23b551b65c48b8728da2db28b1c817011a565296ed2dd22c53c5640a838f1e2a20840168d812a9606948098fbe9e2b205432d8f151f6a12dc7df81a51b0200946d08efea36f50448e185d30baa17247238ff10bc63fe4846882d2802361c40a859b0b26205c9ec88131056461c90491b720be3f8c3d987f32a220c4c77e90e11042196c7f98f151dfe1cbc3e88da1004a333c7e555119c8e3fc48e19021211a20b4a0093d9102613c440a8593102e20ac3739353278e195c4108823005a54446c08fa31ca634740d281fb2366404ca8091cca0bf42346508c931fe246dc415918711263bd46c388150b26205c2cd8ce5165e2b4455b8a3924c2543c9ec89bf131e4cc474c947b1456290452f951d158e3d8c52c8eb5158644ac88e95bf1ed244847b98af91ece55145bb8e352b8242dc4169401102613c482f903f291a414453385630efa2eac77d953b22fa46cc9ff84b71b162afc4d2913d225e39c4a988b73236238945c48ba3222a4164a85511599ca2cbc6c3859315a22adc51c8815102e4984a8793d9137e166c4c793311d3251ec5158a4114be54745638f6314b23ad4561912b223a56fc7b395452b82204ca9d8abf227a39c4a988b731c4a2e245d1913123622e7c7b491211ee62ddc71a90b7211a328464983132a163bf44108b7d222a441489c912708ca427aa08cce5165e361c2c98ad1156e28e440a881724c2543c9ec89bf0b36263c9988e9928f628ac5208a5f2a3a2b1c7b18ff914b23ad4561912b223a56fc7b491211ee6470c2e48af91ece55145bb8e352b8242dc2e985d5257a391c7f8908d105a500440984f11942324c41588010ffe1fc4a08905f207e52349b8872f0eb2299c7cd85630efa45544118bab1f3a542c78a86e72a764824841917d23664ffc94c8e15061e0c2c1898abf1fea3bf489e882116fa39c433b953116e62e1c5d191311f7a2e7c88c9129226630e4859911717322e5496e92af1ba6380c7008209283d3ef65c191b116da549c84f916b08ca450c4088fbd27f9)) (q (ReplayFast.packedGroup 6 0x493e40b8d57295e206c937882d1fda20bc20f94691c0e208c91f865721a637bcae18e5914724f9c53385951e86270479e8ca3211e32448558c75293630c45978ff9159e1a0c33f867d131e2dfc927807300e201d455b8811212a142c9f59286a49f52bc33f8b7f10421a0c4c7867d240e205c6ab881b24de20b47f6882f083e51a47f38e07104648fc32b90d32b86396440a8a390b2a3d0cacf8f3d15f20f14a4d8c3119462cbc92788110a1648bc78d93990ab23cb48d18ec705ca0b44924524f82f205d45678d571ff2205c92a91fb138251ec9eb95d914ba299c8578ac91ec63dbcadf8ea51eca3dcc6f793e71456290452c953b158a44ac7b3954516ee38d47c3924f1922011c0b9952f02a2052c82e924116e22e1c70f924521b6366468194fb224e4254ac095e122164b549654e1f9c3e4b2476d8f9b246951a640a8e07104652bc40d926f105a355ca34882126ca3c7c19983391fce39649c18edb10e205caa34cd57295e206c937882d1fda20bc1e2841f2222205c2ca871129e219fca348f2d286634ba9b2d4af102e16547a18d572b3e3cf440d8fed105e44449b29383212605a46c4926f105a3a6ca4c83c50af256b403994e701ce49e46c150939aae567ca4c94af102e3cf440d926f105a3fb441783c52126516c7e0924b02c6039487d5383a95e381c4118657103649bc4168fed105e570c6ab959f2932205c79e83c5083e44442ca8fe7247e4e0c29e8fc1245e0394796538380760104a4c926f105a20bc1e28e9b1b1256b493c8fbb05ca0b4407380e501da481c8e780b902924e0c049809721ed4d96a578e071046195c40d926f105a3fb441795c31752205c2ca8f431382355cacf94991e7a328c847841f192242ac1e2949b18622cbc88893651fb63f9c72c923f21a637bc9f394331d3656b47a882e505a2362494a95a70dc649e433e916b156e01cca73812120da54bca268dff266a493c0828d31012e05d49359192a2d72be45678d571ff249548fd947b27ae576452e8a67215e2b247b18f6f2b7e3a947b28f7316fe332c51593f9131e450c8b58a4314b254ec562912b1ece5514ae090b72b02526455f913d226e54c4a368b73174644c4a848fab270602d2a84d1fb28f628ac8a1916b14862964a9d8abf227a44dca988b7f18ea4c34a848b6d2bc244fc5c181251eb6498c5cf9205040a4bf489c91092af950cea5788171aae165440d926f105a3fb44178e071046195cae18fe72b3e526420f83c50a7a3f04917920b1d8e033479682e501c2519a7edc8170b2a44446ab94af103649bc4168fed105e0f14acf8f4326ca381c41186572b862ea44e085cd29323cf4651908f083e32448558c75293630c45978acf0e121c445bf8a391fb650cc7c9898f28be3624836853f0a7a424c6c9857d24c638149258979144644fc8cf8eaf2a594d966ab949924de20b440b920705360a8c81a90031f8234be6c48fba9fb7299c51c871116fe52bc70388230cae206c937882d1fda20bcae18ba9102e16547a189c11aae567ca4c8f3d1946423c20f8c91215631d41e2949b18622cbc7fc9111159e3f6c1f382e505a20fac6978ab70af214f4849857d24c6492c511913f266e3a844c784f524f134be937882d05a20b94388882f078a01cca7381212a5e06746ff924f02e605d40bc81c51fae517cad39279266a51346988d2f012e464c9b291b89fb752bc40b8f3d1aae16547a1881b24de20b47f6882f2b3e52641e291112006031487d8fdb0af201cc7638fae9fb70574a2d50fb94721c445bf8709295e381c4118657103649bc4168fed105e570c5d488170b2a3d0c4e0959f0b9a355ca4c8f3d1946423c20f8c91215631d41e2949b18622cbc8888acf2b5a3cb47db8e9b0a7e14f46c985810afa3abc9318e0512f243ec511913f233e263ca964e079aae205c2ca94af1e86206c9378fed105a20bc20f83c522220b9c02783592b5a3cb4a7888211c0e3f6c78f8815200603140668f3f263a54f402782e7200602fc06483591f0e4df42868173029205e483d8edb24b64b0481a4fdb902e1654a57881b24de20b47f6882f083e355c1e2835905ce3cb4ad68fb72b3e44447ed85810ae94df6408807126f9567ea578ed6a2b70b9c02783592b7a456c79680c9017e53c4410829b263a086410981752b3d37766ee87291ce9567e0bc88309fdb52bc40b881b0b9e3c4c76b549ba95e206c937882d102e16542148421104a20bc3c2949b1fda4efcacf549b903620bc2e7949b21aa1b8436991c10eba46d27f6d4af103649bc4168817084220bc7f686d72b3d3fb6a5788170b2a206c937882d084220bc2e7915902123fb42148785102220948ab9111236a34d47ce508d86b23cb274dcf9b1d35337e78981771e7936266c485789aaf355c0bb8814a8db2dcca364e6d9cda349c66f80ba9aaf206440b8f131e79492697180b8a94700b4a5192489f730b9c7dc4d539aa6355a6ddcdbb21195536aa68824a417206c90584f51d894a3694693409aaf355c6ac508da11a57f29e4d3c910254dce9379372aa6f22a4a9b52b7a56e20b2af0d5e1104936163fe8d84a6d74dac4094d039a0a340aaded5bd102557c6af88812a1ab435441550a5a14a2092ae8d5d110353d767ae882cab2b173caca5209a41220aa9c6d38d103555d674c9574a11b165c8464f3d9036) (ReplayFast.packedGroup 6 0x4c34597882510363cf457c8ab7147249bc41695e51f720b749c68f5126ea263c16882e527f23a649e18f43138251ec7538ff92bb22b1c7b18f6f2b7e2dd45c58f691eca3dcc74a89a522860b9c41195c31a5238b45338dd7206234d48108fce9c5b2be4937882d104a57947dc82dd271a206c7a89375131e0b4417293f91d3251ec51c82e71752208c61893c3165e31d47169597227e0d5493191810a7a142c74d4d29a4de20b4af288251f724e34173882329460e4c694901f1bad465e716913e9a5334a4937882d232e473caaa8d631db641cc92091811a9a34b29e4c81b27863b1c937882d104a57947dc82dd271a206c7a8937527863d0c9e455d38b9e574aaf2c81b278657947898ec6abcb206c9e1926f105a579488892611e263d0c76f88110a1a54f40b695aca4c3205440d95e527864e347898f431dbe20444e08e0724c2430c412926f105a22547978f2d29e22084ad68fb719ca299c2108c31266244446488b2f18ea328c51c8ed500ea019c99b94b11e7a3ea4a9e95771dae482c9ab8ad10a2617242d385a30b42263ca069263211e2bdc4d38a5122864494aba8e1b21563a7c7b39285227e55147079542a963204440d93c3271a3d0c937882d104a52c4a7888211032079c9458d8122b643ac41194731d863c0c77a91faa5174a2c40c91e32482347c0a895aaa3f720647fc8a3924c2206c9e1938d1e86270492a91fb28f628ac5208a5903ce2be499b881124de20b441294b129e22dfc4108ce514ce30c49988c91165e31d46518d8122b643ac4118ba928e6195c93b8e0f1faa3a6c28590db248a498c6ee919f2096423c7c590ab232644fca8f925109ea263c94693b31d213f56a9b8fd49dab206caf293c3271a3d0c76f881124de20b444a90c3104a3cb4a7888212b5a444476a8faf1bb2383c78e953d10364f0c7a1926f105a406c41188250cae3bd4703850b21b648946ee904b1f1634cca0684f527b934ce9e18d33219e464a76fc0471dbd3cbe937882d2bca206c9c68e07112a430c41293c326e20d541a883591046195c40a94b1205a360478f92f2abcb430c9c6882524de20b4af288171aae0f14797902b1f363edc40d93c324de20b41ac92c91e263d0a964c823259241dca8a881124ee3c0ca9b55e5902a430c9c6882510364f0c93795e51eba3d24a788821281a3c4c9054d8390364f0c937882d1e263d0c90592cd1b0557969b88815271a2094937882d06aa0d441ac902d1046195ca518d811e3e4bca861d38d10362094937882d083e205486195e521123cbc81583af075a36ec1a88359102e208c816865729463602844d26f105a107caf28815271a20941e283c11aae40b483a937106b2208c32b94a31b023c4c8445075a872206a861d26f105a107c9c6882510320f14937882d1e5e0eb41d7836d205653fc40c8815103640cc1ac88230cae528c6c0902d218641d48ac932b206a05a4801532ba6e2205440d93c325e652743cd84f5265646baa26d35d2899375e40d93c31e2639ba9bac68326e95796937882d06d657926ecc82b1bb2375c3ba8f38a8ab3c7c8449455247d49be937881b02ee2052748c81715a249847485061a0c22092a05c82d083e0ceca0592b6a90b5214058515990364f0c8ac53b3a76620aa861d02d102e408486185cf19d6503aabbcf9b2aed4aee0bb8814a70f3e6c9c353c18a8e4f02a05c29d070e0efa693cd272815503e8168e03102e430ca075387a40e4e1a79acf131e69381e7038824a9cb381486d94e4aa2b011c0388fae9c0f3c4c70355379046195c29e9537248a38143509514a96352c4016882129e219fc32d92bb10460b9c8464e079c0e208c32b94af29462052a57d4af1c0e208c32b881b24de20b47f6882f2b86328c847841f192242ac63a911128d23e1c9278711104220548a6959f227e4a74931850b1022011c03894faa29b19f48a6559fa49e28e440a871116fe20843848f1f28d252bc70388230cae206c937882d1fda20bcae18ba9102e16547a189c11aae567ca4c8f3d078a526c6188b2f1ff244445678d05131e341c28590db0a1a4914533904b1bee413435095af29ce2adc9eb8a2127d61104222918ea9cf206c937882d00e6539c7638d829a0f206c937882d1022011c0388ec727913416a57920aa7af355c41783c5293233ac55b8b7f10423e1c7fc8acf102e4f5c6828d0700ea0b9415192391a063c0486d850d1c42299c7018ea11846534c6a992d927d545363bb92770d52453440893ab00e253f29ebcacf15f2355c7fc881724aa47eca3d93d72bb23a947b28f73156e2b1c7b18f6f2b7e332c7c38a5d212a56048a18e9f1482296475a8ac322563d9caa295c12a5a38b45118f0114ce15f41aa850d21e648d4408552d956e54b4a74919f1dd6299a927d24f295e2cbc40b8f3d15f22b3c6ab8ff924aa47ec2ca8f43138251ec9eb95d914ba206c937882d1fda20bc70388231cb2299c8578ac91ec63dbcadf8ea51eca3dcc32b95c3247e434c6f793e71456107ca348fe7102a28e45208a592a762b148958f672a8a2ddc71a8ba92b3e1734651908f192242ac1e2949b186244448d58fd1235a161c3c485811e361ddc2b58f2d12f2489486d8d9924163b1c7628ab705ca4edc4089127131e13dc55f958100e23dac89e92651fae44dcaf080cf2a6253ec8cd8b7d2451))) (q (q (ReplayFast.packedGroup 6 0x4a8c70a94551b0200b441095b72a9a49127f3d49524de20b42158f1328863f9c40c5443a8864e327f3d26f105a52542158f131e86400c6e1881510e23f9c91d95649e87206c9e18f429fcf20544388f13292a49bc416842b06aa0d447f3938d216b2054a4a8825216a381aa4ad49525764e32750c13d16fa28e45108ea0a92b2054a4a817710355256af2882f292a205c2ca88150b9e3c4c0bb8e6ea92b3c4c937882d104a52547a882dd26ba3ee494494730dc54a26a4a881502ee206ca2f84f52511525640a8177104a510c40c8871292a49bc416902b29fe40cc85a8fe6a51320540bb881b27862094a4a926f105a0b9c168935d1f72208ca0694a3104202cc9448711270d52566e188152bca20bc937882d292a3d4416e82e705a20f841f2882326ba482c40d944327862064a398871104a4dcc7dc93b12946503405980bb104203b47d5871102e60a7469281bf038e39847e45473902a481c33f868328e64bd4410520b82ee2052a4ac815292a05dc40d5495902a49bc416949506aa0d44412902d251220840168d811e3e3f9aa4ac815292a05dc9055495902a05dc9e1949524de20b47a38f49102a3b5c83a9219281a347c4108fb11049370e6e1881b2bca20bc6eb85c91032173c40b8f1324164f0c763938d1e864dc440a926f105a51ac410940d1a160b441e6936b1b0605c47964dc382ee20529b8d371102a05dc293852522222054af2882f24de20b440d8dd7271a482ca218dc327863d0c703881928be3624412873b1046013cade936b01325034a398fc710421c449de5371a576206c9e18f131e86209440d95e5105e375c2e488190b9e205c9e18f13292a482c9b8881524de20b497d8f9b28724b34a788db6a887206caf2882f0b923b5a830d24520c146063fc91aaa70f4e1c8c055e5a576205440d882524de20b4af28fb9271a0b9c41194a305ba3d449ba82d128860f1440c8d5726ba3cfc70880bb281a51cc0388fab10424edc4088e191a460a7438885fd22ca46ac6b58cdf1b5637b43fe8e7f23e23a12a21d26f105a2094af28fb905ba4e3440d8f5126ea510c903867f1042426ca26909b2a6e4e34a21867f1042481cae8881b104a49bc41695e51f720b9c41194a305ba3d449ba82e505a24f0c40b8e072792011c073881101724ba478192e329ee173c86a8d9b29b24dc483054f7a4de20b4af2881b05a20b946eb902129ed426e9c694430cfe2084937882d104a57947dc82dd10363d449ba82d110c203b4a068e07279154de9c694430cfe2084903926f105a2094af28fb905ba206c7a89375289a4e34a2187990f3a1e8c41287090e1a19fc410867d240e574440d926f105a57947dc82e71046528c16e8f5126ea0b9416893c3102e381c9e4804701ce204405c953725c6426c81085cf29ed510e40d926f105a579416e82e710462094a218fb9276e3d449c693b12ba2528c9ba82e505a24f0cabf8e5322224fe473692770936547c77d948523563bd4a1b8f3ca90b2064937882d290a02c46939467232a4e1c0b19180a7f355fc8888e5324de20b441295e51f72206c9db82dd05ce208c7a8938d27620b4417293f926ea263cae8881924aa450c7fc8af914724f0c65187110e1a53244108c91281a205c56793c9008e204493b951f1b0a423c85595811e3a524c8515581a4de20b4af282e5271a0b9c4118047102249dcac0881b05ba2094a2189c11f763ee47a89375131e0b449fc8e991d462ea46188b2f18ea3e6c9df94d91efe2adc1aa8a67253a465aabfd26f105a2094af28fb910364edc16e82e710463d449c693b126ea0b9416893c32afe1c44410940d102e381c9e4804701da204497492772a3e3f44761816929b13f469e19493214555fe937882d104a57947dc881b276e3eec16e82e710463d449c693b126ea0b9416893c31cda49dc781957f2a3e2084a0688171c0e4f2407692e91fa246ac73093bf29b23bd469a93712bcd39b640d926f105a579416e82e7104620947dc8f51271a4ec4a51937505ca0b444088123008e01c4736557f904a206c937882d2bca3eecae882e5278655fc2858d89278214f46b4557fa4de20b4af288251f72206c9db938d05ce208c93b85fd1e063eecae88f51278655fc7038f1b0f6253649b88fe7209a42946e285e71bee432c6e04f1b904620947818f131e3555fe937882d2bca0b9c4118825271a3c0c40d8fbb09da13dc16e8f5127623ee4a51937505ca0b449e1935d2afe503405d80b3053a45946b58073235637b478d94e5248a14d481155d190362094937882d2bca3ee49c682e71046528c16e8f5126ea0b449e195d11e6a4444703841f26ba3cfca0680bb28e6208403980711f761c4440884f7235645949f685fd09da37b46b594e5248a408e811904c9e6b206c412926f105a57947dc938d05ce208ca5182dd1ea24dd41688f3526ba3cf481085c91e623cfe43093b1240e02d2798c0bb01663cc47d54f3da71a3c4c76b4f3599be205a9e4cf1310362094937882d2bca3ee49c682dd1ea24dd416893c32792394c43080e100e601c40338fab281a204440b8f35104a206c937882d2bca3ee416e938d1ea24dd4168940d102e3cf46ab8acf1e7e0b9499b82e71046570ca5193c31946423c98690ab19220ceca0583871b0202cc1b592a7013a34acae991a723224f04a8c530d96fe) (ReplayFast.packedGroup 5 0x5254937882d0856206c9e18825085222446e188152bca20bc7898871288620647f38f5105ce0b4417283eb07b63ee441190cf02e6052c0a893152aca517c9bb958d0dc6569c2e787ff102e48fcaab87a324115596ab2926f105a3f9c1738823292a20947dc82d11ea22054215881b08524e3470394a326ea38429c6d49524de20b4215938ca19f5254937882d0856206c7f383db1e26510c9e1815b01ca433c8e75565a4de20b4a4a842b07664e327f3d49524de20b42158f13288620647a1881b278657944178fe702d255941e6958507460a9414e954f1bfe02acaca9376ab0b5254937882d08563c4ca2188191fce05a4ab283cd009e208c0238e492b0a4e34a4a926f105a579441788212a9a209432b8811102a10a48888e072b8649dca518ddd242219fc86d8e051c224aaca2f9274ab0b5614a4a926f105a10ac789944310323f9c0b49565079a209402788230cae00ec7a1881502f221c440d93c308525794417833b22ea517c430810326ee563492b85cf102e062c95183a524be496c6ff914f28e63de4372900d0d923af292fd495074a5614937882d08563c4ca21881724be205419d88191fce05a4ab283cb104a013c4118657007605e40ba88712bca20bc81690b5249a380c77f909d042a451a951d49524de20b42158f1328862064ac28f4310364f0c8ba945f2b1a218492b95e5105e4ddc2e788170316205419d8fe702d255941e683cb009e208c438889124124a8c92d8dfea2eb205419d949524de20b4215881b005a5614789944310323f9c0b49565079a3d0c9e188912bca20bc8ba80751f5646648c3920919ae205c27a85cf29394666a4a926f105a10ac40d8f13288620647f381692aca0f347a1958522ea3eac03a8825009e208c32b803b102a05e49e184292bca20bc70383a5281a453c27a86832b1a527437285cf0d923de48cc8e0d04264032ac2d49524de20b42158f13288620647f381692aca0f341e58825009e208c32b80471022205440d93c32bca20bc06c80df2b0a07040e48e1d1c0e0e94a518e11017a13d4908914f293a48e42e7910e9c3b5254937882d08563c4ca2188191b863f9c0b4956503922054438881b1122037c0ce8ab72b0a03641e683cb009e2ea44118ff91e862704af2882f257a4f0c2148c31165e299c6518c932a16387440b8acf0b9e527427a898f2b0e3a840584e1da92a49bc416842b28862064ac280df01b2209402788230cae011c4088891102a579441792a31c3a0cdc904903524722084aa68f8d0a1648949194f8d809e208c0238e49102a52548888f8d20b602c2951d49524de20b44128657102a2244af2882f205a)) (q (ReplayFast.packedGroup 4 0x206c9e193dd10294b1640c94951fce20ac703926f105a2054a39935d0cfe208434192071c224b141e690eb1e5a571c6c051ab9ea2195c8d58f131dfd4fb6928881b27863f9c41594952222579441793ed201146aeaf2882f1ea24bcc32b94951fce20ac8d5878120c2494440d93c323061ddc3c1911124de20b43fd87f922b24edc95e950b1dbe386c4088e010a1615246c4925110363f9c41595e5105e52548d587fb22b24af476f88112786460c3bb87831c36380421a850b1c2a3d44888881524de20b4804918110320c3418795f1079a392479692ab231241cc1998820aa173c4ca8552bda8be04248c0550b9fce20ac92895e5105e52548d587fb22b227043a5881b2786460c9378ca31922542c7a888150cae528c7038b2f257a370c53394431e864ddc8e094b310322be427684f709ea2adc92a8ff9281a3844ad995a49e8749447a1881b27863f9caf2882f24de20b48d587fb0ff24ddc9db8edea5e73d4432b8fe710561c3439892f2a4a305dc40a51819ea23f9caf2882f230249427a8cf51102a3c4c0bb881b2786475a7a8cdc31046013c937882d06b20b9ca4a8fe71056381c40a95e5105e3d449e190210b9e172440c8f1302ee21c40ba81791e8605cc80180cd038a07347958f2d19a251cca798fc89ea320540bb881a9fcf) (q (ReplayFast.packedGroup 3 0x4f727a8cf511fce20ac928881b102a195ca5191110e222084af292f324de20b4a4a8e071e3e3604097813720e63b7ca0684f527b95796928881b09e24f72979cfe71056444438492f31ea2195caf2882f1f3a4914789904a9dbf3d447f3882b24a2206c937882d05a23b7c40892771c364f0caf2882f0a164fb440c83cd21ce3cb48278ed2a2233d447f3882b24a2206c40a86572946525470393c3222249bc41691ab240e1a0ca39935d27ba517c2788edf1c2243044088e1b250a418470a850b27da15249628572a0c346ac9ee86d125e63d4432b925110363f9c41595e5105e3e748308eff0f02179c8da53dda4a2) (ReplayFast.packedGroup 0 0x2576206c7a893c31e264aec7624f5189e2204c4128f5128be)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x10000000200000000102001000000000000010000000000001102200002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10000000200000000102001000000000000010000000000001102200002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x10000000200000000102001000000000000010000000000001102200002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 45, 49, 56, 60, 112, 168, 181, 188, 225, 256] 0x10000000200000000102001000000000000010000000000001102200002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 24 ≠ false
    have hv : Q7.OrbitH7.ext p d 24 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 23) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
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
  · change Q7.OrbitH7.ext p d 84 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 19 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 90 ≠ false
    have hv : Q7.OrbitH7.ext p d 90 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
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
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j9.mp hpred)
