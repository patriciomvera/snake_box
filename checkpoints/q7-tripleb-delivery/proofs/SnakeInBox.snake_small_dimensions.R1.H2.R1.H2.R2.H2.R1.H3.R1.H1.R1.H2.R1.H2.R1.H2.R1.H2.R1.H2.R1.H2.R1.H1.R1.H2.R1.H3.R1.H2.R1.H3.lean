import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x2023e460881)) (.fork (leaf 0x16625c49883) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x12c8a8)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xbcd722e2)) (leaf 0x17e2c45782f)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x124e42274)) (leaf 0x1d6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x20238440861)) (.fork (leaf 0x16a2a4528a3) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x133836)) (leaf 0x1b235462855))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xdb5af24a)) (leaf 0x1822e45a839)) (.fork (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x13e675282)) (leaf 0x1e23b4758cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1b62744d893) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x1005f93f0)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0xcbd9031e)) (leaf 0x16a2cc51833)) (.fork (.fork (leaf 0xf61dc3a873) (leaf 0x133e604be)) (leaf 0x3d8770e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ee39c6b8c7)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x115623444)) (leaf 0x1b23544c859))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xe5dc4250)) (leaf 0x1aa324628c3)) (.fork (.fork (leaf 0x19626c45883) (leaf 0x14585a)) (leaf 0x3e87b0f41e638869072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(prev h 3 5 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 33 3 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 40 5 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(prev h 22 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [90, 81, 25] (by decide))⟩,⟨⟨(up h 57 [58, 59, 61] (by decide)),(prev h 37 5 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(inc h 15 3 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩,⟨⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 44 0 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x2102202402803004)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x14c868))) (.fork (.fork (leaf 0x109147) (leaf 0xfb5ef25c)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xc4581300)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x12c651278)) (leaf 0x1d2394628a5)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x2bb))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x110e1a268)) (leaf 0x3d86f0d81ae3484b056))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xe05b9370)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x144e82502)) (leaf 0x1e23bc758e7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x7a0ec1682b)) (.fork (leaf 0x17e27c4d897) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x105e04406)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x123816)) (leaf 0x1722dc4b837)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x140850)) (leaf 0x1f23a473869)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x11a804)) (leaf 0x3542e8570ac1562884502a)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x138840)) (leaf 0x1be36c6b8cf))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x12a824)) (leaf 0x1ce33c648c7)) (.fork (.fork (leaf 0x15e27c4780f) (leaf 0x15369f28e)) (leaf 0x1f23dc738d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(inc h 21 4 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(prev h 5 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 35 4 (by decide))⟩,(up h 114 [116, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 27 5 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(prev h 42 4 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 85 [86, 87, 81, 93, 69, 21] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨⟨(up h 71 [79, 87, 7] (by decide)),(inc h 46 5 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x5a034)) (.fork (leaf 0x16a2744a815) (leaf 0x14b866))) (.fork (.fork (leaf 0xca13424845) (leaf 0xf75e725a)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xc0d7a2f2)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x128649276)) (leaf 0x1e639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1da3345688d)) (.fork (leaf 0x1ca2d452825) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x10de14426)) (leaf 0x1ee3646b8d3))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xdd5b3364)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0xfe1ec3983b) (leaf 0x141e7c284)) (leaf 0x1da3ac5686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1422744d895) (leaf 0x150870))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1035ff260)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x122814)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0xf61cc31853) (leaf 0x136e6627e)) (leaf 0x1f23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1de3ac738e3)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x118e2a26c)) (leaf 0x1ba36c6a85d))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xe7dc838e)) (leaf 0x1ca354668c5)) (.fork (.fork (leaf 0x15a2744680d) (leaf 0x1468dc)) (leaf 0x1ea3cc5a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 20 3 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 34 3 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 26 6 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(prev h 12 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 61 [63, 57, 29] (by decide)),(inc h 41 5 (by decide))⟩,(up h 118 [117, 86, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 57 [61, 49, 41] (by decide)),(inc h 38 4 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 29 7 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 15 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 122 [121, 90, 58] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x14620c11803)) (.fork (leaf 0x1722844c889) (leaf 0x14d86a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x12f8ae)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0xc7d8830e)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x13065927a)) (leaf 0x3d0760e81ca38862064)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1622bc568ab)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x11361f26a)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xe35bf24e)) (leaf 0x1fe2fc5789f)) (.fork (.fork (leaf 0x19224444809) (leaf 0x1448d8)) (leaf 0x1de39c6786f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1722dc1c837)) (.fork (leaf 0x14227448821) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x10960b264)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x124818)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x13b66f4dc)) (leaf 0x1d638c6586b)))) (.fork (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0xb7d68236)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x1398c2)) (leaf 0x1be35c4f85f))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x12b826)) (leaf 0x1a232463889)) (.fork (.fork (leaf 0x1a224446889) (leaf 0x157ea8290)) (leaf 0x1ee39c6b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 36 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 119 [115, 103, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 25 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(prev h 39 6 (by decide))⟩,(up h 117 [113, 101, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(inc h 2 2 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨⟨(up h 72 [70, 68, 104] (by decide)),(inc h 47 7 (by decide))⟩,(up h 123 [115, 107, 59] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x87)) (.fork (leaf 0x16a2744c895) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xf55e3258)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x11d88a)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x126645274)) (leaf 0x1d639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x2023e440879)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x10ce12422)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xdc5b1360)) (leaf 0x17a2ec5983b)) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x1428d4)) (leaf 0x1da3ac728ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1b62744d81b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1025fd260)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0xcdd94242)) (leaf 0x10f1b3)) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x134e624c2)) (leaf 0x3d8770e81ce38853066)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ba36c6a8d3)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x11762726c)) (leaf 0x1c23746d8d5))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xe6dc638a)) (leaf 0x1ca354628c3)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x14ce92522)) (leaf 0x1ea3cc728d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 19 6 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 33 6 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 26 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(prev h 12 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 23 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(inc h 8 4 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(prev h 37 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 29 4 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 15 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(prev h 44 6 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1422644b889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xa212422809) (leaf 0xfc5f13e0)) (leaf 0x1da3346284d))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xc658523e)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x13d84a)) (leaf 0x3d0760e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1ea3945a8a5)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x111e1c268)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x12789e)) (leaf 0x17e2dc5789f)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x145e84506)) (leaf 0x1de3ac7386f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1622bc1882f)) (.fork (leaf 0x14227c4e821) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x10760740c)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xd55a3246)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x13a66d4d8)) (leaf 0x1da3ac7186b)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0xb5d64234)) (leaf 0x1da2b45282d)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x11ee36270)) (leaf 0x1be36c6789f))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xeddd4254)) (leaf 0x1ce35c638c3)) (.fork (.fork (leaf 0x14224447889) (leaf 0x1488e0)) (leaf 0x1ee3cc6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 21 6 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 6 3 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 36 0 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 27 7 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(prev h 42 6 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 24 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 10 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(prev h 39 4 (by decide))⟩,(up h 117 [118, 113, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(inc h 1 5 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 31 5 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 17 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x6a054)) (.fork (leaf 0x1ae27c4b893) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xf95eb25a)) (leaf 0x1d636c678cb))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xc2d7e23c)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x12a64d276)) (leaf 0x1da3a4728c5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ea3545a895)) (.fork (leaf 0x1131a5) (leaf 0x2b3))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1348b8)) (leaf 0x1be35c63897))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xdf5b736c)) (leaf 0x1fa2f45a89d)) (.fork (.fork (leaf 0x1021fc3d86f) (leaf 0x142e7e284)) (leaf 0x1fa3b4668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0xda19416825)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x131832)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0xd1d9c244)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x137e6827e)) (leaf 0x1e23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0xb1d5c2b6)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xd219422825) (leaf 0x11ae2e26e)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xe9dcc252)) (leaf 0x10e1c5)) (.fork (.fork (leaf 0x15e27c4788b) (leaf 0x150e9a28c)) (leaf 0x1fa3d46a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 20 7 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 34 7 (by decide))⟩,(up h 114 [116, 118, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨⟨(up h 63 [64, 61, 55] (by decide)),(inc h 41 7 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(inc h 9 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 38 6 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(prev h 0 4 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 30 4 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 16 4 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩,⟨⟨(up h 71 [69, 79, 87] (by decide)),(inc h 45 7 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x15222414809)) (.fork (leaf 0x13e2744d88b) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xd613425843) (leaf 0xff5f725e)) (leaf 0x1be33c6384f))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0xc9d8c240)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x1021c437851) (leaf 0x132e5e27c)) (leaf 0x1ee3bc748e7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1ea3cc5a8b3)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x114621440)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xe45c124e)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x14968b288)) (leaf 0x1ea3cc71873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xea1942a845)) (.fork (leaf 0x15629c51883) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x10a60d264)) (leaf 0x1e636c698c3))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xd8daa248)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x1418d2)) (leaf 0x3b8760eb1c43285506a)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xb9d6c236)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x122e3e272)) (leaf 0x1e639c728e3))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0xf15db256)) (leaf 0x1b232462889)) (.fork (.fork (leaf 0x340580a012223846010) (leaf 0x15a6ad292)) (leaf 0x110a1f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 22 5 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(inc h 37 3 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(inc h 14 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(inc h 43 6 (by decide))⟩,(up h 121 [122, 113, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 25 6 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 40 1 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(inc h 2 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 32 6 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(inc h 18 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 48 5 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x85)) (.fork (leaf 0x1a62cc49883) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xf45e1258)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xbdd742e6)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x125643484)) (leaf 0x1e6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0xf61cc35863)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x185703604))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x10c611266)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xdbdb035e)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0x1021e43b869) (leaf 0x13f677282)) (leaf 0x1fa3b4758e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0xba1540e815)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1308b0)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x121892)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x1346614c0)) (leaf 0x3d8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1da3ac668cb)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x1368bc)) (leaf 0x1b634c6589b))) (.fork (.fork (.fork (leaf 0xf60ec1581b) (leaf 0xe65c5388)) (leaf 0x1aa334628c3)) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x14c69128a)) (leaf 0x1f23d4798b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 19 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(prev h 3 7 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(prev h 33 4 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 26 3 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 60 [59, 64, 52] (by decide)),(inc h 40 7 (by decide))⟩,(up h 118 [117, 114, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(prev h 37 6 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 61] (by decide)),(prev h 15 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(inc h 44 5 (by decide))⟩,(up h 122 [121, 124, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x2402803004003004)) (.fork (leaf 0x110197) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xb212423809) (leaf 0xfbdf025c)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x11f80e)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x12d653278)) (leaf 0x1da39462865)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x2bf))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x11161b268)) (leaf 0x3d86f0d81ae34863056))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xe0dba372)) (leaf 0x17e2ec5783f)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x145683504)) (leaf 0x1de3ac738cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x152874))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x106e06262)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xd45a1246)) (leaf 0x17e2dc4b837)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x139e6c280)) (leaf 0x1d239c54869)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0xb4d62234)) (leaf 0x1da2c45682d)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x11de34270)) (leaf 0x1be36c6b89f))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xecdd2254)) (leaf 0x1ae33c638c3)) (.fork (.fork (leaf 0x19e2bc4780f) (leaf 0x1546a128e)) (leaf 0x1ee3cc738d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 21 5 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(inc h 35 6 (by decide))⟩,(up h 114 [118, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 27 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(prev h 42 5 (by decide))⟩,(up h 119 [117, 115, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(inc h 10 3 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 39 3 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(inc h 1 3 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 31 3 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 17 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨⟨(up h 71 [87, 103, 7] (by decide)),(inc h 46 7 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x5d03a)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xca15426845) (leaf 0xf85e925a)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x11e80c)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x12964b276)) (leaf 0x1e63ac718a3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x17a2d44e895)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x10e615428)) (leaf 0x1ee37c6c8d7))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xdedb624c)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0x104a07) (leaf 0x14267d284)) (leaf 0x1da3946686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1422741081d)) (.fork (leaf 0x1422744d81d) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x103e00260)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xd0d9a244)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x13766727e)) (leaf 0x1d239c728a9)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0xb0d5a2b2)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x1378be)) (leaf 0x1fa3746d89d))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1298a2)) (leaf 0x3883906a0cc19031442044)) (.fork (.fork (leaf 0x19e27c4888f) (leaf 0x14fe9828c)) (leaf 0x1fa3d4728d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 20 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 34 5 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 26 7 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(inc h 41 6 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(inc h 23 7 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 9 3 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(inc h 38 5 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(prev h 0 2 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨⟨(up h 71 [72, 79, 103] (by decide)),(inc h 45 5 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x12222408809)) (.fork (leaf 0x1b22e44c889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xfedf625e)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x120810)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x13165b27a)) (leaf 0x1ee3a4738e3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1de3ac578ab)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x113e2043e)) (leaf 0x1c23646b859))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xe3dc024e)) (leaf 0x2023045c8a1)) (.fork (.fork (leaf 0x19226444809) (leaf 0x148e8a288)) (leaf 0x2023c4768e9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0xba15426845)) (.fork (leaf 0x1c22844e821) (leaf 0x154878))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x109e0c264)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xd7da8248)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0xf21d432855) (leaf 0x13be704de)) (leaf 0x3e8760eb1c43285506a)))) (.fork (.fork (.fork (.fork (leaf 0x103125) (leaf 0xb8d6a236)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x121e3c272)) (leaf 0x2023846c8a1))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xf05d9256)) (leaf 0x1d232463889)) (.fork (.fork (leaf 0x1a228448889) (leaf 0x1498e2)) (leaf 0x1ee35c5b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 22 4 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 36 7 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 14 6 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 43 5 (by decide))⟩,(up h 120 [118, 116, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 25 5 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 11 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(prev h 39 7 (by decide))⟩,(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 1 (by decide)),(inc h 2 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 32 4 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 18 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 123 [107, 91, 59] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x5602c)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xca15422843) (leaf 0x12d82a)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xbfd782ee)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x13b846)) (leaf 0x1d639c71863)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xe615429813) (leaf 0x10d613424)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0xdcdb2362)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0xfa1ec3983b) (leaf 0x14167b284)) (leaf 0x1fa3b4758ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1b627c4d88b) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x102dfe260)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xced96242)) (leaf 0x1ea2e45a8b3)) (.fork (.fork (leaf 0xf61dc39853) (leaf 0x13f8ce)) (leaf 0x3d8770e81ce388630a6)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1d239c728e3)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0xe619431843) (leaf 0x117e2826c)) (leaf 0x1fa3746d8d5))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xe75c738c)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0x19a2b44888d) (leaf 0x14d693524)) (leaf 0x1ea3cc6a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(prev h 4 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 26 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(prev h 12 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 61 [62, 57, 29] (by decide)),(inc h 41 4 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 8 6 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩,⟨⟨(up h 57 [59, 61, 41] (by decide)),(pinD h 38 1 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 29 5 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 15 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(up h 70 [72, 86, 102] (by decide)),(prev h 44 7 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x11620c05803)) (.fork (leaf 0x1b22644b889) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xd214424809) (leaf 0xfcdf23e2)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xc758723e)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x12f65727a)) (leaf 0x3b0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1de39c578a7)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x13583a)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xe2dbe24e)) (leaf 0x17e2dc5783f)) (.fork (.fork (leaf 0x13224444809) (leaf 0x146685508)) (leaf 0x1de3ac678af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0xee1cc1b833)) (.fork (leaf 0x1822844e891) (leaf 0x153876))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1328b4)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xd5da4346)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x13ae6e4da)) (leaf 0x1de3ac658ab)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xb6d66234)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xe21a432849) (leaf 0x11fe38270)) (leaf 0x1be35c6789f))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xee5d53a8)) (leaf 0x1ce35c63847)) (.fork (.fork (leaf 0x1a224447889) (leaf 0x156ea6290)) (leaf 0x1fe3dc6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 21 7 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(inc h 6 5 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(inc h 36 3 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 14 4 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(prev h 42 7 (by decide))⟩,(up h 119 [117, 103, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(prev h 10 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(prev h 39 5 (by decide))⟩,(up h 117 [119, 101, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 1 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(inc h 31 7 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 17 6 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩,⟨⟨(up h 72 [71, 68, 104] (by decide)),(inc h 47 5 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x72064)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x12e8ac)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xc357f2fc)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x13c8c8)) (leaf 0x1ea3a4728c5)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x2b7))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x110619268)) (leaf 0x3d86f0d81ae3184b056))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xdfdb836e)) (leaf 0x1822fc5b8af)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x143856)) (leaf 0x10e1ed))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x7e0dc17827)) (.fork (leaf 0x17e2844f89b) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xde14427847) (leaf 0x105603262)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0xd259d338)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13866927e)) (leaf 0x1e23a473869)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0xb2d5e2ba)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x11be3026e)) (leaf 0x1fa3746689d))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xeadce252)) (leaf 0x1ce324638c3)) (.fork (.fork (leaf 0x19e2bc4788b) (leaf 0x1478de)) (leaf 0x1ea3945a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(prev h 5 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 114 [116, 122, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 27 4 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 42 0 (by decide))⟩,(bitC h 53 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 79 [80, 77, 95] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(prev h 9 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 38 7 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(prev h 0 6 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 30 6 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 16 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩,⟨⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 122 [114, 90, 58] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0xba1340e80d)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14e86c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xffdf825e)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0xcad8e240)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x1021c434831) (leaf 0x13365f4bc)) (leaf 0x1de3a4738a7)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1be35c678c7)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x114e22442)) (leaf 0x1b235c4c859))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x128820)) (leaf 0x19631461883)) (.fork (.fork (leaf 0x13623c45883) (leaf 0x149e8c288)) (leaf 0x3e87a0f31c434859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1a233c2884f)) (.fork (leaf 0x1662ac51883) (leaf 0x15587a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x10ae0e264)) (leaf 0x1ba3646a8c5))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xd9dac248)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x13de74282)) (leaf 0x3e8770ec1d63886506a)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xbbd702de)) (leaf 0x1de2c4578a7)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x13a844)) (leaf 0x1ce394718a3))) (.fork (.fork (.fork (leaf 0x1021041f831) (leaf 0xf25dd256)) (leaf 0x1b234464889)) (.fork (.fork (leaf 0x13625449883) (leaf 0x15b6af292)) (leaf 0x3f47d0f41d83705e07c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 22 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 56 [52, 64, 24] (by decide)),(prev h 37 4 (by decide))⟩,(up h 115 [116, 119, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩,⟨⟨(up h 69 [71, 65, 77] (by decide)),(inc h 43 7 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 25 7 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(inc h 40 4 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(prev h 3 3 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 18 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨⟨(up h 73 [74, 77, 65] (by decide)),(inc h 48 7 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x5)) (.fork (leaf 0x16626c49883) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xf3de0258)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xbd5732e4)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x125643274)) (leaf 0x1d6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xea1cc32863)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1338b6)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xdbdb024a)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0x10c177) (leaf 0x13ee76282)) (leaf 0x1e23b4758ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0xde13c1780f)) (.fork (leaf 0x1b62744d88b) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x130830)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x121812)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0xf61d439853) (leaf 0x13466127c)) (leaf 0x3d8770e81ce31853066)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1a233c668cb)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x10aa13) (leaf 0x13683c)) (leaf 0x1be36c6589b))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xe65c5250)) (leaf 0x1ca324628c3)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x14be9028a)) (leaf 0x3e87b0f41e6388690b2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 19 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(prev h 3 6 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 33 4 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(bitC h 58 0 5 (by decide)),(inc h 40 6 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 57 [58, 61, 41] (by decide)),(inc h 37 6 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(pinD h 29 0 (by decide))⟩,(up h 109 [111, 101, 77] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(inc h 15 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(inc h 44 4 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x610a212422843084)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xa212423809) (leaf 0xfb5ef3dc)) (leaf 0x1d636c6584b))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xc4d82302)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x12ce52278)) (leaf 0x1d239462865)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x2bd))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x110e1a432)) (leaf 0x3786c0d71a43184b056))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xe0dba24c)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x145683286)) (leaf 0x1fe3bc758e7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1be27c4d88f) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x106605262)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x123896)) (leaf 0x16e2cc4b837)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1408d0)) (leaf 0x1d239c64869)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0xb4561234)) (leaf 0x10d1ab)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1388c0)) (leaf 0x1fe37c6d8d7))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x12a8a4)) (leaf 0x1ce35c648c7)) (.fork (.fork (leaf 0x19e27c4780f) (leaf 0x153ea028e)) (leaf 0x1fe3dc798e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 21 4 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(prev h 5 7 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 35 5 (by decide))⟩,(up h 114 [116, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 27 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(inc h 42 5 (by decide))⟩,(up h 119 [117, 115, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(inc h 1 2 (by decide))⟩,(bitC h 20 1 0 (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨⟨(up h 71 [79, 103, 7] (by decide)),(inc h 46 6 (by decide))⟩,(up h 123 [121, 127, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x5b036)) (.fork (leaf 0x16e27c4c897) (leaf 0x160eba296))) (.fork (.fork (leaf 0xca15424845) (leaf 0xf7de825a)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xc157b2f4)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x128e4a276)) (leaf 0x1e63ac718c3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x10e615266)) (leaf 0x1be3646b8c7))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x12681c)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0xf61cc3583b) (leaf 0x141e7c4f6)) (leaf 0x1da394668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1422744d88d) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1035ff3fc)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x122894)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0x136e664ca)) (leaf 0x1d239c728c9)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ee3cc738e3)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x13783e)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x129822)) (leaf 0x1ca35462845)) (.fork (.fork (leaf 0x15e27c4888f) (leaf 0x14f69728c)) (leaf 0x1f23d46a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 20 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 34 4 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 26 7 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(up h 61 [57, 53, 29] (by decide)),(prev h 41 5 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 23 6 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(prev h 38 4 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩,⟨⟨(up h 71 [72, 79, 87] (by decide)),(inc h 45 4 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x18620c21803)) (.fork (leaf 0x1b22844c889) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xfe5f525e)) (leaf 0x1a233c6588f))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0xc8589310)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x130e5a27a)) (leaf 0x3d0760e81ca388620a4)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1da3ac568ab)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x113e2026a)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xe35bf37c)) (leaf 0x2023045f8b9)) (.fork (.fork (leaf 0x15226444809) (leaf 0x148689288)) (leaf 0x114a27))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x20230440841)) (.fork (leaf 0x1822844e821) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x10960b414)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x124898)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x13be70280)) (leaf 0x3e8770eb1c43285506a)))) (.fork (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0xb8569236)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x12163b272)) (leaf 0x116a2b))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x12b8a6)) (leaf 0x1b232463889)) (.fork (.fork (leaf 0x16228448889) (leaf 0x149862)) (leaf 0x1ee39c5b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 22 3 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(inc h 36 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 14 5 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(inc h 43 4 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 25 4 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 39 7 (by decide))⟩,(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(inc h 2 3 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 32 3 (by decide))⟩,(conC h 10 (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 123 [115, 91, 59] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x4f01e)) (.fork (leaf 0x1aa2744c895) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xca13422843) (leaf 0xf5de4258)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xbf57723a)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x126e46274)) (leaf 0x1d639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x2023f44087d)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xe615429843) (leaf 0x10d613266)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0xdcdb224a)) (leaf 0x1762cc4d83b)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x140e7a284)) (leaf 0x1fa3b4758cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x13e25c0f817)) (.fork (leaf 0x1b627c4d893) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1025fd3f8)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0xce595242)) (leaf 0x1141b3)) (.fork (.fork (leaf 0xf61dc39863) (leaf 0x13f84e)) (leaf 0x3d8770e81ce38863066)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1be36c6b8d3)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0xd619431843) (leaf 0x11762744c)) (leaf 0x1ba36c6a8cd))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xe75c7250)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x14d69328a)) (leaf 0x1ea3cc728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(filled h 14 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 19 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 4 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 33 7 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 26 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(inc h 12 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 41 3 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 23 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(inc h 8 5 (by decide))⟩,(bitC h 24 1 3 (by decide))⟩,⟨⟨(up h 57 [59, 61, 49] (by decide)),(pinD h 38 0 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 29 4 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 15 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(inc h 44 7 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722644b889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xb214424809) (leaf 0xfcdf225c)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0xc6d8623e)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x13d8ca)) (leaf 0x3d0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x17e2dc578a7)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x111e1c436)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xe25bd24e)) (leaf 0x1fe2fc5b8af)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x146685286)) (leaf 0x1fe3bc758af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1422744c821) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x132834)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xd5da4246)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x13ae6e280)) (leaf 0x1da3ac6586b)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xb6565234)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x11f637270)) (leaf 0x1fe37c6d89f))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xee5d5254)) (leaf 0x1ce35c678c7)) (.fork (.fork (leaf 0x16224447889) (leaf 0x1566a5290)) (leaf 0x1fe3dc738d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 21 7 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(inc h 6 4 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 36 1 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 27 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(inc h 42 7 (by decide))⟩,(up h 119 [117, 127, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 10 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 39 5 (by decide))⟩,(up h 117 [118, 101, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(inc h 1 6 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 31 6 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 17 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨⟨(up h 72 [71, 68, 88] (by decide)),(inc h 47 4 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x6d05a)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x12e82c)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xc357f23c)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x13c848)) (leaf 0x1da3a472865)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1be35c4f897)) (.fork (leaf 0x16e2bc548a7) (leaf 0x2b5))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x10fe18268)) (leaf 0x3d86f0d71a43184b056))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xdfdb824c)) (leaf 0x17a2d44e83d)) (.fork (.fork (leaf 0x1021fc3783f) (leaf 0x142e7e4fa)) (leaf 0x3d83f0780ed1c83305606c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x15a29416825)) (.fork (leaf 0x14227c4d897) (leaf 0x1518f2))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1318b2)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0xd1d9c336)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x137e684ce)) (leaf 0x1e23a4738a9)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0xb255d2b8)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x11b62f26e)) (leaf 0x1ba3544e85d))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xea5cd252)) (leaf 0x1151c5)) (.fork (.fork (leaf 0x19e27c4788b) (leaf 0x14785e)) (leaf 0x1ea3946a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 5 4 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 114 [116, 118, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 27 3 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨⟨(up h 63 [64, 55, 31] (by decide)),(prev h 41 7 (by decide))⟩,(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(prev h 9 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 38 6 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(prev h 0 5 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 30 5 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 16 5 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩,⟨⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x19222424809)) (.fork (leaf 0x17627c4e89b) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xff5f73ec)) (leaf 0x1de37c6784f))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0xca58d240)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x1021c437831) (leaf 0x13365f27c)) (leaf 0x1de3a4738c7)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ea3946a8c5)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x114e2226a)) (leaf 0x1f23646b859))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xe45c1380)) (leaf 0x18e31461883)) (.fork (.fork (leaf 0x13623445883) (leaf 0x14968b514)) (leaf 0x3e87b0f31c434859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xa213c2684b)) (.fork (leaf 0x16629c51883) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x10a60d418)) (leaf 0x1e636c69893))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xd95ab248)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x13d673282)) (leaf 0x3e8770ec1d63885506a)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xba56d236)) (leaf 0x1622bc558a7)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x12363f272)) (leaf 0x1ce394718c3))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0xf1ddc256)) (leaf 0x1d232462889)) (.fork (.fork (leaf 0x12e25449883) (leaf 0x15aeae292)) (leaf 0x2023f47a8ed))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 22 5 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(inc h 37 4 (by decide))⟩,(up h 115 [116, 119, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(prev h 14 7 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(prev h 43 6 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 25 6 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 40 3 (by decide))⟩,(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 2 7 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 32 7 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 18 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨⟨(up h 73 [74, 75, 65] (by decide)),(inc h 48 6 (by decide))⟩,(up h 126 [128, 122, 118] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x7)) (.fork (leaf 0x1aa2d44a893) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xca12422843) (leaf 0xf4de2258)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x11d80a)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x125e44274)) (leaf 0x1e63ac738e3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x2023c440871)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15687c))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x10ce12266)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xdc5b124a)) (leaf 0x1f22e45a839)) (.fork (.fork (leaf 0x1021e43b859) (leaf 0x142854)) (leaf 0x1da3ac728cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x13a2540e815)) (.fork (leaf 0x1762744d81b) (leaf 0x14f86e))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x101dfc260)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0xcd593242)) (leaf 0x3643c85b0b416628849032)) (.fork (.fork (leaf 0xea1cc29833) (leaf 0x134e6227c)) (leaf 0x3b8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b235c6a8d3)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x116e2626c)) (leaf 0x3e86f0dc1b63486505a))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xe6dc6250)) (leaf 0x1ca334628c3)) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x14ce9228a)) (leaf 0x1fa3d4798b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 19 5 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 33 5 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 26 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 23 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(inc h 8 3 (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(inc h 37 7 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 29 3 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 15 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(inc h 44 6 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x640a813024043084)) (.fork (leaf 0x13225c4a889) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xd212423809) (leaf 0xfbdf03de)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x11f88e)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x12de54278)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1da394568a5)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x63e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x11161b434)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x12781e)) (leaf 0x17e2ec4f83f)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x145e84286)) (leaf 0x1de3ac738af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1622b41882d)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1528f4))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x107607262)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xd4da2246)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13a66d280)) (leaf 0x1da3ac718cb)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xb5563234)) (leaf 0x1da2b45288d)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x11e635270)) (leaf 0x1be36c6b85f))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xed5d3254)) (leaf 0x1ce33c638c3)) (.fork (.fork (leaf 0x12223c46889) (leaf 0x148860)) (leaf 0x1ee3cc738b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 21 5 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 35 7 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(finish h)⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 27 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 42 6 (by decide))⟩,(up h 119 [117, 115, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 10 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 39 4 (by decide))⟩,(up h 117 [118, 113, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(inc h 1 4 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 31 4 (by decide))⟩,(up h 111 [109, 107, 47] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 17 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x6704e)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xf8dea25a)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x11e88c)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x129e4c276)) (leaf 0x1da39471865)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1ba3544e895)) (.fork (leaf 0x10e1a5) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x134838)) (leaf 0x1b235c63897))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xdf5b724c)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14267d4f8)) (leaf 0x1da3945686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x14227c1081f)) (.fork (leaf 0x17a2744d81d) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x103e003fe)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xd159b244)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x1376674cc)) (leaf 0x1d239c72869)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0xb155b2b4)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x11a62d26e)) (leaf 0x1fa3746a8cd))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xe95cb252)) (leaf 0x388390660c818a30842044)) (.fork (.fork (leaf 0x19e2bc4888f) (leaf 0x15069928c)) (leaf 0x1fa3d4728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 20 6 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 34 6 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 41 6 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(prev h 23 7 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(inc h 9 4 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(prev h 38 5 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(prev h 0 3 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 30 3 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 16 3 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨⟨(up h 71 [72, 87, 103] (by decide)),(inc h 45 6 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1322240c809)) (.fork (leaf 0x13e2744d893) (leaf 0x168eca592))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xfedf63ea)) (leaf 0x19e32c6384f))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x120890)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x1de1bc2782f) (leaf 0x13e8cc)) (leaf 0x1d239c718c7)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1722dc5a8b3)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x11462126a)) (leaf 0x1b235c64859))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0xe3dc037e)) (leaf 0x202304588a1)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x148e8a512)) (leaf 0x1ee3d479873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0xda19426845)) (.fork (leaf 0x15629451883) (leaf 0x1548f8))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x109e0c416)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xd85a9248)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x141852)) (leaf 0x3e8770ec1d63285506a)))) (.fork (.fork (.fork (.fork (leaf 0x10a125) (leaf 0xb956b236)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x12263d272)) (leaf 0x1d639c728e3))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xf0dda256)) (leaf 0x1a232462889)) (.fork (.fork (leaf 0x1a22c448889) (leaf 0x159eac292)) (leaf 0x10ea1b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 22 4 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(prev h 14 6 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(prev h 43 5 (by decide))⟩,(up h 121 [122, 123, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 25 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 40 0 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 4 (by decide)),(inc h 2 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 32 5 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 18 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨⟨(up h 72 [68, 88, 104] (by decide)),(inc h 48 4 (by decide))⟩,(conC h 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x5702e)) (.fork (leaf 0x1aa2d44e895) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x12d8aa)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xc05792f0)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13b8c6)) (leaf 0x1e639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x16a2b452825) (leaf 0x15787e))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x10de14266)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xdd5b324a)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x14167b4f4)) (leaf 0x1da3ac668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x102dfe3fa)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xcf597242)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0x13666527e)) (leaf 0x1e23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1da3ac728e3)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xe619431823) (leaf 0x11862926c)) (leaf 0x1ba36c6a89d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xe7dc8250)) (leaf 0x1ca354648c5)) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x14685c)) (leaf 0x1ea3cc6a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 26 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(prev h 41 4 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 23 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 8 7 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(inc h 38 3 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 29 6 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 15 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x12620c09803)) (.fork (leaf 0x1722644a889) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xd216424809) (leaf 0x12f82e)) (leaf 0x1ba3344684d))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xc758730c)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x12fe5827a)) (leaf 0x3d0760e81ca38852064)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1ee39c5b8a7)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x1358ba)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xe2dbe37a)) (leaf 0x17e2dc4f83f)) (.fork (.fork (leaf 0x15224444809) (leaf 0x144858)) (leaf 0x1de39c678af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xf61cc1d833)) (.fork (leaf 0x1c22844e891) (leaf 0x1538f6))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x108e0a264)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xd65a5348)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x13b66f280)) (leaf 0x1de3ac5586b)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x11b806)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x139842)) (leaf 0x1be35c6785f))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xeedd63aa)) (leaf 0x19231c62889)) (.fork (.fork (leaf 0x16224446889) (leaf 0x1576a7290)) (leaf 0x1ee39c6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 36 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 14 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 119 [115, 103, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(prev h 10 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 39 6 (by decide))⟩,(up h 117 [119, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 17 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨⟨(up h 72 [70, 68, 88] (by decide)),(inc h 47 6 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x79072)) (.fork (leaf 0x1ae27c4b817) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xfadee25c)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xc3d802fe)) (leaf 0x1822c457831)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x12be50278)) (leaf 0x1ea3a472865)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x14227c4e89b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x2b9))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x110619430)) (leaf 0x3d86c0d71a43184b056))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0xe05b924c)) (leaf 0x1822fc5789f)) (.fork (.fork (leaf 0x2022043c861) (leaf 0x144e82286)) (leaf 0x1161ed))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x620bc1682b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x105e04262)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xd2d9e33a)) (leaf 0x17e2e45b837)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1386694d0)) (leaf 0x1f23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0xb355f2bc)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11c63126e)) (leaf 0x1c237c6d8d7))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xeb5cf252)) (leaf 0x1ae33c648c7)) (.fork (.fork (leaf 0x19e2bc4f88f) (leaf 0x152e9e28e)) (leaf 0x1ea3545a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(inc h 21 3 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 35 3 (by decide))⟩,(up h 114 [116, 122, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 27 4 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨⟨(up h 64 [60, 48, 128] (by decide)),(inc h 42 4 (by decide))⟩,(bitC h 53 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(prev h 9 7 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 38 7 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(prev h 0 7 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 30 7 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(inc h 16 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨⟨(up h 71 [79, 87, 103] (by decide)),(inc h 46 4 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x13a2340e80d)) (.fork (leaf 0x13e2744d81b) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xffdf83ee)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0xcb58f240)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x133e6027c)) (leaf 0x1ee3a4738a7)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1de39c678c7)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x11562326a)) (leaf 0x1b235464859))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1288a0)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0x15623c45883) (leaf 0x149e8c516)) (leaf 0x3e87b0f41e634859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xea1cc2a853)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1558fa))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x10ae0e41a)) (leaf 0x1ea3646a8c5))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x12581a)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x13de744e6)) (leaf 0x3e8770ec1d6388650aa)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0xbc5712e0)) (leaf 0x17e2c45788f)) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x13a8c4)) (leaf 0x1e63ac728e3))) (.fork (.fork (.fork (leaf 0x1021041e831) (leaf 0x12c828)) (leaf 0x1d234464889)) (.fork (.fork (leaf 0x13625c49883) (leaf 0x14a864)) (leaf 0x3fc7d0f61dc3785f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 22 6 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 37 5 (by decide))⟩,(up h 115 [116, 123, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(prev h 43 7 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 25 7 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(prev h 40 4 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(prev h 3 4 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 24, 64] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 49 0 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x39866ee8a089cbf37745034e5d9bba281272dcddd140537666ec89fc9cb337644fd4e579bb227e272acdd913ed394e6ec89f49bbf377c4ef4e519bbe2772727cddf13b539366ef89d89c97377c4eb4e499bfe273a723cde712f539166f389789c87379c4bb4e419bce25d271fcdf312b137b66f689489c7b37b44a34def9bde24ea6f1cdef127137e64958df91bc6247271dcdf9123138e640285d69c6f20142ea4e35900a1252719c805092538c640484229c5f201c10f4e2d900603ca715c80301e138a640380749c4f1b4440d4e258432174c40e4e238fca38862f587409c3f12742854e1d8a1e121c27a4e1b903a17343a9872c9c3303144054e17961a17b45874e1595de370c5784e1393c2123c4f14e1182be203a707c81303de07c440784a70ad5330e40580c11986031a706c7a70f4a203c02488169c1701a40324e098e261c546db4e07829213da663c249198e0942702c80d09ea223c2794e0392a2254c700c4111021377e4e98dc113a937664f889f31bb712a440780ff0956204a6f4c9e110b6278a6f2ca0d141e378608e8127101a132c4074ddd93fe37245004deb888e027440a4dfd937e26f442a89929bef269c05b89a89bff37fc4dc89a7135237c46ff8df51bce26e46fb896b12f6262c6ff8de71be626e46fb89bb133e26844c9898712f237f44b44df190a625fa6fbc9a9134e258442589629bff37fc6fb8de712fa37d44b78df112be37b44a78deb1bba37846f28de91bb637646528ca311bd37666ec88ec9bb7376c47d4de99bd224126f2cde5122537866f089229bbb37744994deb9bd625026fbcde71bea37cc6f68def131e26444bf897b12d625b44b0896312b6252449d8df71bc6377c48d891d122e242c69e89089bef24ac4928927017e37da6ffcde71bea37cc4d189a5132637ec4c5897b12da37f64ac8951108e254a6fdc993109e25fa6fccdf9120e36f44844df99bbe242a6fbc45f1015379e4b88dc712e537d66f98df112b937ce6f98df51bce378c6ef892d125e249c48d891d122e242c69d89089beb37bc49e4df39bda252a6f8cdf11bde37ac49f4df19bda25326f7c9351b8a24da6f6c9431b7e25126f5cddd1bce24c26eecde11bba24826f0cde51bc224426f2cde91bca240a6f4cde91bd6328c65088dc9bd737644754de99bb623e26f3cddd1bc6247a6eecde11bba243a6f0cde51bc224026f2cde51bce328464f88da9bcf37644744de59bb623da6f1cddd1bbe24326eecde11bba23fa6f0cde11bc6327c64e88d89bc737644734de19bb623d26efcddd11fa377c6f08c9b193223526f0cdd911c5377e6ed88f09bbb37746ef8c9d1936235a6efcdd911c937764798ddb900e23ba6ecc80311c1375e004888d00153756004888b0015374e00488890015374600488870015373e00488810015373600488730015372e002883b000d37260028839000d371e0028837000d37160028835000d370e0008833000537060008831000536fe000882f000536f6000882d000536ee4048805104d36e64038803104936de4028809104536d64018807104136ce0058801001136c63fd800a9b5f1ed40054dad8dea002a6d5c601000d36a62ff80069b4f17f40034da58bf6001a6d1c5f9000d36862fb80069b3f17d40034d9d8be6001a6cdc5f1000d36662f780069b2f16f40014d958b76000a6c9c5b7001536462da800a9b1f16cc0054d8d897e001a6c5c4bd000d362625d80069b0f12e40034d85896e001a6c1c4b5000d360625980069aff12c40034d7d895e001a6bdc4ad000d35e623e80029aef11ec0014d7588f2000a6b9c477000535c621a80069adf10cc0034d6d8862001a6b5c42f000d35a621680069acf10ac0034d658852001a6b1c427000d358620280029abf100c0014d5d8802000a6adc3ff000535661fe80029aaf0fec0014d5587ee001a6a9c3f5000d35461f980069a9f0fc40034d4d87de001a6a5c3ed000d35261f580069a8f0fa40034d4587ce001a6a1c3c1000535061df80029a7f0ef40014d3d8776000a69dc3b9000534e600383b7000934de00383b5000934d600383b3000934ce00383b1000934c600383af000934be00383ad000934b600183ab000134ae00183a9000134a600183a70001349e00183a50001349600183a30001348e00183a100013486004839f0015347e1cd80089a3b0e640044d1b8712002268cc3870011345e1c280089a2b0cf40044d1386760022688c3390011343e16280089a1b08bc0024d0b845a0012684c22b0009341e11480049a0b089c0024d03844a0012680c223000933fe100800899fb07fc0044cfb83fa002267cc1fb001133de086800499eb042c0024cf382120012678c107000933be082800499db040c0024ceb82020012674c0e50001339e071800099cb02240024ce3810e0012670c0850009337e041800499bb02040024cdb80fe001266cc07d0009335e03d800499ab01e40024cd380c60002668c0610001333e02f8000999b016c0024ccb80b20012664c0570009331e02a8004998b014c0024cc380a20012660c025000132fe0028023000d32f60028021000d32ee002801f000d32e6002801d000d32de002801b000d32d60028019000d32ce0008017000532c60008015000532be0008013000532b60008011000532ae000800f000532a6000800d0005) (ReplayFast.packedGroup 6 0x7b40f888130b5e202a6fbc81503b23cd26fdc81503b207246f3c19d033636d26fac80f094e3d726f9c2a70d6220626ffc275102d391640e82c9062e0b82723c4db09aa36da6efc8110ab622a42ab4dd9890a154a6eec813093e15e42b64de98cca19846db4fbf9f7e37a46ee8dd91ca227bc6ef8e471c8a37fc6f98df51bce273c4de89d112fe37ec6fb89bf08a2254a6fbc95912da37dc4bf89bf137a25844b180b508b6202a6fbc97b12d225e44c6899f1bee26d2722ce45130e39246fe899a9c8f39246fe8e47133e26dc6ff89d09bd3379450c4fbf945a28ac7df8a1b1bd228727dfce5113d639647308def9bca285a728ce511bde37b44db8fbf1c8e26826f7c9cd1bda26c44d389a9139626fc42b89bc9bdb3efc4ce899b1bf63f0e72189829f7f390c72289889c87390c7df8fc31bda37bc7e08df89f87380c4ab4fbf9f56259a7e0cfc11f7e202c49283e3124d3f0640b8fc11f7e202c49383e112493f064078927009e24927dfc9251eb2249a7decae11b9a2b8a7ddcb1b1b962c727dcc81b1652188c5954f7d90362f743738bda9f6f3edc7be881d187a1e5c61f4fb7901a30f41948c3e9efb30f41928c3e9ddf3bbc6338f7318c93bbe40e8eef18ce3df46324eef9dde207a71fcc871baa32227dacc8f1bae3242723ce45131a391c7d58df512d539167228fb51c0638fa7dacfab12d137965068de5102a137c5074fb3835a204a7d8c8110f963ebe24685529f5b203c0b8803d1d353eae4b08ebb12c53ea64de89bf08e211ac6dd4fa796b62dbc5b88b6116c62d5443e8b4a99db203c0af8ced02c53e966dd8fa39b8e36e27d0c3c909ed3e7e24e85089f3b3df43db83649f2719447c94f9b8ab220427ccc48d0ab13e5e3b1874a9f2b30841778c229f2719546dd4f918f121de27c7cddb1d76159c0d64f8d886e10e46db4d55901e141c6be8d551b753e2e40e872d11761cba7c4c68310313e1e2a888109afb203c7ae8d7d0a0d3e1614482851b713e0e54b8a990b0e20427c0c1b510253dfe3ba88b50ef93df61b98f7310393dee1b0881e9ef31c043818db69eef13c44064de19bc2134440a4f758cce206a7b9c7dd1021342e1288cc7103a0ba41708d0b19ea36e27b8c5eb0d493dbe30b861d1b6d3d667ac804b101d3db604980951b693dae16982d11b693da640c868911761a2a7b3ce6d04953d9634288189ec71ca440e4ed18d4a3b4434d4f618f1e1e243c8881d042a09227afcc210eae308a6d6c6bf0d8236ea6c9cd931b5a20aa7aec503101d3d6e40a81ef02223a827acc04d07ca205a7abca9703822a627aac47308ea20aa7a9c52d0a6220aa762c67b1d893d463058db69e9f110440d4eef98ca319c77787cf10313d3635e86b71b753d2e42e81649e931d643af882a9e8f1c2c3848db69e8b09cc40b4f2d8dd63cb27a1ca4914bd3a9e2618ea69e831f9433a8f3f8bd23cf6352889b0d3d3cee064880a9e731a3440c4ecd8bd61ebc7664f378d4a22743514f3583922052799c2f510513cc63a288bf0e913cbe40581ef01953cb62d887fe9e57128c3a04f298fca3a5c3a24f2798a237446294f2590d60722791c80b03d2032a768cd691da13c8640a81e71dc53c7e16483649e3b308461187630eca36ea78dc80b03e6032a78cc0cb10153c5e6dd85cb0d193c563728e9e9e2716a42d68e189e23202c42480c49e1f13243bc4ebb9d76107c4054f0d970a2e62785cbe71b9e2fa2784c7ad0efd3bfe6388efe9e0f202c0f780c49e0b21fc1b14f038ae6204a780c2c906b93bae7758c7a9dff3bac63c4efd8986128c7574ef99026067c77c88109df71f9c24f87409df315e42b94d83901a13c46c184ee9ddb1f947764ef7891236ea773c7ef1dcd3bd6288850a9de7203c1988e9a9de3144428a882a9ddf31941bc8c669ddb17ac34d4eeb98ea374c63b4ee99d2e1eea773c4a70ad13b7e33b8ede9dcb1b843514ee3902a064c7644ee189921dfa76fc6751b6d3b760b4880e9db716544084d6d9ada36146dd4ed98a0622c42824ed7913e1162717c5ed1c5d3b5640684ef116213b2769c2e510f20b9a768cdab1b753b3e54b81b915313b3640b863f118618f2765c1cb10293a1e74388189d93071c40a4ec7903619bc37086c69d8b19e46db4ec38c121dda760c60f0eed3afe13b88169d7b374c1c54ebb80e610844094eb9902a07bc0e84eb783a2205275ac35f103d38a640984211c513ace40683cf0f1e13ba758c237046636d2741c23b1d053abe6e0853f090611fa756c81f0a7e3aae3e687bc9d5314942958e849d4f203c25185029d4b370424184cd08fd3a8e2f4869a9d43074443781ca9d3f1a8c46086a09d3b1f9432e869a9d37058c4074e998c8222fc3224e978e1e1c446db4e95903e14fc45c8db70e1e1f02749c64d0c9636ea748c8150726066c09681c69d1f1b7c371882a9d1b0dfc3fa88129d0b1aac7424e8b8d9a1b244154e898fc2178c3af87429d0f368c3448e858d5e36ea741c2391b693a0603881ac9cff203c28688ad0a0d39f616482d5103a1f6c73b4e7b819a033c6dc4e798fbe1f341b14e778b9e39d63a9872a9ce7196c32f8db69ce3190c40b4da390321a146d186889cdf0a341458db49cdb09ec1408db89cd7325c6534e159c2a2bea734ce1515f1399e70a8af69ccb385457a4e639c2a2bca6eecddd1415)) (q (ReplayFast.packedGroup 6 0x43c65af8b72a1df2d7c5ba50ed9c9a2d1a70acabf1c2943ae5608e14a1d32a5455450e795262aa2872ca951555438e5338a7ca1c329a453f4fbf9f7e295a86fcfbf14a9390e4d68e5a9ca3394472189849ca326044cc4e6b98fe39aa727cc7d1cd5396663f8c829cc331f464150dda1ba28fa6f7d0dd14793efe86e8fbf1481397672e8a24a1bb43746f78e611cb2393c72889eca1bb397451450db9cba289a735cc811cd53bae6398eea9ddf318c77750d998c23bba7fccc5f1ff1435e62e8ff89e4f30ec79350d598723c9a7e0cc371f813df661a8fc09c7730cc71d4de397b2378a71ecbd71c793c2e5ea8f0b1efa2f82785cf0b17d9434e5c590d196f6433e5b28fe1969e385e7dc8b389c9b2c2c7264e559612395272bcb071cad3eee5818e5e9f73398c7dc8fbb1602385c5884fbb9f762c7a7dccfb9165938565688e149cd32b3c7344e67959a399a7decac91cc9398e8668e631f7a2b1c7f08ad69f7b3ef457250cd9562432e54d90c9950a431e53790c594ba430e5238e4b9466394e6f28a1e9cb7270c7d54de59f6e379472d8e5313ca27047254de59bca28427dbc9ab1c7f26044ca4e41922e39027dac9151c8139ae7358fb51c7e32327dacfb5192939ae7358fb71c7e322a7dbcfb519253c9e7938c4f1f6e3112793cf2718b13f067e08c4d1f6e310a7e0cf2718ad38ee71d8c4b1f6e310271dcf2718a9378e6f18f7d17c9378e7858bf09c7b38f47be8be29c7b3c2c5f74e039c063df45ef4e039e162faa726ce4d1c06385c58c4e039f762c9a726cfb91669395672a8e4d1c2e2c5a726cfbb164939567dc8b329caf395c72a8e17162939567dd8b229caf3ee45984e5f9cbe395c70b8b129caf3eec5904e5f9f722cba70ace151cbe3f8456f4e5f9f7a2bb2734ce691cbe3f8456e4e5f9f7a2baa733ce671cbe3f8456d4e5f9f7a2ba2732ce651cbe3f8456c4e5f9f7a2b9a72ece5d1cbe393c4f48e569cbb379450a4fab9f56397472a8e4d13cd3eae6f28a129c8339047d58e031c7a378c71d8fc0a183124440850bf8e0a121429f9046a17b1bc440582c10dde205a85dc37f1ee13e5e2f08f96a173370c30a85e70b7d42de40a811b1bed3e7e407850f1f3d3b0e3c78ec29fa71f2c40e87d10f9a3f4c1744fa1901a144c7d04f2d9b7e022c03880649f971f2c7e54f1f903e0dc478f4dd79bae3cb2766cecd102d3a9e753880e9df3064c77c50b58f061e843bc4e1d9c3a2032707c1e91c1d42ce40d88a30d8d42c640a8f3510c60732857c8110ab622642ac50ad903e0d94437835e9e233c4479d4ed39da6207277ec7111df942ae283880ea1530d8c40f50a786b6207a852c365103d428e2b88812a14315b4409509f8aae204284ec5551021426e2ad8810a13315bc40950978ad6204a84acdcd0b71424e284880ea123142c407508f89ee2032846c2971031422e6e185bea1131cac40e50879b96180a842c63d102d420e6ea8396a1031a2c40c507f8d0e2062718cebb1c6141f66e18202a0f71a2440c50799b8a0fe274cce99102d41de3238816a0eb190440b50738d8e206a838c2e1103941be6e080e6a0db0a5440c506b85322062834c29b1031419e14e88189b9f373c16350659b921302831cdbf00c941866de8026a0bf372c118505d85d2207282dc2df10394166172881ca0af0b8c40e505585ce20726e8cdd1067d414e0b0880ea0a30554406504f829e2032826cdc500b9412e0a8880ca093054c40650479b8211fa822c1af1025410e0d88812a08306cc409503f84e2205a81ec72d103940ee397881ca07313cc406503789da203281ac4f5101940ce277880ca0631cc440e502f9baa1ff2816c279102d40ae1378816a053375c3ff50278f76207a812c5531021408e393881ca0431f0440f501f8f7e207a80ec7bd103d406e061880aa0330304405501786ba207a80ac1cd1029404e0e788149d433a8440a4df19bae0e727e1c80d09921e3c2794ff79b8215040c9847f0942204a727ce4f1fee271c6fe89bd137e2724234880b135226b44cb8fc31bd625fa6f6c97f089e206a7fbcff71bda26a44d38df11bda269c7fb90131f8626644c08e411f56380c71e8de31f8238ec48a883f122d37c64c989971be23f0a809c09112fd40465d78f4d1761403e408840f0f9a123c2a9500d829a2032805c23d047e36d2804c52f1d09401e40780fb02f20582802c80f01f605b476e50039486145c5225001818e202a70fc80f0a1e387a6bec80f1cfe35f42898dba9fff332c6dc4ffd8f4e3fee3bd88c50ee53f067e089289bdb37b44d84eef9dde31aa7fcceef18d13fde6f689b29c07380c4aa4fab9f5625927fac1750a46203a7f9c7a10ef533360198ccd04953fc6282880e9fdf311c3d48c489fdb2d841418b629fd72a5c2bf8a989fd320442bc84870ab53f9e5d786b11761341e1248d0704953f9629081891b763f8e6e58db89fc32b547248ad29fbf2a945538a9715322a2c4388a829fbb2d843278b629fb715a44094fd98da21b2c11a82489faf0ccc3d888169fab094441e824c99cf33a46738e109fa7085440c4fd19eb20f8c4054fcf82ce203a7e6c7c70f8a20aa7e5c81d0f9a1f4440c821505c13f2635686a910553f1e40e821506e20b827e2c33102260c3a6fcc4cd09a636da724ce491bf207dc2d2880e9bf3169c4054e49902a) (ReplayFast.packedGroup 6 0x48869108e4107a23ed2910c80d1f6a00e472051f397a247cc5e7521f990a39aa90ece5d21b9470640a808f03de47028cac1d9232a13244064d55902e1ba46aa521ba006287290cc1df236a40926d3cd9b1b4e1a8a90bc125024e1dd2824c16d20913be640a808f1df148563f387070f85484e2268db69b3f367c3a44d3d9b6e121472388111b6e3de47fb4d599ab234f46db5211889611346db51999026203c8dc84a72332391a7e1c80d0a2613247e1520f9b6e3d1c2528ea4a41b029404f908ca2fb45f44095209808a4822905c6ff0f8548260159060a40f207c3f4901e9c4b20647129205881e3d928a8c8971e71480e901889522a1355640b880f0f5a0f7c7238d54a2a320442bc9150a40720442bc848b1f3548063c78ee0a3ff17ac3a651fd8f2a47e28fdc80d0f26123476a51f9864a20728fbc8170f5a0f7c84251f5902a166c2ca8ecb022220326c2d0251b0a427a8f9c2b70db620628f8c02f20c1353e68682ad1b71354e6a98d4f08b13b6676c880e9b3f367c3a051ef902a076408d8ecaa3db0f5c1ea880f23d707bc40551e9901a143c2438e1d1122423a8d4c81503ce46a26b4c50f1b75469634d91a50d4a35a46dd51e79856304460a51e58b82422a8f1ca43030629127d5d003146243426fecb9117462ed2728ce511bfa3eaa8f0c7cb102146d60ec91b51021477e5b591dd967e2d528edca430a5229128ecca4302ea29128c9d193102d475e407849d0e92362c84851d5901a121c2949034a3a71abc20a86a0a3a3301460a50398f721dd28dcd1b9101d465e8cb9038a32b077c0ec9194a36f203c6fa84a7236d473e5218521148947365368a74a397203c409849b2122362478151c9901e204c24d90a31b1242426d6cbaf1b5a2ec26b1cd691ac641ea6b5cd711ad641ea8e3c5c5211547160ef81d9101a1e3c70e51c3831e06446da51c1902a07640888ecaa37f290c28e8a44a37b1a946b4869aa37707740eb8828a373129c3d38df5236f352484851b18aee46c28aec8130af245728dac48d10193e660ec880d03be3e6440851b3a366202a6e8c1811ba146ce0f79018a36315f441551af974e2ee28d6cafd22c62bfa8d5c81503de46a60928ec8a34f087483e4e71901a465c4068e711029469640b85df0d4a369c83b51a383d23b8a8d0c8171d2636ec8cfc5df20ed35368198d4d206946763c1878d1055466e6fc8774a0eb41d440b519988363f6a7e1cfc3232f22947bb5195901a0f343c785131eed464e2f587a520ed46466f98db89df33be440a518f8f5640a277cc1d91eb545d60c9881322ea227477c518d8bca171c380908aa31715ec6dd518983d2202a8c3c78f230b13243d38776a307130c2638db6a30329d4545517f8a5e40da738d0372072077c6f08ea0a0eb41d445e881707ae1eb47385075902e0f5c3d690749d9b0f7c766517d8af6105c84c517b9b86379a8bcce851b76177c3525177902a3b244309014a2eb204c24d857921453c5e40c8e871d0a103478b4ef983263be44095173903217443ed8f64a2e30cac187516f899213746fb880ca2db20540eb81e31d4145ae40a81d703c2405277cc49b1df145a640984a7083a1fbc7ed51679bb61d027b9c7df1ee620628b2d0251ad63e6a8a6d14d1025458e712821710313f5e7eb83312109458618d80350491457e822885d2085457624f90a2a2b71e043be514786e2451a828c80d209e21648285159901e1ebc6fa4d55a10a41d46cd8d54a2af092c43b824ea2ab36ec74985e120ed454e81d8da51ec54546245909ca29f1bec37e8db6a29b104c2bd8f03115e426285cc6fb2171452e3a991498eaa36ea7a5c80f1e963a6a8a3cf732039451626787890efd42e62e490b8a287445c3cf5141841241f2824c0ed209144fe106907ca27b082c6da80eb059e065c89dc0fd20dd44e60b681711b7144de10a832304913dce7b98379103944d640f87c90dfe4072899c02d02524182898c5e5211544be36882b7103144b66018c16a257300c6094e0397ee2f4c701512997662f0a867d0cf1749449e5c68ba4a24b2e345cf512396ce2df2890cfb916a1447e59d8b509f772cec5ab4fbd9f7a3eea88eca9d1565431654e8ab8a19b430c5434e6594e22a1a731ca711519392e7258a5e9bcb379451d4e5f944228ea865cde5146943465108a34a1a7433c8698ba0a19f433c8688b8ea19f3f848678b7e9fc3385c7f08b689c2f3ee470b8b529f733ee48658e5f1cc62c127dccfb91679432e8658e65219a2b2a865d0c921962ad2864d0c721922a7a863d0c3218e2a22861d0c3218a29ca861ce4b21862982725ce531c96292a729cde51ca628da705cdbf195e39bc7054de59cb63794511511b995632a46de80451d62009a88ccdbf012601a40c880649f4b0a243298657050a3e927f2c51d030e3f926eac5971baa1b5c3cc87d90ff9445e37985daa22b1ecc24c51138ff21092888c7f70bb1443e3fb84969ddf1fdc3ce4e3f83f201da7dbc2c30441390e1ca818c9ca339447214fab9ca226b47d58fb71389396e7288e5b1c7e26ba793cf271ddd435686a8eeea1b33c9c86c510da1aa4362885cc1f185d442660e8c2ea20f307c6165105983a30b2881cbfd181d44065fe8c0ca1ff2f2c6f150fd975a2efa87dcbab177d43e65d68bbca1ef2eac5de50f5970a2e6a879cb5d16e5))) (q (q (ReplayFast.packedGroup 6 0x4bae69692eaa1ff194c7c2865721fd49de17c9276a54b4a9440a50b98cc242e271bd1631c6d38e68b18e38a44f489c5224e5fa1b6397a995ce490b463a82994c43d10354c9e307931d25b54c9672481e9212f425c40953238c42187c6db53218cb21c34976881f0f9a406e3f290209e77202c79d8851203534f669e8810a63f3d3c704531d86420c7c414531b9a2220a298cc81f0726405a98bcf6b20f94c562419024a6272f1c71e4ead903e1c547564f5d87be3d72988c70d0e0e405a987c04720c14c366db8e47094214d49825207a40e207a985d13f1b69481e32e87cd0a72481a97cc65d25f14c261e783d104914c1e40683c31f714c162429046a6071d4c2f18744a603349c32d85e925994bfe2899092a5fb1f6481752fb8bc646e46dd52f99c124bca97bd01720c64bb297ac4810af2426a979c7cd25e314e494352efa5d636da976c2cd059e36d295fc811257e4092960d2c110394bae6948d250a6a483a974c099013636d2973cf791efd4b968f99100a5c70abc41452e19ca6392c7a191d9145d4b6696c8fe710313f467e883e1101d4006405900110823c628a2c6f70f4a4512785cbb524b349645e28f0a9ea7290c7a98a44a5bf290c0c28a44a5bb202c0248f06a2bf457c4094d698a2635a296dc6230c3209449158816a013290c52291db2011362e6c58dbaa5b32ebc1568bb0a5af26fc4de80d7246e202a96ac7d5205d4b4e30c92b4a5a32d3431d8b4aa59f453c2e1908aa59b3de42e4908a9f6b2d8443e8b62a25344a47da52cb90520cb40b98e9a9ea318447a852c98092203a947c80f024a4a3a8cfc8170dc2467a84cd099115642827b9cf7310214b1e26a87a70e161dea710c7a51c414b1608b81191b694b0e3d38e470ee54b0624687891ec54afe45b8f869a1334246dc52bd90262a047f592bb95162a82919c80d079e48ca95ccc291ef93e9e7d39228a56b4ad440d52b78892206a95ac8a120e548163e69204a567481440c52b19c12187c84552af9eae3b3c4144ee79dce204a956c66d0ce236da955c12f195208ec016929ca55300b412452a7814202946838e7a9fbf2a9c7ef8a8115154a96809884d1d914a8e0c98195204d4a868a58748a53f026c830529d9b6a3db48304ee98a723ba2799cc2118463e54799529b952e492c54c5299901a07648275297849a21d412552958d623af27b3c3171ecd4306860848f101949de17b8db90ec649da949c2b110514a0e3e69282999b341c6668db8a523495c604528f86623842834c87520d14a362058dbaa5173aec34d52898dc21a6a943c7e90f854a1640c9067108a41aa8f0c0fd1f654a0e40c9283042a478440e528390320ad48335089a1122072940c74b115a1d1293fc03f1e2149f6736824ca4f7203418d927aa11342244539030a4f700d48064f67846a3d9a93cc7cd204949de6e28dbaa4eb207410a8d0aa4e717a48455045902641044249044a4e301244055263856a498a937c7a72403183c9004e238f5e388a7b8c6e11ee149b676287c2a4d71be43f287c2a4d32034860904a99af386466b9018a18303bc860881ca4cf2d2c40b8b6b16da3f7459b911ea44b48940ca8812a2e30c448b85265948629140c381891b71498e10a83170491498606880d3105134366868db8a4bf203418b881d091a1e5c8194fb9901a12343c490329e03207c1b88f009fa3013c7e888169dd3207c3f38ee89c0744bc85e907299fb33f467c8e9aa1ff37246dd50d590321f3471251519032454483f4e5d888a2052720ce411462203c4068a1d23b2397451c8a4c9fdf3fbc86a51f3a3e643fa7dacfb523e6380a71dcfef1c753c2e8f98f0aa1b7390486d4fbda35a3ef2910ce41235a48847dc8b569caf46b472b50c99c8248848648ab89cab46b472a50eda35a43b26f7ce411bdd49767208e5c9bcb48847208de4a1bb390486e4e179c8246b49108e16a243488472091ad2241433672092212199431e7209221218d434e91091ad1c82434a7f0d2211c8246b47f08b7ca197488472090caa4b7488472090c91565392e72092211c95394e72092211ca5396e72092211cb5394672092211ca1430e720922121862a32871d0df21c5438686f90e0a19f39048d69221219d44367f7910c9e4f3fbc79350d99fde43627e0cfef1f813df67f78f7ca2073ed488151019f6a440271ed1f31c79378e8f98bcd1bc549667da8bf8a4af3ed45fd52558dba40ba929c44b1035494609081231b69493e096812f1b6949367ef8a6b14e948fe4068fa10792144c91f524b8b0a160c6dd5249902214cc923c57b1bbd49169158dcf1051490e40681d9023640328e3c5e7238d4906334866b1b6d48fe4538f769f4b2d847d28b62a40b1b3c902523d902e0f7c3d79084a4770a04018824ea473105c34f5237937e11a44de4d658d5e35943505235901a0f0c919c595206548c640a81e9011e4052917d2211c82394c7a18e4b200628c2916c81503b2046c75b522b84fa09fc4145229902e3fb45b7522794864764296880c9fb73fbc60d91e7221643647be921f9dd6435c77f921ea12f425c45b8fdaa44b14ec4084fbf8f1e466a90ec7870ef9488e2e48f62a1bf390486f9223145e384c90e8fbea44737bc7df4e13a3b2286a7dacbf30e1a2fd2720c9e11c8227844f18fb51c2620427dac0ef1019390640e90c113c5) (ReplayFast.packedGroup 6 0x4a029f5cd371a66452c3b1881d062e4faa718d3e90491444e91285470a92444c7184e759a7239d484490c10a9e38d42a391150a9538c669b85e30cb238c26b0cd9d1ac24fec6d452a9856a4aa26b0c7a70ee64d7c6ce87a71b3e35dc26d85e31ac24f72787c78f1e1d4ff640e875320614fbe15a93ee9c8b207410a8e44a7f7178c6b053f98d9e1a3a9fbd11f27eb44747de4f679b7200c47b353ed902219bc9af854327da48542ee92b0a7e7207410a93f2a7d30f4401c880ca7db349c2a1866f1b3a4d7c69b8d3320424fb42f1928122961d8c40e82c9062e4fa466593f386e241729f8c21504a14fbe0188252a7db4b0c6d4c7a7264635dc6cf5089903a1d4c8444d9b9b3636a494053eb86e20854164905ca7d32064207907e9ceb39d440e53e79bda400c406926525ae4b829f2ca97037a2a629f1c1bf14d62a6453a92ba9b5707a408d81d9011e0e4c0e94d9d9b3a36ac940522d83d2023c9164f3d8bc64a046d58f3ca09744e4076904aa7c3079c40a518f8dd6463a9ebc61927ad4f7e34f88cb0d394f766db92ad211538c679e8e310d3d4f6e99187729cb7396c6f6c97f1bda37ac40553d994ee2a2c9d3535f9b3236949405225a44a4d7c40a53d78dd219229ead33b16b13e2640c86d9081e3e229e9c37105923c0443690a49ac335846ae869ea7a318343098db6a46f220c7bd507f90323e24464907e9cb7396c728923713514f3e40c86cb1e714f3640a922526314f2e3d386f70ef14f26999858921c94f1e3a388c10e9145a640985a922d1332e8b18215240933166628ccb04994c7e997931ea78b2d847c28b62a787399c5508ab6a1ff2d8487f8b62a783496460253bf902a07a40ec8ea11d6e20449128eaaa7731b3c9dc53439f764d0a9dec4a70e9948169028818a77703ac8384cdfa11a337c83353b9881e1a3a9dbc819081e4eda733d0dd1ccd3ef686e8fbc9cd3437473450eba1ba43aa70ad0dd1c29385e86e8e16a24343748904fe1a1ba3f8274ace9510214ede40c87cd1ec94ed615a8818a7671e943be53159022103c98a53b1902a079c764537b9d1a38827a7c81b1e9e4dea8aac36f21054a1e3379286a3db06a40d18e10a35346a44094e99902e3a648f691549f4f2d6c7d34eab903e198c75553af901601248d953ad8e064c128e6caa51fbe3fac8e651c9864a1c5c3869070a5ff203c1eb92fea497492c408535b8fde106c9ad51cb9026472c44e91c8a757290c2978a44a7532d8432b8b62a74f2a8c5358e649b1735346c59034a74b186c9d1c3dd21094e863a088cd0e854e7e9cb9390a6cf3084611876526cd4e7683890c1a18220429cdc811080e150c8125399a3a645e2855c3d70a2642aa946d28d10314e5e28885151d1d4e566e58dba99df35a42468e04a087204c0f4904319de3eca9c9c0a1014a09229c8ce85268e105c74f538f811e202a9c6c81d1c8a0c5c67accf520b94a369468e86a7174ccc812538987b237d29a4c8190d564d229c3d14b0bc61d2a9c2cce12085381e86085930a22381a9c1c815024e3c829c0c06f20014de69bc932910154dfe40d860f0d9642ca816c817205a21046ff537986aa0a2c1ac93791026370c9bf844510354dfe40a81e91022206440d840f266a110422191771b6e4c5440652158a7e150c6db5379903619cc9bc921510214df624385790a1e419290ac53924294dee2218e08a6f30a2c40c87cd10214a4e15d9292a6ef12948235375894a411a9b9d18922ed4dc629c92149d8f206c30c8ec6a6df113440d536da6720bec3bd536b864a0ca440e87891019437656293331585440e88190dd26d228e286ed0dd14a14da65218a45146221a45175367984249dc6115339a6721e9440b536590221f2c8125023903a12342e89023119a3d8a9b1c21320b5357e6af8d791b6d4d8630786f70f4e1e1c3bf5209823e48229afc53d10214d760b9816f10514d6e34d88c70d394d663be88b30ee54c5640887cd0b2a14fc98a53579bce4bb48375355943a397c4068a4d149e476451790d09e4b20547928eca9c4f2064713907aa347468c40a4ee99b8634ac6f391c3103e3ba44094e959d2a409a9a9c80f07be37d29a8c6751d454d3e3d68ee09eb32034287848920693f467e88f5910154d3625387a70e814d2e7068e10a693173c8a853479d0a36ec2f186a49adf35bc22c4df5901e16a46fa5345984a3f029a1cb6b1fda499a872c8151e6a2144809519b8f12466a874d0e921ca2a5c54c8a8f150621c454050ada5da0dc48565341a56e3b2299fc6210ee939360c992309caf203c3d78ea6a4af202c4d38ded1ca14bde97b881ea5b7183c96d51f3a3e6495a6f1cde324ad44066f191009ccf399c72b4def9bde2942881d0dd14a5495e92b9102a35b495c6054e559caa46b47268b48a67b39545a2533b9caa2d0a71ecbc91c79381e1e88e06a6731e9c19b880ea66f37ac21f880aa66b37ac227880aa667166c4085155a2aa205a986cf7926194b3e2ee92cea59b34ac96653319a4e348c31092c2a2eb48948ba53019a564c0297ad2f510214bce32e92f2a5073dcc941525f8636497a824d049101946d60ec81df236a40d2904c08d2411471e30291c6a65f110c40d532d83b2077c8da9032a407480c40851f58b1e47d28c6c60d231945be26b916ea26708ec8994e779cee2072705cca91c15)) (q (ReplayFast.packedGroup 6 0xf4c6be5411a0ba41647b99410a6ef1d8c3a15135901a143c243908e9c4f2034264840f0f123d6491f8fb91d0a389c98452398d5e48e268bc49d0eca4f1a830c8110fb63ab624692be9eef203428983c91eed41d614782912149421e3b19086a7cf4f9c40e881b20ea1f24756844320c2345a756c81b20ea198c36793e7103a0c1c1818813266e111469e8ead226941d640d865927ce207440d844108863de483a88170c324ddc4089131261a50cc407538b90224c346db880f0a6a12149c58f5aa0eb4ddc40893e7103a206c18082fb060a0c0c7e2880f0882110c986861f26014dde18183071036207c99b88131a7b111421e91a3101546265179189101d418629c88109eeb103c6ecc7db1bb1477e5a68817166e3fb48ef53ad89aa12849d6535b8bd650528c4d0cb2311504e742840b1ed144c62e49130a2e7103c8b95199a7fe36e28c4cf43243637b28becc0522f94ff640e85cf27f940769a4928c9ecb17247b2531f8a3a14846dd517d982a4d1295bca9715413a663f78e20a7cf0c0c9f38e99256e45f440d86cf0cc64cdc756931f20393ab640d8663102a48948bb88111d5a150c29c9323102642cc8c454239b8e36ea8bec7cd102135ae6d18d6b1b754ade9f3933710223a6418383030e0e4ca4979880b2346204a970d2e11029405e01490169a2f11047049286a5c307540f090129d33207c9f388151d32064c4098811244a206c9708307060611043f78d17256e4ccc99b94331d96203c724934d22ea45f42f48e4725f54ade40888131036110468b87ef081e1b6418082fb06064ce46ef92b70af615e4a19880f094e4d346cf94230bd2462c72391991c9247bca098458a747448480f4e99903e206c9f383031d324adc8bb8e491022110c68fc81b060e0c0c99c932908821fbc4058f47234646ac40784a7269a425c2f484171c8e475c97d4e99903e4f9c183830310264adc8d193291015351e6a38458a84f509c6db4e939d263a62970c81f25c2347c99b93a310364f9c40a819310264ce4a19880f26b64f9c40a8193102650cc40783471eea206c0cd830105f60c1418390611bce39bc6e18441088634f468b8e471b6e41c48609376a8631b7c34c91b1214134f6221844110221f6c69e94218b924aca9d1d337103e4f9c9d18d1e9a1f1d8c6dd4d858ca636ea9d1c81b102a064c40993392866203c9d1935b902e1b842f5935aa867206c32c8331102e186437092b4a747064c409830105f60c1418390611bce469c40d87ef0882110c7a3934ca6b7205c9ad87ef269a1dc49d18f46a0c300bc83082630499345e9978f469a3f4b8440f93e7102a0c0417d8305060e0c0c99b8df722ee3cd47248d1f19f2204499981db081e345ca198fdb1b0a206c3678d0f00723b5c22c880b2356468c407881328420bec99c8d112862091441492db050e41d2a10c2512842203c99c86591d0e351c6a884a71fe141d683a919f1ad94c6e86b8efe9a2f430440a91771e6a347c67c9333028a076c68b8d0f84920934687931a9a2f204440f8369244242a44098d17257e1f6c82e5433903e0da41758d17215150c6197922aa443207c1b4837b2151448e1b4836d10513f6e7b987db20e14b8618193e71022489440f8307266e4ca440591ab2346203c40985350a6e4cbc6db8f470fde17a49a653e7888a206a71ace3527cd37b671a8ded25c15006a008fdaa45f38d46f6922ea03f407c89150dd9c6a37b486e9220a19337b471a90c8a1eb407c87a4f0da03e3c326f2cded1bc944866f68e35224143366f68e352199431e6f68e35218d434e80f8e351bda437486950cb9bda432a92dcded1c6a496a725cded1c6a392a729cded1ca539466f68e509e8738d47a150c39c6a37b486150e39c6a438a86fce3521be299c53f50cfa03e38d46f690dd219d3baea008eea9dff500477f542fa03e2e02a16ce3514c950ae71a8a62a853407c5c151738db245caa13cf47094a1d02a12c8170dda0f6c842542387960f146dd8f471b3d377e6ef939ca8430a3c7804da19aa63a146dd8da12101507e3f786f70bd61d2a80bc03b20c1429640f90a510da405a6c6c49d1b1a4f1aa0ec49d0eaa4f1aa0dd39d231715e48c55419888a206aa0bc02f223541be075906ea82b1fbc9a654139a8e3544849539da13e42bc7b9939c9fc33f847c38d871af64f1aa08d0c1204947de37691f69fc335fc6c687469a3741c468d90589c2f38d480f8ded1c2e448ca018fe0a43f500486c921ea81f2a8c5368e64a18b4314733540b901a00d4a05540d90f6091aa05c80d01d60c8c80654098f121deaa03c3cd1b754f3e2e893cea80b0c8c123540396963ed45a6540198da1fc4637501f96ee206c3398b78a1c338d453290e09fbf2a447ef514786e2207c7b9914711a6407a9ffc57f037e204a6d4c4dd022a203a6b6d0251ada427a88ac0eb2275444e40c86590d9e41ea71aca59244a296a926c81315062a3c92653fba7f6206a91bc81f246e429a6b0ccc91b714f0660a8bb527814fb60198281252d330610a92ed198209229fdcd9d27f64fb46b04e75a522306283fc6150c3636da9f6cd770f4e367a6b0cd6126be4fb440f8d9d20fe1e9c6cf84a71ac24d7c9f6881f244a34dc6998e75062e0b2471a93ed0f4e367c2538d9d081e444a71ac8190bc64a048a5876327e541fe83f93eb0bc6) (ReplayFast.packedGroup 6 0x52d4a2986c31b5e3b5ca1b94d31b6e203c723840f0a6a411c6c39391236e16ac2ce85650abe3a7c7e485990fb2427aa69ca8327b22adc73391df285e2e5c5d38bb92626378c9cc881d18024a44a008c19180a442c92c910d176a3bac5d18e59172639ac6c28eff1f7a435c7be8c291842524c68b91cf1f52530aa1bcdb71c8e2e7459b925d22064384a168a7b21d238548768b4d102e3fb48798a771fbe2aec734933b16b22dbca1490f521ee30c44098a81281e3fac9868535156e30048238e6725ca361c8ef93911f5250bc8e78b97219a2e9c88e8bb91f7a4c4c6c29291286d4ee63ed93b8a9a32914535925aa99f206ca6292b4a99b20540f4819322ed532e220930ca9931b8430c92b4a98f264c6088fe71862477ca178b97174e2ee49898de3298e30c49cc92c7298a1df2a63c81d18024a44a008c19180a442c92c910d176a3bac5d18e59172639ac6c28eff1f7a435c7be8c291842345c17b87631f5250e4a6154c588824c8aa61ca6b24b54e666088f5f0e3644145ff9398a86f2e4ca1b54c18b324bf2a5fc43d101552f6365860f20e552ee908881aa973206c307932f28ee11047238f4723c947de40b861923ed52de8c590a0a96b4dac191936d29671bdc40e51438c3e4c026ccce47101a2074191881b006a51dca298621264609247a392c7056a4f1c6d7880d103a0c8c367840f222642043ec8d9922861e6a9a6c7ef0bd21c249a654b19036110c6db51f7902e17ac8fb54af90261fbc20e85a9094e425aa56ce41285552ae9aa942aa9532db4a1754a7980a46b4a00540b901a076408b940aa94b526c55051c1901e28c48ec8e16a4ab1e2c2cc9254a4af495c72d91c113254f8e7a18dcb27c64992a51c9bf01ba26f2a50c6210c3e4c32a4fc81d20ba216482b549d9ee64172a0bc09b282d3f864de80df1fc1526e7f58a82a9331e1ca4bc6f70ef552561ee8f46a8f351e47de54939842308c78e82f905ee3e8a9e5c7872795524604c809b25d203ac9ab548f81b636e2a46c0332809466654b8a99037a4662a45c7530bc21d2aa44c10f2229521e0f990189bfb37f492c547595062a849d394752535521617b905ca9073ef488e9481952e2a6494d81bf037a3f8aa3fca97153206fc0de8e6ca8fb1864a33547ba35a3062a3cd443223937ae40a81ef1bd645daa3bc81b0ee64cbc2208f469c6b4cd4220844327154c1629a9304a0b34164441905aa8cb264c50e94651e86372c71a4d85966e205c5a68fed283548f691e8816a7532d845b193a91b0948f672385e7247951d68e78f42a6872cdc9a14d999b3238e29dfc815011e4efa933ca1d101a203c51891d928a937de40a8f6d1bed3ed6a178fb524cd51ce5aa945ea86f50dca00547181aa20a2a37ce471ff551b60f28eb6a8d72aec7345469949a50aaa2cd4590491519e3bb88cf0ee551964c98a1d101a3d0c6f691bf1f51518e0f48ea0a8c33f94522545f96d650baa2ec0352531516e99a881aa8b3095c123545784ca09a47ea544f9542513aa2ad0d11e85514e311881aa8a3110440d505f84f6417aa27cb55156e399c59f544da38e308aa25cd052271512624f8755091615e483254479e8629daa22d1151b6947268e48776a8873d0c7324f31893e1d94798501f9c763fe67fc8efea7ef4fdc80f544196822d52a1fd259167e2ed45aa8ba3287b2daca178b90a877452c3a35439948629149328dc7263d503e53b940ea43f4a4462d921ea81f2a0495e8a8b281d50de6028ba31e153a7655b8e669d4f3d0c53b8a8a9beb3f446fa880a9daf00cc140824ca7334a4490fcc1918523df490f4fe181c220a290ec6f724393d068ef942ea38f0bdc17c8db89edf30843ab8c22a15742ac4075305894a4c12899c043011a44ca88ac19722293cf624390aea4831f349b8511b805a446a755d41b224950463ec87d310554e7640e85d10f0e1f6c7b14d1fa60236da890d1211fda407aa0dd11f203d47962e292729a7f34fc7a34d999b4a36643a352fb8fde203c97d934c9db714d429b8db69c4f34bc74284151e293e362e787329f5f20443ed8faea7cf4f9c222881aa7ff2a5c9ff8a9899f33b2467c8f34a7cf20449f3880d1f1a207c1818307266e389c4078f2110264bac2078edb20c20cc440b830105f617ac40d843d0882110c99186590dc2202c6db8f471fae464c8d591e51a964894a0d4e279c4e196440d4e2786060c1417d830127ce3e34406881f1db6389c26488151022103c99c8d1f244a064c9ce941110261fbc253937723163ddc3b4934d0bd2206c2208443241d347e99b8303060e3e3440f88111d92392440d84431a7a347c40953778bc64dda713c80d0992204420790610fb63ee44098e2720eb41d49844f8d9f1a111440d4f8d86060c1c99b88111f1a197440d8707102a1f349b88813234607a475592251d913e3638393e7101a4c5417d83052672202c21b84391f1a490479e8f6f0bce422c8e388110f9a16542078f410fca1bb47f0867d27320f241ea8ed70c923a9c8424f3da7ce203498a880b08723e3421b87072672205c198880f09923cf42f48e9c9d4f0a0c7ea4e9d88c2119474e4f3d901e19743f28f3d1afa474c35784631e823a9c6db54358fce509a6b6c5dd23c9467e25090469aa3203426487891eb14e663769398a86701bc34f86af24ed35f670f880f1b76)))) (q (q (q (ReplayFast.packedGroup 6 0x3d7c3ed9105221a3bac72c8e6b1dfe435c7be8c2918324a445ff94cf186212148128d791aee4e643bd54cfa99e42f49d7807126424454a008db4a217207460092911832442c8868eeb1cb239ac77f90d71efa30a46108c231e660bdc17c82bd25ba335ca4754019b86414622084431b6d4e669cc93c6a55f396c9aa942b143a20349ec8aa11bda4abc4df80e11379347e969881726522e744058111282e103c4d4899303ce2f0440d8fe70882347c40e8c0106464b9482883231fd61fbc5358bc110363044618861f0c424c8ca1384a50a6a4bd42f193c71f5237b47318aa1156e399c8ef942f172e2e9c5dc931325223064a00910b180a443492c8eeb176a39645d18e6b17223bfc5c390d71efa30a46108f3305ea4b6a828d2b5217a4ebc66b8071264244547588db51dae370c75f92c320094bce99a881a9d7f205c7368db904363afaa65c81329961c1c9798810a65735046db54cb901a207ca3294cb1df2202c01a881503b22044409841d0fde206c40688150222112c99a932b1d42425c0ab84a520a2484499193011039532e7f38b37155e287492e910321c250b4a658e41285629ec8748e1521da204c5408a8f239a2aec734933b1326396c933940f156e399c59f8b5b21de3e9ca1490f5101a2054a3281112652202c0f78d1d14d639944088feb223a3ef49a1942f172e43e451891ad266a206a8d6cecb03b64b4c40b833523594b4e40d86e125a5347659b8aaf143a497488190e1285a532c720942b14f643a470a90ed10262a0454791cd157639a499d89931cb6499ca078ab71cce2cfc5ad90ef1f4e50a487a9465102a206c518881f101a3f9c68e838d2992477ca178b9721f220448d6c8152652202c40b8fed169a26a44c98c5b103e2a044098bc1166e47645578c111fce30c47f591ad1eb64ccc0ea8a6b1cca44747de8d8517262ea45dc93131bc6347c40e8c0125223064a00910b180a443492c8eeb176a39648678e6b137e26f477f80e121ae3ccc95c4d1f9036110420787db257e1214991932f1a3d46b699a881aa997207c40d880d102a5194088815b2996076499a8ea0a997206ca658441286d532e59b8aaf143a497488190e1285a264c72d9355285629ec8748e1521da204c5408a8f239a2aec734933b102a207c40d94c9102e3fb48788b4d16b22dbca1490f5101a4ca440594650222505c367934d094e05640ae8c5b0fde2f047f3933918624f1c9988b9d21ee4cdc7ad9333102229aca65840f088229d440e8e47258646b499192bd064614d482392f5156e43049348e6727d2477c22c942f0d863594a539347170e11c48a38fc71e5e416c990806d24ed475e8eb92faa17f128c85f54659022206c40794650e0e4cc43f2880d26721f3497990210f8648942a1853f242a4c8c2f493010e821d2c40d880f093a376c40e88130fca2054a5f9335299a07a41a78353068a3e3c7d99433293d52e67238ea108364c92988c6f7103a0dc47379310a86350c44095465a8ca203c99c94b8a96b4f448f28db6a9831b643c594c0a7f31abc8405465a8ca206a7a1cf431cc552c673294391e855196a3287090e161104a5852db855e4b6aa1bd32f1e8d519640d881f102a203ca3284a71026064c2518ddb101a50dc01a81d926724fe40478e4d03d234741c68ea11b5252d43b994530c32187c12688171a22098413194bb19ae3864736926106f606ec82054659036204499c880d286e00d440a94650fde204c9fc808f277e36a43b994b528a618641268249102e098413194c6a8cb205499c880d286e00d4710881728ca023c6cc93bf1b521dcca5a945328b209341308263298d366640a943728ca023c407881326721d042f48e21102e4cc440680350882532c7238d99258652d434b94531faa516484b826104c602a478953f9a652202aa53cb97174e2ee4a5351ada58e4c8c3be4e279a6a389aa63d32901523c426fecb871bf95196994880aa94f4c4c5c88de317464e645da8c0124b2529aa1bcb3718b62e74517880f155e30447f38a1d24ba440ca1690e1101a4ce461889931cb64d54868942b14f643a470a90ed286e127425184a71506493455d881b17824ca4a648e691352205c5a6933b28ca3fb45ac93d921e62dbc55b94291cce43d48ef90f7285e2e5c5d38bb92626378ca6794c70d2a1cfc6119105221a3bac72c8e6b1dfe435c7be8c2918324a448d68bff180249645da8ba3172636147de93f9145e203c5578a1d0b9e1c947d4877b09f653429fcd3b91021531e5e093291352206c62d88111fce477ca178b97174e2ee49898de3094e2a0c24e8993155e3044618840f298e308c3a591050bc61a4c8868fa91dd639647358eff21ae3df46148c19252246b45ff8c0124b21f6c5da93f917461c945c9877b1b0a13eca688fbca86f206c99c93c7173a2cdc5578a1d24ba440c870942d1326396c9aa942b14f643a470a90ed145e434462d880f1fce20349948bc11352519453b8fdf157639a499d94370fde2a0c9ec8ab71cce2cfc7d38b5b285243bc87a90f72992531aa1bc811173a3f9c59b8aaf143a497488190e1285a264c72d9355285629ec8748e1521da38845a688171fda43cc4078a2f21a24ca44d4946514ee3f7c55d8e6926762d645b7942921ea43dc99c87410bd2367c5e09331278e316c608880d1862110472392c30ef6) (ReplayFast.packedGroup 6 0x39cca5a4ceb99e233ac82c4cf599ea41c26ccce9726e93ca66ed8f28a3ab38748ea8e9aa98f3d14680902aa77f3aec9ef54bb8bda18e481553fd9a9a4ff2844c81d0b9e422277bc81d0f121bdc77b4d119e1a43daa19c31304fe3f52a5fcdc924f93bde40e84890eaa3e2a8efc6fb23bd4076367901c9b1720744089061091a1f6c2068f8b22a6362a91cc7ef2471408e3ed9022a15f17249604d899022121c81a8d89215d4ff640e914b20764ff477b5023903a1e4c81152fb82f636e2740c1f31d0149de40e8f638f121bfc7b1505b82ee20a2797c0e901f232ca8a3c1b72455529e85e8e9ea7c73c5c74293e2a573384ca344dcf81a6373a867c41d1d0a178c3f786a69f473e8c6c551458c3245128a7c7db229d37fe2f685eb1bfd4aee53a92bb1d393f1618d8fc49f57397ca348fab2855532674b9272a703202c0669380a86350c4610542f94d629d4a178810a35b2a84734537f937e26f406e937ea6871c343b9537fa5ae4dfc7f0511d8e9622bc3a3548f9cb6523a68ec6fd094a1d227d3d22522ed3e264638f88a81f2dbca145267a7ea3fac4085465a7ce5192866c811219a499a7eecfdd166d499e7f593f4a09307548244e41a316103484e52db8c621df2a47ce5f28d15176a2e880ca39347243b95389a712203a9ccc81b0cb24e62a00c08f23dd445640a819d013245da95eca75257951ce40b8b4d1fda51ca990c6e30fda16ac8145399a7ce5192735c77d0eee136c7044eeb9dd639aa6bbc80f1b8a14840c54fd79fa23f5a6bccd3d1035533e7b987cd21493f867f089be9d9b205c3768ecca9374314a4d90c89c7b2ed471e50d7a67a2d62796c1991e593a4e74988169e07227478153f988164fe2979c80f094e46dc84892f31b753bfe4df8f551379453e6db914f221712147b1542f9cc652928efc5c924e5393e2538d9e9cc339847274d5f894e357a957c49d0e854ade2f193a0a8eb51d495b4d1fa57a3a72979c5190a3620aa898c70122614d5672890d0a88b2dbca165301973a4492763c07120c5409699489a8a02f405c6da4d5f8fde17ac9d04d738bda4e8287ac03f20994e9e5d48bb8a7c7226484054759506204ca3a93e3274d4a3669a8d2f2519518ea318812a8c351845214e59a78230927c1ca9715323e0c2c08e8e9cab4b14750520b8fd2482a9abc48b20c932be9749329101532ce6598caf26ad4ac66938d2b25614b3e6938d2b259d4aae6568cab255543ae8758e549c2b385472a50ed9c2a43b2775ceeb1cb139867758e60a85350a487a5477a8522e5aa16d429172937be6f7942ca207440ca164e69957a39a2a15ca4f285536866d088189bd737ac40f50ada15a207a774cd271dd144c632d91309a7b4cd469e4dab832636aa9e9d3d3103d49c63708817217a1b949388f44a74b4e9440b4e4d9c9a2052966cd27259952261679488a60b1bf498253ad8a6a4eb288dc08d223545ce8b98818a31f16c48c753c9a44a4f227dec44310354db69b5936c9c6743047194e2ba18238aa716d0c11c59505e08c9416a987530c7de543785e20bcc73d54b59e8e52d2768ced1184153069768deaa0b3416440e4ed198461cd43b28ed0a4ff202c067927ea40f01c46da51d78fde475a951c21b20f937666ec8810a8b7129474c525ba4b63ef2a32d465088a206a9bfc2f305e236e2a26d44d184150c63ae8c22a7b32a8486254a5a94a4f6274acb9d1745399e75d8e9ea1934324733502199ae39b2a32c80d102a519408890211d2a0764a18937f102a079c0ec81111d424cd440d537f903e1f94383881526fe516c40592a31d7150c64099431240e2042a18c80d1d2a4084a328ef91016206c365860f21653a5674a881528ca50c40f390210db220340889339266e3a84999881110364ca496994c1081e183c2208443102e50dc95a9477296a210c8f2877d217a1b8c6b98d5f1e0e1e0481287d31eaa18c422c4e95903e1f94383881b0882110c74a4deb86e239bc85254cba2961d2aa18d437267250c48105437a8a250daa18c81b0c1e479440987ef256a3fec3be932f0dc611046af878b0f0252d4a1384a528622042870c6e123254086810880d21c220540ec94652996079c40d8111266a3a82810c81f0fca1c1c81087cd1021438687093291016206c367881528ca532c4068111267237ac7638817282e204440d86cf1d8e205c38387e52652202c40a81110f9a1f0c2a1853f26461dcc95a932f266a357c85e8f21275e370c980835300e2511440e4deb9bd6206c22094369bd737ac40850e1903e1f9438390210f9a20426f5d4cb102a064c994880b28ca20346f58b37155e287492e910321c250b44c98e5b26aa50ac53d90e91c2a43b49698b4d102e3fb48799465065a0cd44218c5b265226a440588152996079c5e0880d18223f9c99c8c31071a4bcc7ad933303aa2e745358a751fbe2aec734933b16b22dbca1490f521ee347c5418a8b255e2adc73391df285e2e5c5d38bb92626378c88592d3102e532ca32884326524bcc5ce8fe7166e2abc50e925d22064384a1689931cb64d54a158a7b21d238548768b4d1fda43cc4068815022229ac53a8fdf157639a499d8b5916de50a487a90f7101626a419a832d071a4ce462d8f5b2666075468f8a8315164abc55b8e6723be50bc5cb8ba717722f049898de3282e103c40d8c111862)) (q (ReplayFast.packedGroup 6 0xa8c5d853d1a7a21dd26f8c3351be140f69b59509049140c681888a92079334e59f8cd2aae3123427c556f9a9a452aab6c60f0f0e5362ab5d2ad25a555a6535949a99a34ce4aa1534ba6724d2a669d4731721330640c8215110633046698cd1211953dea7b8bb0aacf1e9ca0e55298c3254a2ab2d3e51fc64a6aab1d2af093a53bc82e55618e124d627aecf5d101d557e3c9848d2465557640d867325a5556e0be88289f3b085412893f11f3955669b583170ef5555e15a8035226d555618b8331061d432640c8375055241b2862c31727ce0c3aa17c20725453eae9178a6b1cca396c7d5942f1022431486493ff2536372c9324f9b86e23f1c10a875705d535fe6918d2520fe1b848424d7b9af635fa7f2ca4514862a5c54c93ff0b0a3f92769c81d06e2471ca428ed301da36e2a42c81d042652126bfcd7f1f35554e10a948ca33f414c0988e10a307460c8cf555183ba074aaa5d3ff2a9547c608f823b23e1553e3f887e5246d553640683cf23f5552e7f5929b102637149f28db8a583207437b92c09cff203c1e985131cfd501e4069407232d4abe3b292aeaa9348940c99168a3cb1c248f24d619c9207bc8dc4cf799ee3582854c81f0fe21fbc8548193102552f6a5e881aaa8f105c35786a6995b02540168cacaa8b203c7e788431db9538e20e87ef29c5550eaa08df92a7e1884a6c55418e12187c3be553f9bf23d1c3bd553d903e0df440f8391032642a2a11d1db28464992678ccf120a554ee30c84c90f5a47229f0c4c91bc2133c40793e11d6d54e626487a70ef550dea1b9260a57b064c4088a6b2579420e0ee9082aa6f1e94a455197901a13246b49196aa6b40446e29190a97b1964a5e4ecb9c92168476551b79d0a177c32c94eaa0df066c83751cba55a53ca773c813101e3b9c20b87ef094e472c8db8dbb2296178c3a65533903e379c780506380ce01b48315531888a206a924c8110812492275ec2f103823af2a97cda9267222d47894df3842637cc8365153903a12343c491529e13186478451b58f1246d2a96c80f0f4e387aa95c81524a23c82a59d36b29b21dfc18b94b2aa531c1c813c7a50ee5406e3f2901b1172409a8acce4903de45626c1d33303b2360a947cddb094e4a3a980d25926022edaa93d2252549549699a858b1d6d44c630b9130aa473f24a7b9068aa431324a6a4ded83e601240b551899cb64622917d22f1bda20326b8cd71229538c611a8e30996b4ccc2c78f349bdf37bc521910324ba287450d88671489428e407880d022a1382987c8130fe60e02861c81d064a1e6a9fed3fd10194d8e9b1881ca937526c4084d8b9b1620329f1d3e3103143268648e4b9c96430a656ccad261d36666928d98a9db392ca764d899b122032a64cd2b2991482e337920aaa2b34b4a8a4f0f85921c343d38f0eaa0b541440e54f5a9ea2032789cf13101d53ce37d94f2a07f1e9481f4f2f887a206aa6bc11b29ad4f3629c8533279950ce11a9432995732ac79750a7888a20527e2c2351f894fe69fc8818a51b34dc94651e58cb647929e7d3cf103132ce6558cb29e0b207c78290a6a13342644094f2d851a3cb2a81d4532a053c0e4098f032145534672494d0a97742f4a5d5209847e482292ac7c724a94ac633c92b0a32346445d74fab9f5652aa970c81503264b8280dd01b103d32e665c8cb524c9547e65f8cbb24c93e769b594d8a2b71e848ad4e8d9d1a3e72663c317198d5476408848d242a16549b254559b9240428c4d18928a9478640981e723c1546e8d38f2aaa2b20346fc878f2a294cae6ba932aa6c7471c9b18db8a1a7434c894519197624b648c853879a6e34cc3d39386aa33203c0f78facaa2f20342ca8fb8aa2b120c919551388762052a88c031048d543e38394feaa1b39ec0dd9260a9b353643bb550b90be414aa84c789006a2032a2ec80d0636517291fc80d0b22131491f5507902a379c97491aaa62f4c5c6da4f2d80d23cb2a82c48d0f9640eaa81c5ed0c6e40aa9f8c31727e1540640d867125a553fe3d2861926b147e63cb91f8a9fb3dcc3e590a4a9f742f433792b4a9f3046c26c8814a8ab28bc407880d1436400ca2a4f2b8e161e9c79554f78d6a1aec41554d58dee5352a46c281291953d62ca9134a9e7171c93952018f4e1c1c90054f19fce2e22a77c7af274153b68618e9ca9d71b8479b528ba5163c62a74cbb724b1539e1c9881b088a2052a72c81d042a4e32a71c6e51d4549e693c8810a40b20643319204a7774eec40e54e1a02244a2685ccdf1a15537e3e594dd8cde49aaa6dc80f02260cc4789503f902e4ce4706902b10f640fa760cec129b323443ba54d7822236a440794d58f4e1dea84fcdb51d624c3a6c3c70d0f4e4d62a52c535233d4c3e928930ea0d32064834906aa39b29d49268a912399395640a81d91ca952f6a5e881a9e77376c2538fb29abf1ebc6af4cd599aa3cec6718cdb20d5335666a8cd920d53ab640885951d59337640b86e10c3217ac8424ce599ca337483554099bc25022861ce5b21b628e4a348a772186529440854d3879e1e4c27c52fb8f121dd28f1cebb0d41526e863949aa4b72a0c92d5487901601c4a43526594862914932880d2006203c8f192faa9a33aec23390189e2705c40208f4aa5ab1b3496a5023a0462072717cd051c5d516636c83cf08b152d69d594929ce7) (ReplayFast.packedGroup 6 0x4692af1c7f10e9557868e98d7cabbf0dec1be922a9b1336248b28f8d9b76452c7c655dd901e01240f78cecabb751a47098e50abb3510c7098e6499e74ce4198877aa8bb5174679927aabaf530ca0d55d59d0a4f7aae9d569249955362ca954ca3f70f1c8fd55d1a1a2510aae7c67125113ece75d84190836202c40981e903263ecaacbc811081e1f6c7565057a8a608d440b86e11a95415682a887720ad34369f98cf51a193946728946928564da49aa5173ab7e28e4a159599143a4d527c4cf891031523e4068a1b2006523a7dace5f288e28748018fb514353e262e887db1f1245ca871d0e32b2d570e731956921d256f4ae155cd9cc655a4874924d2b854dd69ba880e9bcb56fc6f2542d96e250b2a3bcb7128ed50a65b89428a1df2dbca3b533da67a43baae5d33d16b54cee99d90eeab934cec5ad4e69954639a274ecaa31d3937be6f78a78ab8f37bc53d50df9bde437a881d10314f155a68818a7a9cc7440c86f522fa45e398a732d22f1cc9397e9178a769cb7396c72f50db9cb6436a728ce511cbd392e7259568a7634ec440a51c39952470a8c1cedb2305564e6969592aaab08d4aaa4df39be62062a4dce4b2935427e3d3909eab8b198c92052ffa5fe203a779cef3101d5676ace8814a92f1e94a4b4d7f9afe205a9a5c7a7269541be167906ea36f34e48db50a98fca42a2a92d2252a4932b611b8caca803500440a4d998a8a366276fcd271dbd45561599154a3cb18348f255159a5254528efc65b23bd32ae0908caaa49734c492553e3879a18bc31593e2a9e7182c33694f2ab6f18b47bf5597a1d2565a792c1d91e49495e92b8aaf2b6e29ec70a946b14d64732ae1d46b1c29565eacb8e14ab831e3c3078774ab7f394486d55bd90262a047f5957aab77033403580b2aacb4ffc65c93ab2ac956e61088fd4ab135624222881aab6f437c53d90e8ab13562486d910321be2abc87690e914d629e2ac4d589103556d67a38772ab671c1c99855b1a6461dfaad7c7a52439499ea618d84a353128c25291a9101d431e8639266ab5b3e14a0255aba0c636e2a55c4451035351e6a28d46a13f383499c880f20a6217c9a5520fa34e4a2a92dce7b2515467e24e91a59a964692823c80f0f5e42ac70f8dbaa517386485e928a9be307d415f8df0a6eb43049ba90471026376c0f9919ea4cf499c92d52a9842a4aa2665c80b0092521a7f9c7831fe533c605d80b919e239ea7f1d2d729463f8c7d452f99c0211627fbcd672295353e8368d4f0d413abe405808f03d24e02ad2d24f25494d4e9a9880ea993202c047927e9e7f196c79f4edf9a5a3b7ca645033806e00d48195581903a1f6cac04d4b9a964212830c811081a41827dad1d9101d51cea398fb528bd569e405808f1cf63c8a88fd335088a3b228c1cdb70906460aa54d45f2952500c88f4e5d8d861a6aad4c8111036110440d95a9101e3974ad395a510360d5c1a486210c3e4c3472393231c1220747578ff7101a4304a0b83231bce082c83855a9ab4e569440d835906ae4894a2980492b5206740cd862103de187c99a86c508821114704928725f21f2c40c881d1996483c40681110646427c7ad8fcb227e469c09d94ab2b3e50d2ad4c81b088a2052ad3c81b1026064c2228814ab4b3cbc40555a39032197486a4fcf8896202a84fcdb5005e427a7c8c6f71f21495e8818def24ba436c517925714353f5e4078edd1fae3f3aad0c235024a5552779c0491de54bfe85588ab25fd3406999858d20293b1e3f887e51e0943fe4df89bd25ae11ac87f4eaf89423aba925cd392495470e8e18ec69c0b20343c48e04aa17542c708502b969a205c7f690f29e974ce43d387a51c1a3d2c815880f1e8a340489c559fa6723a6a9d9c619276556760888eb89e4b046c792559b9bce0e4c85b5599901e28bc801958cab2f4734a35503d901e044481e53b1a4a24ec2acacebb1dc946268c48e64a09f413c40650f18bd24f72a2ad45523214e9640b85eb0f5e4e92a7bd4f7175d34ee40b8d3b1afd4a262f59288a2ab076c1c6832722a943be87790f128062d62a0ad1a70dee5052a55c5ed1e8e5052a89d51313523944a5592bd088a206aa56ca6b23994ade3f792b72ae9544ea8994ad08764af2ac9c8170dd2179c83f9084aa27544c9129168a6a71ebc9a955138326544a868ce5b21a13f6e84091631fb5564640e85cd0ea640c2a3ad4751d39563e99c8e0d1d354af640a8aaf257a3a72ac6ca3928d1562ea358e69257a2ab2818d03110395626728843d135141f611c907cab0f08ec95455858fca19743e1558383c207ac4145581903a1bec911557f8e8a23443a153b98d264ee2abecd272426202aa3ec7ad28f955ee5478aa4aaf3167c2d8882aaaef19b4723528fa8a64fb2a84c7872a114df624d937c99a74cd440d52598dee1e9c3a45423a756508a8b0c0931eda3a0c10491609c771c346ed8744a77b1e9c9de4ff9a296447287ec60f243940f607d816d2a895426a84936b2079413e0198171209d406e80d881ea4532d3499e8b5921de48a4786942d174e43f4972910517724c4c9488c1918523df47938e611ff238ec6128c15180a49645da8cd317454b2625392c9251d352e6a59076a493163c92455759b76462c20b8574a397127c3aa86f70e8940f6a06903ca54708149514f519b6e3d448e55573975e))) (q (q (ReplayFast.packedGroup 6 0x4d0ab27c0ad1d41590e98e8d0c9e6f205c2f586e110161fbc79b928b2c865794066809f1b9237cc6dc564d975e2ec415182ab237557c65c891af17464c4c78591f328f644146cc4cad980232b2692d21f1a4a3082ac9cc012b25346e68d95f09e4f20741b892749a4b43ec9728ba31e264c4c73a9109243e44346118eeb0eca4c6ca9a8d24a2fb45f498d5617995220647379616a4b7202c6e585e324b5479e75d93ae9fa70c5c7e94dcf84ce09646e75593ab26479c7be931b1e4e3baab25ce132b19416e98d8eeaaab7556c6e2905aac934c6c730521fa1f62e8c9728f13243d423640c82b52119544665595f2a687207410a82b506e2205c2f587a50c321b8483b9343296633d46868f852a21591e0188281048d37765d18ddd287959167288e131bc9487e8829313243d32b66028cac9b3344346148e611efa4c6a656cc012b26479c7be931b1cc23c9e793957d98224422692cf0b1efa30148f35107980a564a7eecb4b102e43cc7ee933aa0b72ebc5d8919105560a8c82d542b947250aa895d12b184d4a469489106ab274a4460d4f1397522eea87dcba721f5439e5d38bba9cc7398c87350e99cc643a286fd0df21d1443662d910ca1b3316c86c531b98b64c6aad5c0992b554b2e965880ea9b7536c789543b8e1a50ea878d0f11b6d586eb0d8818a41714e49054f799ef22042b06d60d1025470e04c91c29a5734acac94d239a463494abe5083871e420a82ad055103948be72f922ea0df045c83751b79a6646da654cca9195934a66948d98ac27584ca684e5f9cb6397ab21c80b019e00f49454d3f902e1e949ac8d3f210951a685e8e18a2bb204c3f7915c9bcb3794a34564184125422b1fcf0d21f157fe19195fea997404429294ca99bb337440b50c99cda48ac03590c8a31b4ab48c68db6ac7b20341e6917eac773d349ef56399cde53f29d4c03d1db9412e40683232bde412a9ddd3bb1039470651891c129862a5c54c924b283616149d44df186fa37c2ac3c2152b0d3eae9478faaa3e3010c8f84d899a9a3622841c31506ee0ae484156378c32568440b504ba09636e2b12ce532c0157d6afa93f4ac5329ac95d52b9a1b628e495c90cb2c525892b1ad0ff29854e569479480a28f451c73653aba3b64eac9ca54778f4e393aa01d0ef280651da947c9bf08e226f29b6c7090ee553465a5881721ae5342789cf1326724db43b98ffb251d562e9f49296a8e72d045aa9472997b3f749d1524b9532492c54b4cbf997e32f49e24ddd9a5e34c49d454d1a88a3f74a1652b9a572396a9cad39524c945768ae94d11bb952b6ab494ad2b15519e319863528cd415e2f59056a1c3438440b5405806a0ad410a955710f65012b19d6291515507e3d2941eac630dec1b355cf8fde106cae7562f9e86579aad5d5dd2b554be67aa92f8ac5b52a45c855db9472576a8aec8130fde4572b00ca832c0158ae74f90bb1f1d36062f587a50e96360471056299cbe384ca2351ad859243128b2d489290e36d26bdcd7b22ca36ea740cddb1d01587eb0f8feb2359589e222881aac3f511cb0f4d0990320dc4684562595165592b11c13b26c55886a2f9476a29f20742e8914eac3f2a0c545910b1cd1532ea659010a4171f2c905561daafe376c84f561b842a0dc466f56198282567ab0bd5f32c2b206415a80692119584e86b9602a06f2ebc1558bb0aacb4f0cab295e6a96b32e4a5a4f7995063de4409542d967e50b2aadcbaf1762515415582a32ab5342640c821520ce4fc46638cdf1a115806a2396009a8b511c7a14d71854e4992a65c52729ed46f68de94ca9fef3fdc6b84d499a92351481b4eab9d5644a2a16d5cb28593de653591811ef1442e53594429ef3579cab293c29bd320743ed86651bd23de488553bb859e4eea934d26921355846741830ea0cf206410a837120cd4b6e31292daa11b206410a837121193eae4d48e5114d629d4545881110163eac9ec960fa9465202b06c1932085582e405806f019a3c62b04c81d25da41726d4c70d1b520c2c3b956078cba1f0aa1dc2c928762072b02d41b27ca4ffc9e255959d0a5652b01cfed2889580654595e69f870f347e153859016204c0379384abff08541294e819d02204aafec673103533763d28cdca09b05c4020904cabf756f453691ccab932cfcae45249a4922042aaac2c92aa94e169c29000a0531e8c3f59028aaa30e34aa855f9a2ea55d277dc19d249d3b16868944327ea2d2c40b941b21fe385aa73d3f52aca530a7ddcb411f75388e71194e710363b14a558815024a4cd47904ec590261f9c40b8d271a5a206c30a8ec50e1e179c77d87a5102d3bee77d95e5abca205a8cfcf2d249d388e407881b102e179c3878d271a5a3b1430a88170f5e1f9471186e1233d53e6732944325ae518280ac8151d6e219480a4de19bc204ac40694f9101d4ea69d48fed102d57de72d9599143945ce5179172abeb508ca21542da88a50b4a01d40316a94fde73293f6abe732b46da55b984f656e2af8d22b049957be13d8211049957b66dd8d690792354c2389078abd74ccc2c68f34abd30e4c164830ea6d34304246881d06e23912687d44d01aa3cca957c743255e343a72dce5b28d250ac9b490d0aa17542c40755e794d620449e18e9d1fd62a0ca214f7b9ee61f2c7bd4d718fe2578c6b8869c9fef3fdcaf155e58dc2) (ReplayFast.packedGroup 6 0x370c40b8b4d14624d54ab6933f17822cdc7f6958921e629ac6088f0d239a51ac9ea9445243e2e447a08f7908824bbaaa8d16d1d423c84aa883912a7229ac5e093b31462473453a90e3102e2d349aa946b1d5e40ac6088f0d2c2e589c4058ef9101a20743c486f7102a023c9d9881703de4dc47505617966e0ad47f693d5288a487c5c88f411ef258bc96f92652756479c1078409015a585c8364d1fa646466a90bc6ff2c4e3be44068789102a049c90b933f0c3e4854a6f56179ee63ab2846c80b211a0124b27881d0dee3d7cb138aaf135256fc77c8a1b1ca255a4ade946b2b8620343c48bff103630c45c4881503de023c5ce96171d424ccc5358a751a3e4cf478693b317822d34b09920f103a1bdc4068789091a183c70d921ca41f3d045c88c11243d585eb13880b1df2203440992eb2c9e20743c4881b102a049ca6c844126454236b27881d0dee589c4058ef9102620343c4881b102a07bc04788170f4a525ca0484d31d424ccc40b87a5101a4bac37b8789091a1fbc66e85eb0dc24ab46a491bca6e3183cb13880b1df2205404780a726e2570685e92dca0bf479c82f5371aa2a4ad47de92acac9f206c40c962710163be4406881503de023cb27866f2a1e1f94383881726e2064c79695c122da3a84790955107220d4c1aa908d2c4e202c77c95c1101a206cb27950f102a023c0f78ea1102e0124337860f28d1423615a908d2c2e02ac65580fd21924d2c8ab945326b1585e405804910320dc40f7808f042a3ac4b0b920d241d5706b13880b1df2203440d964f2a1e205c40a93711d5e206479680490e0e1f94337837103de023c093812102464944ae08e6f25da370c1069285056a3ac4a1791a71e0e48ec94593df267e36e406880d3241a48546e48e4d29be0e447a653719016589c77c880d1036593ca87881700921f94337881906e220540f7808f1026482c29c93711cba45b47509333056a085465492831016023c1ac819b033a0d5c6f3920d1d62483a941d2a507220d4c1aa908d2506337c9068e011c323c647f490bd057a3aec74f8f4d842a0dc47a682ab1b8a590a72ec66f26e2543c40b87e510320dc4b138815024e04840918e6f2c2a0ad410a96171d624bb46e191a71e0e397481c5469814e51a495a51e7853e0a944144f378fde205c66e85eb0f4a3f4479b80a525154f7e35293df217a479ab27c81906e2206cb13880b1df2203440a81ef011e0ad410a964f009232a489f916d1d424c3c7908f2d1d5e0e4468c8673051639bc1a695111b8203f4736964d28a6183c991923b22ae3ecc6dc80ab014237cca538e18ac9b4c3cb1388152c9e32a440588191e5a4bb489f8ef9101a206c047916d03de3a8479083911a3239bc07e934b1d5e0a2ca888e6d17822e7455789a914363944adf956914d64734a358c111fda012410a82b506e230c45c493590dee55745a6964d2c4e202c77c881503de023c89f8ea11036593c9878f21101a45b41c88d19103232a473780fd26961e3c2209542ac9b2cdc9ea94452c9a1324a598247006202ac686906cac9b30045c495bf1ca255a4557881514d6438c8158f0d21f64b9453a8819146238449aa832d2c9a46bc98995931cea30148848f0b221a2e8c7758b9126363d047be962f296a30a268cc80b10323cb40ee8ca90092085415a837103de023c8469067215a48340558d192bbe386478c82bd034e4c9c98e91bb048e0cb43c791851c214c3eb138815101607bc047913f1d4207748b6964f182232a40248819042a0ad41b8881b1df2204c3f7930f0ce60a2c1468e6f1782379ca8892ed173a4a941c88e7b2192496ca29860f2476455c05580a120da386478c8cd9057a36e41529326a4b72e24b138aaf1352286c72895bf2ad2205453591cd28d6438c53a8d1f267a3c345a690d72c0643ec405804910261fbc04781ef24b607746188819101a349440987ef2c4e20540ee93331016012440c8215101a07bc047878f29b2132490e907126721104aa1507199ce41c482a831f048650dc6ff928a9a4b3d045c88ba31e264c4c6f18d2518621e247af86f7220a3dfc9ac910d26723bac74d931b1efa30a4a3d8f0b2ab6464418f8d151ba134966008d24a61f206410a82b506e2202c04790672c2a586c856920d1a32386478c82bf261e38a2864c819042a0ad4864521d901a1e3ca6c84c909a6204c3f792eb091a53cc90e8f511db64ce49a5841b1d36376cb1e94b69cf7202c2f58f712516027c6f98e7aa61f4c3c71f8382a27f589c405964f18223fb440a8ca90092206410a82b506e2206c6188b89135256fc77c8a1b1ca255a440681ef011e2abc09381211cde585c83396152c3642b46e182cd046629ac3f88d19227e50bc8d38b9d239a29d48718bc128d63e445a6902b1e1a3c1c9a1860f166e48ec9ea944d1b72511472e881315064294a9e919901f62a2c1c693c31e822e4490f8c0129aa1bdc679900720a649840bb8ec31c314d0eb13880b1df2203440c8371056a085440a964f195204847379617059a08cc783812729b13b0e15e93269cbb188497592ef255a106c72e4f078f121e3c8fc8d0a9f23202c024808f0c321e941368f911e0e033ca598d0cac9f206c40b86e10c32593c33992b4ac9f206c40c82b52c4e202c77c880d102a07bc047908d20ce586cb2788170f4a18640938f911d86)) (q (ReplayFast.packedGroup 6 0x402cb13881510263abcb278ee3103619641c683931016012477c880d011e12343c486f70ef63fcc67987a325fa3aa49ef91e32a0637fc06880bd24fd32b640e915720024a2c8f18071201257cc97691f9041632b2a86c40f2225455e80596271016205440e88131d5e0e341c8886f01a202a4051915704f609fc73695df2a1a03ec8225009ac9e3f9c5ce900b1fda2cdcac49627155e26a44058ef914363944adf95d328d64cec5a693d5281e43dc40a8bc118024b9440e88131d5e2034357900926ce500cb00859526aa28c47bb8e1d1d09500e6008b3717820e4c6188b3f1e82500c8d7931325224434775931b1efa369c614527f9cda577cb0652fd8d9a165c97e55f1ac4e202c77c880d1dc620541c9881b024e495c409900b02460484b278659071a0e4404794d90f1247e440e95f10fe21f9481a927f10361964969527fa4fe103c36792b5265e51448899081217a3d1c7b99163275e4b7466587732c124ce43d3903f1a0a50dc68a8cf0abe3589c4058ef9101a20547718393024e53643c4881d23f2206c92b900b10263abc09181212c9e19641c891330092023c969927f27be478c06780d12be242f46658eb12be64bb4a5d820b1d7e0cb48918cf4abe3593c40d8659256940d67378f2d215949feb13880b1df2203440a8ee30726049ca6c87892c9e402c40d930524ae20743c1878d23f2204c7578123024219641c683910092023c35692b5217a3a3c665927f1b9a40d2656cfd5234e39b41a18cf4a06b3ac4af992ed04163afc7ea8cf506d248aa982c78f0c1e3b0292bd62710163be440692eb1036495c2209322a4af589c4058ef9101a495c8fc878f25d62054093964f1dc6206c32c83932016023c22092b5260a4cbc85e870921e24b743b991630152028c81f824904aa091a92bd62710163be440a8ee31036203497581270726536422093229dc7593cb13900b10362054405808f03de012477c880d19523b8c8058fed2c4e20546548aaf1352202c77c8a1b1ca256fcab4808f03de29ac8e6946b14ea593c40d865924ae3f9c5ce913300922034092812118622f0481a88131506064c726916b1516077465687890f1e47e440e8c01166e4cecaf8964f1036196496955f1969a4f54a0790f725ca42847a090ef235e4c4caf893791026202c0248f2d290e30445c382bf24514de675895f325da082c9bc91a727261f949454ee39dc63ba440952299e6648a2850d0a128a651a2656c9a92c4e202c77c8a1b1ca220545358a75206a2a0c54588131c9a402c65481211782049461881271fda2abcadf9569239a51ac40d92572c9e3f9c5ce94d928a61864307861f0c422d348158b3727aa503c87b8cad2c9e3f9c5ce900b1fda26a4b13880b1df2286c7289257155e56fcab48815011e07bc53591cd28d6206c093812529b21864815860f166e2d349ea940f21ee188430f880d206a204c0c98d01195204845e08c310cb212343ed8f5f0dee3624a6a92d50ef63fcc90a8a310f464d547548f7918224f3a656c81d18024b948508f4121de46bc98995f11bfb1f3438392152b0957c640e95f11bfa32b2850d3c328fe02c40579156a06b402c4059627102a32a477c881b2c9e01244068ee9a5d61964b138815101607bc0478441264651a49828ee9216157c679694c0a3c7202c0f792dd200242f48f153cfa79e3cb4a608f8b0e721cec9ef53cf970e4f3ca228f412be13aa64068fc90b263aa481a5305a8a24cbc977500b902e206cb27865925a53626406848d0fb61bdc3c48d88aa8f17ac37095469b4f304473a4f3d8af23cf2b27d64f2c4e20541c981251b4e402caaa881ca267202c04782bd01a64b72805d64f2c4e20541c981251b4e202c77c880d0f12123404791ab033a07bc748900b1dc6204c96483311d424ccc40c87ef2266593cb138815072604946d3880b1df220343c4808f235607bc40d92251d423b8c40987ef101a123440592c926664c1420d90a125464654b1e8ef2a5471bdc3f79303231544ce89982b52be608247378f6b254648ec8d394150dee1d043a295dd26061dbc7d15305a9e637e49824da7ac4e2054b27880b011e0e4c8d5819d03de3a446d38d091b4e3cdc40e4d09903a0b2440c837122660ad474194e51cde342279bc8170bd6593cb1388151016023c40c81ef072646ac40d86e1024a3b8c40987ef2b9e0b24b1b83711d423be440692eb0f4a1e3c79b8d4b2bfa19b49568df91b7a34ec6c18de72342083420b963b2509369eb27880b1b4e2062842d08526564e82982c793265a4c141e38f509b4f205c2f59627102a023c0f78e91072646ac0ce881b024a3b8c40995cf244a3a8477c880d0f4a1e248998de71cde3dac6e18da725de34ec996517d98522e8c86c8f0b22fa3baa6d3c8170dc218641c984d3099a1dbc6fc92ad20ee352c20d8da70d36462c7468f98ac9f589c4058ef9101a20540f7808f1036593c40e848d211a1f2c37f927722c6482c40992171d423c841aa8345241a543c40b92dd200253743f290bd1d7614fc2a193511a3d4236b27881d0dee3d7cb138815211a064c4058ef9101a1e245ff881b18622e2440c89a92b7e286c728956903de023c5578b9d2aa22e74b27881d0dee3d7c4058819211a3cb4b138ef9101a1e245ff881b18622e244d495bf14363944ab48815155e049c928949729aa) (ReplayFast.packedGroup 6 0x103c70e8f771d0d3d664068595091a3e84aa6945520220a047ac913523f2562a82fc20f20bd4e567aa9000aaf7204c4c990db2ba655eca519644a60f20342ca9306a48b0af4922557b9506264c86d95d32af64e546f24fe5a5fe4df46dd5645ac8a57da8f8c09b23e14bd628983c92ae14c1e2699306a747204c5408feb2745334e40d840f19a647948fa92f520a1520e24f87ef0eaa1e9437b91fea48f102492355d1901e28c4ae8500d86320b7480651dbaa3e476c7f1521b9352486c5178a1d101a264ca41928f1fc958be2f692ae9d9f3b3c7ab92caa90728744d48993145e486c7a09482a0334cdc2228f5a9c9711846be55d1a3b25742b0ed61d2239508e50d880d1326308461182f70eca1d8c7d494231c9547b640781f323da4062b07ca831326287472d8a751516204c40693c328ea39447298d332c1d3eae4d48a8313264344535944310263eaca4d4f419352202c65c8f409dc7264c7715461a5d2418a771cee328c258ba6ffce5f1515540eb0091dc9bdb0cb46f65265a4ca530a885c99321a24764557910b27e942fe26a90bea6e7205499b843d26e547ae21e91eb223d557e09381112abd53c678594f1224d41ee40c8fc920f53dd67ba8b88a3c7205408881ef223d3f969fa8fe529853b8eb1790031fca287477150999026105c2bd909899e71fbc25385a12ae94a563d785eb283a12743868ec729dd46369d6844108864632ad7c6092b5d48aea8a8e729b9b046c18c93e72bd1453e8f28e471d5141eea08907aa8c326fc4de92d708d6518297bc37105264bda6f4c60f0f0e17446f4914f20621cec966563186d658c2980c80d1bf2557aaa6d54d1019567eacf9358a7a32034a8a878f27a1557eaaf880ca24f449c9804e959d2a3c4a8cec81525d2468a804c20b05964312af9c2ed05e220a2a38d1c705ea0bbca3853a982e24ea271dce3b1c214b8e3c79542a02f3ac480b52df9032290c52292df23ce05fc97190669fff10f440d50a1995a5134140904d80664132656cc2118463e54a2682f501b232b274ed1c7278d4c1640d860f260a4ad4220866d1bf156861c995a09ca3394453a899315164f0c74e924b214147f68fe813f2b3e1df2a63d271298e3ffaad0c2c92b414b7688190e89f170c5c11a821104f609427a4c9bf137a3ea42398f48a9630a04a584ea99e8e3ff2a37c7a710364d3422184411e8e51ba6cdc4c926094d7e221881a9b3b36749af8d9aa2af01c4105924ea10f1d6c7e44d9b8bc6366c8435403a5ae4d9a656c0db10514e267239388a06b28bc81a880ea43728bc4078993101a2874868921aa96300ccaff4cbf997e52c2a7cc81b0cb24b4aa09d4131b75486ea21921b29f132ae9a48dbaa06b203450d90032ba151cea398b90a64f203c3d684c925fd43fe87f90c6a1df2f047854f41a946431ab24c28b051a493a72cce592c9153e64c99443237e3994a7c8d371f5132a6a51928f28a9385e3d686ff0c321e247704cbd9696205c65e8e16a1433ea47325469a25244aaaf8c80f094e1ebc1ef85a91db144ce40d866f25a53d2623a8f48abef436cafb500b9bde56f2b03c7cd0a721f9cb034ef99df2406c40d53ef85024fbaafad54b2be951e65d78bb125b20a9c35b926528f13d8e8b18215103a12343e58f62a037207c33787072035479e5218a4525be49940bf91e6a8f3552ca3c4dfb85a20b4c6fd55478cb2551a6fdcdfb1029366673a8c311b3137ee7b68dfaa3371bdc24687db0f12466c2e4873326b2198439d908a9f1b12343c48f8ca19f1b9432c90ceaa8f1fbcaa355218f1254829e5c4c927953b8e91793c29b1757ac6c5564bac96396a7becc311ef9363e6c78f86a04f186481351478376451a77ccf2f1df1593e90a94dea9c719b4a71516d824a049ca6c534598564d12911c81d0e02488ab24cfc12c9139667b794551cb14d169a29649a1b25922704d36f1c11495e225881a9df3589c55789a910163be450d8e512b7e55a440a81ef011e495c7508a6b239a51ac8718a7522da593c771881b0cb22f041c683911fce2e74805913300923fb4af8881315063abc54594690c32183c30f8621169a40ac59b8dfd27aa503c87b90a11fda56fc77c8a1b1ca255a45578815011e29ac87191cd28d6206c30c902b0c1e2cdc5a693d5281e43dca298813195245b45e0839318620e341c8886f101a1e247af86f72a7228c49aa8c111ef23d0487791af2626378c882910d1dd64c6c7be8c291cea51ec5ff8f0b17462e445c382b51e5a0854976932706f640d4655913b1cda32b2850c81d18023ccc85092e5280551a68059627102a202c0f7808f24ae3a84b27881b0cb20124a344cad85b63f52af8d6271036202c77c880d25d657c42209322abe3589c405881503de023c92b8ea11036593c32c900b009251a292bd62710163be44068ee3102a0e4c40d8127260a048c090964f0cb20e341c8900b03de023c92b88131d5e57c4a2986190c3e18846fe8cad0fe21fac3f091570fd61fc4406880b091a1f6c3c486f725fa1dec7f987391d523e2c81a950ca2af20748ab92dd200242f475d80711d3e57cc3549009041646748fc8dcd1faa48ac736836903760bcc94a4cadac9e3b8cb138815103657c430f86211bfa1864a29900b24ae204c757880b1df220341c98127260a048c0908659009207bc0478cad28a6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e9c2078b87155e264c3bd878f0f06534440b8fed26e6286c9db88191a76206c40984c90f4e1dec9b98a1b29a2205c7f68b4d0f1e2cdc3c193291782548460092fd1fce400c4d48b87155e264c86d87eb0fca1f8477f96452ba65734a3590f327aa5114b1f92e51ca658048ee943d274e4c4c79b8f0b173a2e8a9dbd48f276e354c87f89bf137a11d4239846b20f61b8c22994f5268d365e97590509fb73f6c40c50ff98022d3486d95cd21e62cdcae9946b27aa5114b1f92e51352394cb0091dd287a4e9c9898f371e162e745d14d539032196497e86cf0b2a1324207851307923e846a38d5320f211bc93f8441090641ec99186e320e5534640d88190cb24b4aacac6e1102619646e495951d0a42ecb065635902e264ca39963528793f6e7438e851fb53456600899321b655a487490d1288e51ac68a8d1125ca2d2c40b8d45278653448ee91af26263cdc7858ba328e643fca1e53b7903213243d393b70f9a1c1cac287731b2e350c90a527f8792351c6a9927e9c0b12347024d6f8b2a121c2738d6f1b7534ee99489a90f4e20645c38aaf143a34ec86a8fed1eca206c9d0881d18022e747f3865929f22f045a694e9094e3fac3f784411cca2cdc94687d918224d347238dbd1c9e4cbc7a34e4fa78e393c6d790c314d61e7ca0191171c724fe2946c819103634eca7484411cca2cdc7f594f9169a2f0432c8fe7173a4e8440e8c01265243547b28fed143a26a45c38aaf251a304453594039326436c72d956921d243b48798d1125ca4734a3593d5288a46bc9898f7d1cea3c2cabe8ba3221a50f477591dd26364f0c7ef9403245d53a669d881929f22d345e08fe7173a4e8460090d51fda264c50e8e5b265226a44058b87155e436cae995cd28d643cc68892e529d2110440d54e99cca2cdc9ea9445235e4c4c7be8f0b174650f48ee8a6b2c1d3996997914eac774774b1d55f98326204c3f784a7244a39246b095f8a98b531495a4e519efa50fe9e1943eab6b110c36295b49b074c4c6c153a1903650849d093ad20a1480e4c990db1cb655a48748b3721da2d348798f0d14d6480c7288fa923ba3994a1e93f5174636148739125262653a49e753a194d62e1c86a8fed10361e9c69d90fd166e2abc4c98a1d1cb6436cae9946b10321bdca10932910164a1430c8b4d27aa5114ae6933b173a3c347f391af17824c4c6f189a92c1e4774a1e8ba31e1630449bc5285a8a24b0ab1dd43d235e2e8c8d0d3131e163df6883957d221a3df477550cfa6ce433a86ac81729f220626c1cf0b1e6d51ce5a594729e6f300479b4d3b9a76406c40d4d3b90323d944068d3b10321c1c9948815103657149988d83069e0d1486a4f658d9e206a86ac80b102607a40c988190cba43549db87070f4e103c3f28dfd1b863d946ca8ec500e23cec3a04d83902a206440d95c51026064c9b94d3ba266205a857d0af103936f63bd87770c423d1a9edd4a527b53cde883957d221a39847bed31b1efa30448e8505ba522441c82d54bb9f3e224c70f4d99903a2ffc7af8d9899df20343c484c919dd33c69ea91dd2c42503c67892e5171244147f394ba9a134c4c8938fa39cea58f68e88c2525a933c6a1e93931d2a33c28cad1dd1d7d4b568848f7d25a93afeb10943d27263a5475f52a3971250f2a14d62128be3a549898e751fbe50a45d192e5220a3fbc730901f184a53c48e8502f8fae40ba9e7cde326f158ceb229632a5ab407c7f78eea9b133fbc80f8e60a2fb50f48828e7522f93ba66128fc0a7272e74a144cf1a5ca33c26ccd1051b3133c68828cf09d7f4b949898ebea4534c4c8939378a09b4b64a2a8e6d20994de6a3d9109221a3bac98d8f5f1fbd3d0e8d7910d26263d0c7754ebf9cea4a4482dccbd1fbe416aa5dd1af19e344349898e611e8739d4867cfdf26354376a4d90c716824372a63d0bd0dc2531a69ccd331a72433ab25d0db2c9657daaedd1732b7e576a86ccc2b21b13df66158f7c9f8330ac7e04cbd985243627efcc291ef943ee6038c14a25b301489655cb9682572a80fcc31203d4436618910c9fdf30c47f7540fa81e43eaa14d42921f53c3678690faa1ef503c87b50f9a85243e272fce5f1fbd511ea238fdea95352a45c9545fa8be2e4a890d1211979486e90d880e9fcb3f944074cf38a6633ca8f6d1ed10154036806880c9bf722146fd4f67a422206aa60d4c1103d3e2e7c58f66a8db51b440a5247a48e20429b9c44526e53cf679e8810a38710f440d5189887a206aaecd5d923114bf63c692fc996332c48e14fb5ac8a28c48658fb51e86203a68ad0eb1fb93d0e7a18e13245d3b1640e941706464eec6da53218f564c82b02d6051d8a55ae9258fe2a26344c43ed881b081e38d2817c6d50f0a40ba7dec81d042a0dc419193bb282e39baa8ac81b2a2a3ef4ab552cd88824ee640d93230cb24ad49978db70b924ee4966546d83aa51b2a1bcd85182a449c6024d05aad6206aabbc39310365404969957728f93d9640c87db1ec939666148e58a5cf514499792e6a827504c40c542190321f6c33094209dc729ac4c98a1d1cb629d44068ee31021369ea8f8fe29ad72cdca1f4d51901a204440c87db091a35446b58f86a08b165436791f8a4ff11b483c4de5901a20643c487db23f14ea69d4880eab1739b4aff56059696530cb028cbca5eb165497a51f99032) (ReplayFast.packedGroup 6 0x2064a7c88169eab206489a881b0882580c6cb85e91b86110c7a392eb264643c421e93370cb234ec40788151eaa48e402494c526b242f499c8ccb24a247b291cc8190cb248e43f785950d9e103c40b90e129d64a246d0867f0ac2158c243855cac07206c22184411e8e10f499b901b10323f9c5ce8d3b101e20547aa9135132628c4b258b87155e436c4098a832ba65734a35960324560e441c694f917822d348158d111f7e203c024901b1026064c40c865903de48146fe87e5069e36546968dc30c3e4a2c9c294c529f64d64665933924a2577470894c701fa3ac27dfcc1110323f9c5c38fed0882110c7a38fbf166e4f54a2291af2626378c21e89a928b2114ca1188190cb24bf42ca86cf081e1e24a108f692a7e37e435687a10f46364cab85423903a30047f6899327aa51148d793131efa39d4785910917464434a1e8eeb23ba4c6c95c8fdf25ae4284a11545990323f9c2ca840f170e264c4df945925722cdca1691dd235e50f49898ba31bc63c2c6b5952a9f7f183c8f28fbeaa5730047be522b90323f9c5ce8b87155e264c69d8a312c96436cae9946b1036110422188152036204c0c9937324562cdc40791351eaa10f44d48a1b21a2476ca1691af2b9a4cec68893372706580c7f68f47204e54ac6cc8b4d08a64774a8b943d18022e8c8808e3d21de3cda6ccd603103234ec407881b266e10f422188132a563f9c5ce8b871fda110440a901b03264dcc9158b37155e264c518964b21b6574ca358f472706409c5a693d5288a46bcae6933b1a22286c54189a9226a26fc95c91dd287a2e8c71e8de3178230446cc51db9506204c4c9964b2c02476c95c4d999b3220647f38b8713264ae4a5a552ba03637f46e1861f2a5653ec66556039036110c2208f47226a205c3d2861926b149fe40781ef01324ba492880fd26961d02a5acd6b29693d56994880aa26b264c86d8d3b1462592cab490e9101e2e1c40c8aaf102a203450e91d921a2511ca3590eb226a207c7aa8391071a2f045ce8fe729f24ca440b8b4d2056202c4d48d1124fe29ac6a295e721ae580c8d793131bc6304440c8fe7170e264c868964b21b655a48ec944728d6435cb0191af26263fb46b58c011efa39d4785910917464434a1e8eeb28824c6c7ef90c725ae428293fcd3b101e44d440c8b871fce2e745188993143a4344b2590db2ad220348ec944721d22abca3590eb29f240ac68888171fda2d345e0881d17fe3d7c7c492e5166e4f54a2291af26264a448868eeb26363f7c6088e749ad720647f38b871f1235ac9bc4f55a26a207c69d8a3113262874868964b21b655a4407880d23b2511c8748aaf28d643ac40a8111103620645c38bc12652202c4d481ef14d63514af3933d1eaa49fc4098a811fd657449fa95cb22623fb4a0b9445173a3f9c78691af2626378c8f192251bce370c10593992bba359479b8f0b174650f47dd90dd166e334c7f151e39a76203c406881502224ca440581ef266e3b22898d27f10263fac4069135103e34ec40788152652202c0f78a6b13522f048ec8a1d1032206c36789931462592c2078b87155e205c30c8b9d1fce1964898933723c64384aa38d1523ea48946d08cd3166d49fe69d880f102a203489a881f022234f440d4f55a26a207c40e881b28422034994880b1aca34ec407880d226a207c40a8111103634f44094d659032103c3ed8e34a26b34ec4078815101a206440d913526524db480d51359036206433192d3102d4db640594170092571440986630f9a1c1cac2853f0a864ee4a62881d217a4cdc8288dc322c952d64c98c011e6e39d4785957d17464434a1e8e611f764c6ca6194b51fbd5346608912a9a771e9c69d84c910365344975844126464db46cb54d190365344385870920a15346994880b102a204c0f4881b20362064a6894f9102e2f0469d8d9b10de5484600881d0cb21b3c7f3859509921e9c2078b87155e264c9ac93311fe65564a29861f1bfa44d440d901b29a24cc440c8d3b0f4e4d6430f8dfd28a61324a90881d2ab23fcc3bd93291016205440981e9150653e440b8fed1b362cdc5a68bc1071a0e44600865925fa1b3c7f38595200626a42078b87155e264c86d941709d613a42728459266e41443618dc10946359440e880b0fd61f847aa90011d7601c474f92ed1b6a3f24105927f1b223a147c390650eca52726b2cd65102a202ca0b81e9103a351c238909320023d6c0888071028e07540a5913d25da346a6b2cb9d1aca42d478e924b1cc643b48798d1125ca29ac881957b28d64f54a2291af26264a448868eeb26363f7c6088e74a26b523c6a9933720a2128c7529135169a205c7f6899321b657348798b372ba651ac9ea94452c7e4b94541854d153229ac8c093c323ba50f49d393131efa3c2c5ce8ba2a26b38947438dc9226a4fa41268e6d270a345c1a0834b20b94ede5e08b4d102e3fb44c990db2b9a43cc59b95d328d64f54a22963f25ca1fac3f08eff1ca658048ee943d274e4c4c7be8f0b173a2e8a85acd65268d534640c881b0cb21b3c80d8d3b0b2a1324994880b081e2054a6892250326204c97587ef08823cf484c93231b2e36846e187091ada43846f390b51b76505c6a954d1903634eca68934d1b2d534640d94d10e161c2482854d1a652204c5e088191036196469d92fd2a421b3c7f384c92006)) (q (ReplayFast.packedGroup 6 0x338498e905319ee58229e0d359256a53ec8b692fb26721b946658f1119ae4dac9768eb119ea531a659c1e7024203f46738cb29b13264ca148fdf1b0a3624a618c2519524f02b1acd171b3a36ea802c81b087a202a69fc8151026206c80d819326e55406940881b2036204c40a8e6b103a1e24a6f853f0a864c8c8b68d3ca503206c80d8813101a20540c99372a3834704ab5d56b27e956ce99187e50dee56cc7bf92c321e217a438c92809bdb55cc81b953526ba20a407d8deca92b206c40b86190dc217aca4a95011a7d525640d881719ba3f445a58b371026205473581e715062abc4c990db101a28748ec81111cb6574cae6946b26764f54a7c9495178244cc5c48a31200a4344b0091dd285a4e4c608843d101626a4b1a8e95262647cc9bc912714d65812a9ed3c319e153c640e8bff1ebe4a447f9ce75250b4434b01cfdf26363baab02ca831026264cb02563d903a2ffc7af963c9cd7203c735881b1b36580aaa7d5fd255a553c79551a58bd63b1c6c091a4ac07206cb01870b0e124142b01c813102a580c40581e913524a1469d880f1cd6206ca90881d042a406c2ca84c920061e9c4c995f7145e1dec3b98ff32ab2409c3c694530c3e205ca7896031016205469d881b2036203c73584c9204e205c5e08b37155e264c86d95f72ba651ac5a693d51fda1e9c3b9861f28a6548440e9559250a573499d8215180216548018a2f10260acc99b90510946120c7528b9d2a4a286c7d090d12c024774a9e8c111e86524c140803f198a0934791802900e24bb2a9ec81d102e2e746e094531352202c10a8371101e204ca9e9455050200fc662824d1e4600a40388e6f215a36d43f8951aa8ab205c5e08fed103a3004a2a8c11226953c67b09309173a53c420786cf0cb2116499b86c320a2128c2418ea52a4a53d47d08e85216a3a7c3f587e11d764e52a78c8151782204c0f48193180220745578b8929e2286c89b814b026e330475b54f1902e3fb459b899321b6574ca358b4d27aa573499d9445281e4b9454190d12c024774a1e8e9517464c4c7be8f0b29e232a4933552583d2207410a8193282e4fb47de93c72a4a3f1c82c92ed20c6471aa92c135028e5492b01c43d103558ee3b38619169a4f54a22940f25ca3ddc808963aa26f2074191913702923f1a942c80f1cd6206c26487a70e0e3bf43b98441264539ae407881b1d52206c735870b0e124142735c81b2036203473583231a760dc410a92852776205440996031016416c4079495282e07a43d3933120de0e4490d93ed291a514c1198eb10ee64ba403884d519864ab47014ea98c1e11042218ea91e8e13547bf862921e1486e59b8aaf101a2874b01880b1352486c69d880f1036406c73595fb169a47749428c01102a416ca4a8c111fda2f048aa8f55173a2e247f391349eab34ec40d880f101a580c405949520b639ac5ce8b37155e264c86d95f72ba651ac9ea9285180230447f695cd26762f044d48a2f143a4344a228f551ae2369c97291dd1d7e50f4a268e9517464b648d055fb9a0a1c2c3849050a43728bc4c990d12bee203cb0091bf1b4d44d64c990db2bee5734ae9946b166e4cec5a693d521ee4b94517880f150658847a191af1842308c7ca949326260bd47f091cf226a3df2942cb37155e264c86d95f72ba651ac407881b101a204cb01880b0dee34145a693d5292a3fb450e89a91a76416cab38da723ba588460895cd26762f045178a83173a503ca108b891fce46bc9898de3250a29ac90d54219506264ca1e8e9517464c4c6f1937924523c2c6c28baf17624b6465494209e875884a078ebf25ca2e248828fe71e8541be191881503d2445497694c120de03acafd5495902e337468295012929416e40d901b1a7639ac1b8880d06460854557899321b657dcae695d328d62cdc99d88132c06202c5e0881503d226a40c98a2f143a434440787a715061c1c3f295b32266205c5a68fed27aa304476f8c0120b60d4c1a78cf5293e29ac7718d171b3a486c8ee8fa92a6a3614b1090f928be4b9474a9485171237f46e185e91d8a1d040388f3aa90b30049898e75145e203c8938d0923a2308c96a9485225650e4aa590d2a0b720540c993729dbf56cc3d394df217e150c90a93231dbe1c94aa04e6b9cd62cdc557899321b657dcae9946b101e206c4099603103a1bdc6828b4d27aa205c7f68f5f17fe573499d8bc1135228bc50e90d1150629ac771921b23ba3614b10945f173a416a6d3ca2f13264344afb880f150651d4b008da71bfd416e74a9313281e2e8c97294f120b539ae407881b103a1bdc99887a70fca537c85f8543242a4c8c73585e91dbe1c6494055fb9bb63e6c9e34f559a6234d48df8f1d2c0246526b8cf0d1a2250b45d78bb125b235c4b0054219ae2530a682d331204e13546824e73828a4162b01c43d103554ae7859379a6f254aa942cbc126f23c2c5d1943d28be2e246c290b90c324a12a54d4c31e163614a548ba2a26b3c2ca618ba31b0a517a69dcaaf1326436c40c8b87081e34ec4078a312c9655a4874881b0d9e44d497e8b9d1fce196421e8441088626a47a396031fd657149758d97264639cca108b37180243b47aa8a812bf651ac99d8d1124723fb45e092e529f253149ac8b4d0dc61b7c3d093d520f651146d991af1dfe4c4c86596331ca158b67dd962ca473) (ReplayFast.packedGroup 6 0x4b94a1e8ebf1d2a2e8c85095dda6264b64a955567955e264c86d8a1d1cb6574ca358b371a76206c79095b3101a205480d95fb169a4f54a4a8fed288a204ca82936d1822573499d83231cd62f041c683910dee559c5ce940f209246bc9898de326f23c2c5d1943d23ba577421e881aabbb26a4aee5049901a0444a9a90491bd94db6409881b203656cc735880d291234ec40a94952a0a505c7378aaf1326436c50e8e5b2b9a2cdcae9946b26760c8c8ec8371042a3c845e0838d07223fb40c98a8306a60d3c899843d169a26a49b693d5171251145ce8edf281e300467a92e514d6339485091c12b66206c80d88151e420e34a4a8391101a54147358813032634ec10a83712912505c737834f064610f49b68ce521420d4c76f8a6b17822abc4c990db143a396cae9946b166e44cc5a693d51fda2e24a2295cd26762e74a078c0125ca33d4a4f89a90e0e1e9cb078d1718224774a9a943d1f45470651895d11f5630448ee943d1d2a34248e0941a9f4746bc5d193131e163e8a672c81300de33948af4edf902a39ac40d901b292a56cc409880d2a0a34ec21e8b9d155e264c86d8a1d1cb6574ca358b3722662d349ea8fed26da2e24a2289a90cde573499d811123b22f040f38a831ebe537c76f853f0a8628c481e8c112646434495a960123ba50f49c98e952626378c8828ba3251e1f943838bb12a6a4644349875529b654bc3a5528f9e1651ec7ef8fef1dd6407c61290fb22524494a0d94c3251e528ca4093f514d6510aa82c81b087a202aad9c8151036406c7908bc1071a0e44a4a8fed10262cdc7358a831a762abc4c990db103a2ffc7af86f72b665414a90878914624eccb258b4d2ba65734879946b27aa40dc608957317124ca477b87db211226a47d492b923ba2e747a15573903a1bdc3c493b3169a2cdc557899321b65484518964b2ba651ac9ea8fed288a57348798f5f17fe3afc8ee957314364344b008cb92a3e4644b1f92e529e24c4c5ce91aea06f4ca440555738092207437b878927662d3459b8aaf1326436ca908a312c96574ca3593d51fda57348798bff102620540f38111207a2e74a0792e529e24c4c8d79573206e54d48c892cb1a6203648265505ab66207437b8bff102a206c5e0949510262cdc73581e71a762abc4c990db101a28748ec8e5b2ba65734a35933b182254145a692d31a0a53e4518903d17124344b00942d173a35c497294f1262646bc5d895350d223602a82ce6b292a2074406950518222abc4c990db143a396cae68b372ba651ac99d91d92b663d7c5ff8bc11fda4f5499489a9173a3d0c8ee960121a228c4aeeca6b2c1d5416994880aab67207437b88151036406c7909495102639ac0f38d3b0fca19bc1aa834529be14fc2a1932327724ad485e86e510160124ad995210f123d8c68f93592a0a45b466a8dc30bd24ce49a5873d2bba03f493f8e6d19963ac493855b3903619bc40e94df0a8614fc99192b50dca4ee45c49133169a52547f68b371cd6203450e91d9182256ccb1e8a31287a3eac8ee563d90362f0469d881d29be14fc2a193b9171252547f69133169a2cdc557899321b6287472d95d328d64f54a228e95262619bc99192b50dca202c4d48b9d17462ffcae690f3281e4b945358f5f1506342473a941b2c7a3c2c6548e5328f13c8640a88131036406c0c98e6b1a764cdc79093830242048c9889177204e2d328bbcaaf1326436c40988151cd6079c40d901b03264cdc8bb8a1b1cb6573459b95d328d64ceca8094971e42048469d81231cde48dc1be837b298242c45ce8c11042a52547f68a831fe601240389063178229ac8c08cb71326204c40a8e6b03ce206c80d8193266e45dc50d8e5b150634eca808f210242525c09194c11cde3fcc5359181292a2f040388aaf21b6574ca358b3727aa573499d8deb26224e0c5ce8c11042a4a042ca8fed1ebe54843c4848d205e50247dc8e0505ae28c46a687a327d24344a65956521ee4774b1091af2626378c882910d1dd64c6c7ef947b1e162e8ca1e8b8925ee50349844cb7980232dc6c18e6d1712196499492f71e36332c67f90bd057a4c741289453256932de65b93e5289a54f27f9d3291015360e9ea8c01288a503c9728d8327862a5c54c924b27fe1614a9a9367235e44149898ff29b073004a168cf123ba3084611943d0eca0be474a8ba32a6a360aa4bd501250252547f688151026206c80d8193166e39ac0f38aaf1326436c40e8bff1ebe54843c48a312c96574cae6946b26764cdc9c19177292e286c5a690d11822543c5e093291352476c9e0550fa652202a9e0cb9d19e1401697291af262653c2a80d281292a206c80d8813102a39ac0f38d3b0e0e19bc7b1950106e2401402493371e424e0c09081232782204c40d901b1a76540440a8e6b266e3c8409181211cde3044a4a900517824a04a878b4d166e2abc4c990db1a7e286c72d95d328d64f547f695cd21e63d8c33787e50e0e16540c981e71506514c310861f242a37f4a6f8b89180251146f8861f1dfa41426f8ca3121a210f4361905113522e742418ea523b63c346ed91dd25ca50f474a8ba3262639d48848df100e2418c6588f811c02426c2c29367275636226f8c81510263c8409181211cde064c8588df100920dc40f393b125da469c8a0821b2c624a2c34d8cff1d7646cc7c082bd04d6))) (q (q (ReplayFast.packedGroup 6 0x3a72adad4532965338eabd8b89102a39ac40d901b292a56ccafd92b1173a26a4a8295211802132480187a719ca16547908bc1071a0e447f6881303262cdc0f38a831a762abc4c990db19c64cdc22084432b6a550c7a392d326d61e343c19359169a514c36193230906128c75293c72a4a286ca478fa12ba65734a3590f327aa5114a0792e5198a0d2c8a3929727d253d484790110a0246bc9db90292626367c7a48f7d253637fca1f4cc59b8201241b882151d6a4fcc67a87f1238e39b47958cc5252e469c78d8029240d451e4098e6d01f6451c8205043902a204c0c98ec51eb601c40a5904324f958964c990db291e5734ae9946b2676286c3d3936b063e556470e8fe12c4a58eaacec371042a20540c98323291233d47e38e6d028e0524ace824d04664ba2671d2b11cd65254afd80491036406c69d95b306e2204c03793371e36338c66d9068aaf7541440d952109921e9cad9901b1e4234ecabd953906a20a3c22084431e8e4d64aac94531e4d54e6abd881b20363c8440a94f9169a2cdc557899321b654e4a4795d328d64f54a4a8fed2b9a43cc50d86591cd656ccafd92b1173a26a4a829521180213243d38ce50b2a34ec1b8821517820e341c888130326079c5418d172af6206c80d8f21102a53e45a68b37155e264c86d9539291e574ca3593d5292a3fb4ae690f31436541497e86591cd656ccafd92b1173a26a4a908c010992400c3d38ce50b2a2f041c683911026079c38682cf059a361c657861f0d86414424184a31f424f1c7338f4323ba580472989bf137a114c23594f5268e1fac7a44d179d6a1fc499b844108863d1c9ac95590d864c8c9f98cf51cce120c2518d1726ee3d0c7d08fe3253647746ff93c29ccf4d9c65686af1cce4002abdca6b2af554e640d95052a423394afd901b1a7656cc79094951cd6204c40a8323282e3ef4a9c834b1f8e051c80c553986e220540c98eb5215a1c346c38099196254e4a298f5b0526052c7b0557b903653e45a68b37155e57eca829003256226a44c990db220655eca3593d5292a3fb496e90ed21e61b3c2078e6b173a54846008ce5009216545e08a831026371c96b93ff00de59148c093c323ba3d0c6108c231e3a1d8c3b28d47266e57b478d52b1887a206a95dca831b8e4ffcaee8a6b25764772672ce6b292a57ec02495051036406c69d95b306e2085440a8f2117820e341c88fed1026064c59b81e715062abc4c990db06aa0d4c1a79133087a2d344d48ce510361c1ca8287a71dfa4d64220932299cb28c4b258c112ba65734a3590f327aa339438394df0f1214fc2a195432646347c99c916d1a4e17a49588e110e463ca2672cce506a60c8c7e381472031339650d90d119ca34ec40a8e6b103610f433787e50e0e5254afd80490f9a561429f8543266e110c82894c5264643c42f490bd0d024efc8d94ce599ca2e74aeb91db23b9575e5c48c01169a2cdc4c99621287a4e4c74a92e5262639d45d195d7063e3fbc6108c2326ce51349bf87651a5e32e480894c31e163614a344fefa62639d488489931a123f7ca0d8fef1dd6407c61291d11e162ebc65491e72985575e60093131cea2e245a68371042a2cdc4c993f319ea575c6e28cb92946530c6c29127224a34248e88c2325aa1d94a70912aabaf2e244c98db9289a0bc41768d091fc24b7caeb5469a3a24494a3492d4abf7206c21e880aa6db264c86d96452ba651acae495cd26762e2454191dd287a4e4caee8ebf1d2a4b94697931329263df465c95d7224d57765c48b9d288a503c972943d1d7e3a545d195dd26cd541669d95b3042a205440d901b1e422f041c68391292a3fb459b88131cd6079c5418aaf1326436c4068a1d23b20444a448e5b2ba65734a35933b2a0a0124a0b8e6f26da3044afd8a3121a25804ae495d1155e264c86d8a1d1cb6574ca358b371cd620348ec95fb14624344b0095c9292a205440981e7207a34ec40d901b2b6654149b68c112912505c73780492b9a4cec0888371042a3c845e0838d07223fb45418b9d2bc62d348ee9621281e3a045c48fe70cb24ca4a3291af13523eb4a858e9b2626376c0b981751bc64de47858ba328be506ca6192d71fc63f846dc875506f60a9475e93569d034774a1e8e9517464c4c6f1937924523c2ca0d8a6b28f157466008a6b2ba23a0459b91dd1f762d349fa94f91d9e0abcaa99067053e4662740ce8117121964a328fad1d362e740b781731e863ccc68790a11a420abc15092449d0330445ce8decabc71bdc40981930f4a17ac9d9871b2bc64f1c74090acabf72054a4a881b20362034ad9950526da3044557899321b6287472d95cd166e574ca35933b1cd63c845e0838d07223fb454195fb169a4f54ab38b891fce4ca44d48b9d21ee583cad9956717124b1ca2893b8ac1f30049728a6b2c1e4774b108f432c0630847ca90a128be4dfc9ff93f6ac073a545d1931326f239d4785910925b244348509602a58f1bdc3d384a3258e1c6c9e35567aace2abc4c990db143a396cae9946b166e34ec40d8f212b66406cafd8b4d27aa4db4a8295cd267652547358b9d18023fb4a22881510262034608832317820e341c88a83155e503c9728ded23ba3b7c8509105221a3bac98d8fdf1cea4c4c8d795351b924122a9acaaf2a6a492cb144edf95064ffc9e18a6b230137b67f69445281e) (ReplayFast.packedGroup 6 0x43846ba9417207a3ef45ce94bd26f6388485687eb0fc201c465892f9200152f65a690d7297a012485e8f8319ae4fd4850956ca97b52f45c4956b1bd955b6a208f42ab5f205469d88131036406c790880d26be3b0473581e7291253041c894951d523044307844108863d1c8ad8aaf1326436c50e8e5b2b9a574ca358fff02224cdc8ec8a311f564cf45358a8321a2510c80c933313522f048aa95af21fa55b48178817169a4ce43d1952f1c1a3fb481e90d71d3646445ce90f71e9642f415e94bd26ba3b3c5c48dd327ea584c77f9441235e4484a1e93131bc648a27a5ce0d19ae332c7588f4aa9832054a66911501365302760d35f1ffe2abc4c990db143a396cae9946b2b9a206c409880d1782205473591d9292a183c0f3881d17fe1bdc3c38ec11d524ecc87e8a310882110c40b8b4d205654bc6088fab1bd240f48c88b9d17123444b099004aad75104ab594c2a6bf3ffc40d901b10263c844068e6b102a04440c994950c1e079c69d87070fca19bc8998ea9266e4d7c9a092b5102e40641aa8353069e42f40249417270a332c8fe964f103a3f1c10a948922ca04ec75891a72a8a3d2c8b3564fa9e6593a790cfff1015525673588131a762abc40a899321b62cdc40d901b032652547f68f21178256cca8295fb19ca4ac4518964b1822574cae6946b2676432c145834d2aba2e745a693d523c2451c6008fbd143643447bc92b11462264c86594951a762054afd881b2036451c7de8a1b21a23004735881303263c84ad995fd05160d348f08aaf21b6592cae9946b166e55745a693d5173a573499d8c1119ca54145e0838d07223fb40f3932913524cdc8ed91dd1e8632b4ae08e669ef32e246b8944525ca3de4a955147902a39ac40d88132036064ca4a8f212b6634ecafd90cb05160d348f0955d169a264c9588a312c96541459b8aaf228e0c8c50d90d122763de48ee513b955e264c86d92b11462592cae9946b166e206c80d8d3b1e42432caae8b4d27aa52547f688152a0a16541458e6b051a4944afd80491026064c1a895b3069a47848a382db22763ac4737929f27d20c8c7dc84cd27722e24a228b9d2b9a4cec50d90d11ae230446728bc1284210f44d453b988824ee28f0c81303ce01bc8f092e91e5e4e12865c81b21961c2c3849050a197206ca8294ff219610f44d450cb955e34ec7358b371036406ca4a8fed1e422f04ad9950519ca264c9588a312c9657ec60890db2b9a574ca35933b2196300496b959d143643445a693d51972540c69a8d371f522e24a2291db26d954ae5c491dd2a0650f469a8d2f1d2a2e8c80893132a55540e9d595032bb932e6557899321b64ac4518964b2ba651ac59b8b4d27aa34ec735881b2036525479095b32a0a57ec86592d72b3a286c8688c012b9a4cec40a8c1119ca2f041c683911fda2a0c7f393291352476c5ce91dd21ee58847a192e5235e30847ca944d26264dfc65c94a926f156760248371042a204c40a81e702220c8ca44959d0e1a0b341a592e91eb6410c0a094532b3d4b5ea82881b25ae4b4ca7f866d0e16414296bcb4d25ad432e557899321b64ac4518964b2b9a2cdcae9946b2676205469d881b203652546088ce51cd65414ad983711e422f041c683911fda204c0c98a830dee53fc5a693d521964b7c8658aaf1326436c9588a312c96574ca358b3710363c84a8286f729fe2d349ea95cd2676205469d901b292a57ec6088ce52b660dc45e0838d07223fb440981931cd62a0c7f3932913522e7487b919b06460c7c16b8a1b1d6a43441bd91db1fc24774b1091af2626378c9bc8f0b1746517ca0d94e714d657628cdcaaf1326436c9588a312c96574ca358b371036541437b94ff169a4f547f394951fda573499d88151cd6406cad995fb26522e7487b89a90b2a1e246088ce517822a0c409919b0092079c088844120325864aa1519b943643448ed91dd2c4246bc9898de326f23c2c5d1945f283611049dc919b099a514c7dc93e908a657bc4df9264a5bf2e24a22914706460b5c50d8eb521a22e741bd940f25be58048ee943d1d2a2e8c9898de326f248a4785941b14d651e28a3ce6b102620540f3881b2036064ca4a8f2107220e34a8295fb00924ac437b91472b6649c4a8287890dee4ac473594952bf6012469d95b310362054409901b0326079c0889489207a3344a29823325f64d64974961927c133469f68db92bde050c2208cd11d3549c6983927128a608cc97d9359099a4ce49568cb3256a3ac49749052a4e34c1ca8287890b2a34ec40d8e6b252e4fa47dc8441099a550c99192ad267249c495a5053a17a1b946655147902639b48a380fb2bbe05dcaa2905326725022865c81b2a0a1bdca7f8b4d25af204c9ff92d725b22abc4c990db256228c4b2595d328d62cdc9ea95cd267652546088ce52a0a2f047f68e6b15064ca44d490cb25722e748ee90f72c4246bc9898de326f23c2c5d1945f28364fd453595d8a563304440a8e6b1036406ca4a95b32bf64ac45ce89a92a0a548460084c920061e9c67285951a763c845e0838d07223fb459b8aaf1326436cabd8b8919c60d44146828b1f7a5574928948f169a574cae6946b21e64f5495d90171326436ca4795d328d61e9c541881326d65564a598e1d2c4a58ec7ab93c314d6460280bd3f3266e11042218f4726b24c8c6e084a3202e)) (q (ReplayFast.packedGroup 6 0x3b22995c81b26561c2c828532b9a76519c40e82151036406c1918ea9101e20547098e6b08821fbc7f5932b282e3ef49ed8edd1a7639ac40d8e1308823aa44079467103a0854191901b06e24cac40a94171f7a4f6c5e080491fda4eec08891d9182230044c990db1462592cab490e90fde3fac55795c50cde14e489994fb17124d6495a8b4d143a1b9486889a919aa511c5ce904f28d643ac81593ed0bda178c349930b176202646658d11150245749728a6b22163ea4a4d93a32882584ca2f91af1a113b7676e9359278e2074407881522aa08541b883232776505c2f6930b033a02647de906303de44541c890a114d6044475c946d0092300451893a919d6588c2f58b4d155e264c86d964b2ad24734a3591d9143a43446a293c321ae3fb487190f30bda2f046088215065a519432c8b891d7e510421e8f41238e417aa32ca1d17823fb460892b528ca42f43728b8919963afc540910b2881588ea8c96231d354f1e3a484a520a13b763f78443284d417e82f8db8a75320749d48edd238e04ec82c53ed8886509a9edc8150222207480d87ef28a6183c310932327b64fb497784a5033a0264831904b278e3ae48e38e72a657205c66e86191d324cac3b954679c262054754880f03de28c440d8e6b08821fbc55786f72416519c4068a1b260e1654975955f25de40bc99192ad166e17a48ef9273259e2e247cd91cb1f5230445e087a5102e3fb44c990db2c9655a487490ed169a43cc3d190d10f121bdc7af81ef22da4ad49a586e50dbe376c4d487452c8a1d44391946b1ea62ffc9ea94ed23293e6e40d8e6b0882519c406930725de1e24aa05467903639ac7548e1328ce3e6c37b8815101e07bc3f7866d0c3e17a493987232c393e6e557899321b63aa4518964b2ad229ac8e6946b21c6519c40788150222476440d8e6b24161bdc70981ef203611043f78feb1a763e6c99c87a51c1a427ca8c8e9b19da205c5a6902b1bb605d48c88fed260651245e08c111f52347c50e90d11a8a4f0c86b8dc101323d6c5ce933321ee10f4221905113523b6c86394412c4246bc9898de326f23c2c5d18f7528793e6e40d94670dee39ac3f78f9b1c262054735881b0882519c84294171fda304487e8b37155e264c86d8ea91462592cab48a6b239a51ac7f5880f23b2347c50e90d11a8a4f0cae4901b178234ec90587ef0c32188499193db169a3b6ca138d1d051a02648ee85e30e3e4e2cb108e01081e32c45c4843d173a2a044d492029f371df438d8d1d20a13706a0b832303de1fbc976901920a204ec6e08f9aa6bf505c9768323022207bc8f59019033604ec7cdd30b1f364d7a968cde326f14c2e9768eb126154f6e97694530c424c8ca138dc10bda4c2e737930aa10b1bdc3f788170c321b842f5941f210a1c6c3bd546797fe206c735920b0dee3d7c4c990db1d5228c4b2595691c26205440781ef0fde3fac5578a6b239a438ca3594671fda2f0460893db0cda187ca7985e923be49cc9678b37239658745c4871926763ea495a95410dca4b444d493d51f6a513a9edce1310363aa45ff9467182220545e0880f00923fb4557899321b628c4b25956914d64734a3590e302224764735920b0dee3d7c0f784410fde3fac68f8a1d21a235149e1933d27b64ce43d2909f1d362d346ed817521ae4c0ca248fa9173a3d0ca2090c71ffe26a29edcaaf1326436c7548a312c9655a453591cd28d6438c7358feb101e476440d84411a3e28748688d4527864cf4a338c1117823fb490586f71ebe43f459b95c927b6516c5a691dd173a3d0a9edd0511035513ea278ebea8cf1bdc40d8e6b102e337430c86e121c2516ca338d41255a4ad2754c81b1d521c2c38490509d5339ac40d87a708823aa440d8e6b08824eb4a5093bc9d533aa440692eb09924c8c3b94ea9903639ac25387a708824d349e38e471c26205469d8e6b1036406c40e821506464d6c40b94171f7a0dc49dd87a708821dcc75493db28a6430476b8fc720b20b3497691c71bce51828ffcb4d19e14e9640b86e127494ef637b87ef26624b0c7bf90f10bd21c649de5577888252849d686f7094e1e9c80d87ef102e33742f5957723fe0f5c1ee93dd0ea6452c38c871d0e42462c20494d7257e4f2484e504f901a0c8c9b3944d081215ec0198171209e4ccc9344ec5902a4454762535f8bda5872790c43d1015397e21e880a9c27206c21e880aac8b436cb229569288e384c72f4d1f8dee4bac68f5285a522441c9425495a2964df2735c815102639ac0f394951036406c3078f2126be1e3c220955f103a522479793051b364cdca8a92e322da42f440b93391c1a33b466b8f11290e32cc7a5ceb1298d522640a81e702225224982933725c63ffc85e86e11e96205aaafc4410b2a183ca79955f091a4f2c9808df929a652640ba958ea6bf3c8440a88131036406c0c994951cd6079c69d880d022245547ff935f1d820854a44832329820e447549337203256bc8ad93390f4a38347d68e9b102e04eca0b8f4b1f7a41647e382bd25da4d7417895aaa2b756bc60088151a76204c40d901b1e4220349af8ec11cd6079ca4494c1072252547548c110c1e11042218f4722b62abc4c990db143a396cae695d328d63ffc99b91d914623eac99e8a6b15064344a219019266626a45e091550da64b6c3be87730c52189c3c590f116c6) (ReplayFast.packedGroup 6 0x4cde6cb881329a232fc0f78d3b024a0e4c4088819081e205c2f593370b2a565c40e82c90f4a206c36786590dc2551cb1b90771b423cf4912911ea66f365c4098cbf29a22044406881b102e2064aa386e10cb234ec8f885eb03de04941c993370c321e942228d4b2356445474894831bce3a0c804881c9b2f064ca688cbf03de34ec0928393223e206a65fc80f102232fc406881b1b2e20444078cbf1eee34ec406859509922064a688fc11eca206c32c8de5103a0b241c991131ee642a43e6831718024ca44d48bc11326436c53591032bee473496e9003145e286c8688d452c3e43ac7f6840f03d2368c99a881a9b47368c1838b9d182237247428fdb21023dc486091631d664e347f190c728322aba6d1cd3d1035444e408880d1032206c97e8659101e13242ca87a7081e34ec8898da323f21ab43c1876b1aa641cc7438d6f1d1e363c70f50c7966e2d344c990d110323f9c5c38a6b1022559499e8d1125ca584c8d791dd218e4c4ca1e8d851cea2e8c892957d1e1644a48e8912b21b23d147754dc9901e203426485951a7608d43d38dc91f3e38747e8876b25a641cc85e90209eef206c40684c90b2a3ddc3c18d529b2f204c9a68d96997f2064a688fc11eca34ec11a880f0f4e0e4c408840f0236505c40d8659197e204c9a684412642391c6e68811103611149a68819081e1f6c71a4dcd903a373480491631c4a379c84093f90fb21f4c35486ab25e6392488f4cbf903634ec08d83931a793f0640c94f9102d5346994880aa25b44b486c8eeb263653447e05009a01234ea6ebc7e31bad51cea39943d197e4fd27cbc8111f2e3cc48c54ead903a1bdc408848d1d5a454c81d84092291377e69d82d305a220541c991f12a0d3bee40e8d3b033a066c74187a7244a0b248628efb1022103c69d881d062e129c105905d1bbe41f42bd962ea317462c6dd840921354c3669d8e2324294e26407844b27124c3286fd5c721bd51e6aed95c69e8b3f0498d4d3b9a7620429a5d11d0e8a376c9a55021a0423d12af3cd452bcd4e2640787a727114a8e8d78e951fce4a8a968d31325a134ee69d84451035449e8938f0b28f23612a41c8190fb6520c6554d3b902a34ec735881b1c261fbc80d8ea9101e07bca33881d06e24cac99c87a51c1a205c8748dc30cda187c2f49519051a538c928934b19da3a6c6ed92b51e960d44abf9337217a20744078cd71c32531c6648eb1238e339c82a4f4b9c262054754880f03de4cac706933921d2370c69d881b20365464146925119da39aca71861f0cda1e9440b92b5217a4cdc8f58cd71e963862a8ccd3b1036384c73587ef20363aa4a33932b21d2370c336861f2a32286c40688d124e617a440a87a5102e2f047f68b4d1c1a1e8c3d0881d06e230044c990db1462592cab4880f03de11045578ec907220e3495a90bd0dca26a481f812722da071492893d10f1a335c70c93af1996333c59b8b9d195a3aec54095bd2b861a7ca3590f30d02548c9ea8b891b66489ca228eff281e53b486692e523ba506ca1e8e951822342281fc66d0c3e205495a90bd207e1b941c6839111a249cc2f487a5102e383499c881d06e2085440781ef269633b474d8ddb2afe4cdc7508cd71c324ebc67e8cc9298e3aeca388db9046e1a7c681868120ce41a41208ccf2c113b2669d881b1c2639ac3f7901b1d52519c99590e91b8619b430f9519101a286c46892730bd220543d2881717823fb45a687a30f4220741b882151802264c86d8a312c9655a44078441155e4ad485e86e513523b240938121024645b492893d125d2379c3c6906319962cdc9ef93af173a2a04ade95c31d76333ca3590f30d3e41ac9ea86bd0d764eac9b38eff29da43348ee8d85182250a2764c66d0c3e4ad485e86e50bd21e9440b8e0d2672205440781ef203633b4764933723d64a2c66b8f4b83363d2aa8cc8151c1a4ce440e8215101e07bc088951919da3a6c95a944b102a07bc84f8ddb103a08541b8832327761e9440b8fbd1c1a42f4372903f19aa17b489c957f04364d8c974813b1eb543a640d8e6b21d24bac82850e99036406c40a8d3b1c264cac3d2881717823fb45a68e0d2672519c40e82151802264c86d8ea91462592cab490e9101e07bc73584411fd62abc4068a1d22aa476408883232a32505c7de90d1288e3a6c608946b21d605cc81593752b8a4d7c1c8886f173a4cdc21e9019135204ec5358fc720b23514976937f2786418c86390d7289a55b29afc80f101a406c3d288172672205408881ef1c1a3a6c40e88d10fde44549af544b903a0c8c70686cf0cb24ca48399337203242f409d903f19ae512c82c55c5902a07bc84f8ddb0f4a205c80d8fbd103a0c8c7068371042a1fbcae2866f29f64ad481f86e50bda3354abf91391da6086c1a98ec4a6eb207410a880d06e20c8c9dd8815101e07bc99c8e0d02223a6c3d288171f7a505ca8c88d128a6183c31093230eda3b6c9ba8fc7059a4bb46f392e920c63d6c09e904aa657206c99587090c3e52449ac880ca7bf205421e868127bd524640a8e131d52203c40d901b2656370ca33881d022239ac3f787090bd21d046ed94911eb64ccc24f874b0cda187c9398da51a4e34b49ac95410ee6428c3148daf09c63bbc8879111218638cc71b8db1081e4afa995c81b1cd64cac40692eb20a13b2640a819d0132)))) (q (q (q (ReplayFast.packedGroup 6 0x203ca57880b102615ec20b90991c1e549aaaad407238a3b2a807d173145e203c4068a1b20064d5475351c3a66a206aafacc2118460bdc3b195f4abb7576c8e189a89a7734ec408900f0726406c40d500fa01e204480d881aa01f34ec80795552b42203caa7881110364d34b1b94d1201e0dc469d88112aaa56844079373295e202c40d954f1d8e39148608441269a391c10a82c9046a42a4a0b8fbd2a6634a48285533aa66469c7959050ac6f20349759050aaab206c69d900f05925554b1b954f29a20dc4854911d102e206c69d900f059255543d285eb2c6e553c22094d106e242a4b1394352aba066ca12880b23e2541c6e18443284d44764088d3b101a4da42ca88170dc217ac3d28d4b088250d4aae9225223a1da46bf8f46a23b17ac69d82c9062e44747108f9727d635ec38f93f2a84b205c2f5942529c6509aaaec8171a7655747805435902e17ac69d8e23088650d2aaad54f1036205c40793a508823d1c9ad554faa9e403ca6888131a76064c0929555102e44ccaae8f00aa9f204c9b9d373101e53444088d3b101a4da42ca900f05920c5caa7823509923e843d38e5f1036064c1b890a9042a34f4097812d060e4c446f58efd226638b4408880d0b2a1e2467784091f6138b6a728e4520ba38b4b1a80f71b8e3edc7369051205a370c7174d3d9a7a206aaa7d4d11036203caa7900eaac7205c16483711e0219ccab195e4aa9f34ec0c982c906e2553a72fc80b087a206aaa7c8170f5e17ac9d290a9042a34ec18b86192a9e558caf2537383264dcc40d500fa9a2204469d881d1036403c72f82d105a63fe42208fc525d247ac406859526d25254092833103de01243c492c91de63fe43f78e5f0e1a34ec40e900f1f8a52540f792c9260647ac40681250f120124a68881126d2165416982d1046a3b5491f93e9253e541a779cef322fe1fbc3868d3b260620444068595260e4a849758db7249217a48d5549590223fe440d881d1d8e203a8f5cd3b1cbe0b447e2900f1036046ca0b8de723d6204440d8ff9103a3b1c407523f901a48fc4089249292a33ca7e2c81b087a202a7fccd3b1026206c72f830b1a79397ea68900f1cbe206c4088ff908821fbc69d8235103a1bdc7e2881d103620447638ff89f8b203c09283311f8a07bc1878ef3101a4c1c18e859526d24bac97792ad22fe4c8c2f4908b1d5a1c749a54ec7a75a4d3482851d58eaa4df272fce5f10353fe669d881b1026064c7fc812523d54a869508dbb0ede47528bfc80d079245fa7fccff9169a534440981931d8e2a0c4c990db14d64b7488195f7239a460492390351cd243ac8158bc1235a2e248078fed14d62a0c4c995f72302436c88191cd206a39a440e880f1022553459b93d5288a20342ca8c111a7608d440d8f5f17fe534437b87a7270e1e242648cef25ea2e747ac8409253634448d78fb127b24b9498991dd22f933be37b938719dd491e409819326e6206a7d8c6f710223bf47d885432b613fe640981931a76206c7fc812523d53fe640788131ff207a42f5881d29a2064c76394ef1036491c22184a3255a4a247c787af102234ec9b4859509921e2437b92f529153fe640d843d1015491e40d881303264dcc40651ab901e34ec16982d10e1a1fbca8391ab008648949238ff922964ce471d500f9a76403c4098817103a32fc0928d5f101d32fe40e881b201e204c4088cbf0b2a34ec9758f210f12205c37085eb0c321e946a58ead228a1bdc2208d5f283e3a647fc880f0e3a376c92381ef21e23f5c912901302824c1a65fc81d0dee34ec65f880d2aee203c8f881ef0236403c40988171036516c828917b223d55de40d8811201e204cabb881c997f3c8440d500f9a76403c1858d3d1035403e40b8d3b0f4a403c40e8789197e534440893690b2a064c763881b0dc217ac37b8cdd0c324c1c6a48d812a6e36ec20491a510224c349b251a59e0a46947fb867329f935fe40b85eb1afe350491a548b8dc217ac408948b0e961d548de8ff71b7619cc20494fda9fa3e1a807c80d197f064c9b9881aa35b204469d91ad0726406c40d51ad902246b480d881aa35b34ec8d68125101e1e9c69d91ad02363784092880f29a2204440693690b2a3e84097812d1cde32fc16483712152085418b900f1a7646b408d8de1024a203ca688811101a4da42ca8fa11036110c097812d1cde32fc16483712152103c9e994cf27364c5493c8e971f0e36dc9fd8d8d0bd236ec6b395d4a01f204cacb93cd1f8e403c77d8f00a35b34ec65f82c929a20dc48548317103646b411a823b0472477c40b8de727e617ac6bc87a5102647ac82b9547101e129c9574cbf9a7632fc11a94d11a7638d408d881b088620744069597102634ec6f088110fb6103c18592c10dee42bc17f951722c6547265fccbf103a34ec71a811b101a565c40981e91022103c2ca8faf244a1f6ca6893691f0e3784092880f1f42206c32c88170bd61b843d792951d0a3dc4772962b1d8e359ca1d551daa3a41d271ac81d103638d4acb8d3d1025477e40d8811081e34eca29823b0472477c6f38d791026110c99a90511db632d46ec4e35901a207440d914310221f6c65f840f1a7a204c2228e34997f4ca440551ad9a7608548d654d1a9a2204480d881aa9a3534440c8d3b072632fc0928d9710264cdcaaa881d2b2e20347e295311bbd) (ReplayFast.packedGroup 6 0x3be4407900310323f9c5c39591103e0e4c5578bc1103628bc608947b22124d140478ef9101e129c3f792fd099219641c981d9023647bc8ba95f91d963584744939f21214d1650d902528864fd46c29125225244b487d8f5f268934e63f78659101e16a43728d392bc1551e40c93279df24c9c40787ad10364bf499084c910361b8432c8ef9101e1fbcaa384a71dea46dc8bc8f71210e3f92695c81f0726206c695880d232634ac406831b023600d494c81d924f6517450e8b9d1696205c40d88190cb23f9c5c39591166e562440f8393155e2f0477c8a2f101e3fac99a91b71d463c9485b91ef1f4a2a04805819b033a544c8128cfb14d643ccb0891dd21ce51cc68893e71a264c4c6f18ba322c63c2c715880d0236084480682d9287230046109443220e4a449fa8eab2259464e40993351e4934aeac8881f1a56205c77c880f0f5a206c30c84c91026064c3708819072617ac8fb8cdd232642ac6a5880b1fa213fc7249595011e48c48d1960b236a0bfc1868f85103a4a9c7ea91571e3142ae40b8ef92156204c0c986e11032196440785eb1c3e3a1485d86a31ee239e472b8ebb0fc21fac0f4960d1e763b647ae90911fa2145428895a71d16372c6b190469a573be4407881b25df205c9a693a52b9e4bbaaf8c8171df2203c9d295f09caf205c407880b07be395c69592109c57207471587db01ea45447218d771d0957c677c95f11016023c40784a70f5e551c3f7881d091a47543ed90b90dee3b6c73b91831b76106c20392ff264a486426e8ea0ab03207424687892b021bdc77c880f09920e4c40d911b2712379c405808f1bba362a88dd11b1bea4aaa741c11b063600d40ec82b50726023c87295bb033606747418cccab23206c307881f07263be44079591101a046c7d3935305a20b4c6fd8df7282e48229a9d3532b223e9c406881f046a20648aa811b006a0ad41c9881b1df2203ca79819325c23c14aef95ff26c22072904d549101553ce08d81d9072653cc904881c9f4f5644406881f1df2203c7d38dab1d9a202a7d3cfa7103a205c40d8ef9101e46344094fa7902e564440693531032207c40d8ef9101e558c3d686e11f4d56469a988191df25644937881d10363be491e880ea4df49bc4075563902e1ebc40f819307260c5c16482151e0a1fc42f59562ab235644919823510264d4c40c881f0726206c77c880f062e085426493ef094e1e9cb0d878f238a4f3437b8d370fde3b9c9c39406a79b204c1c982c91df2203c18b84c90f4e47143c784a710320dc440d93f30fde48249e68e0f26ee4abaac8c81d0f26207c40d86f72b223be4407881323aa1e4c1c98ee71a6e501ab0dc819103e0dc410a82c9062e0ad41c9812f025a39bcb0a961b1e3e419c98b8d0d0fe235ca7b7cf6f1cb148ce40f935310324da477c880f09921e3c919881f023600d40ec8ef9101e132440b88130726206c8a6940121ca45640cd819d1fa20f74741929d1b86573c9775353a6a6490c9a99022a487203418d80352486430440e86f7273957e604783931df2203c85b95f923dd35666ac9196a6a7207c164881b0d960e4c77c880f26a61964859809720e6202c79291a303d220346f084dd025e04b46ea8deb27c61e3c7e18e711e2e1f4c9cb5353903619649a952af8f1e3f0c25392af280e1cdc9be5353903e206c36580972166202c9a991e5273308d416483170726203408d8ddd061e082c9cc51e59026206c8f292eb20a13776a0b959aa6a74d4c40b50e7970e50b48ee8b87103246bc8738ddd1b59495640d881326421fa429c860f0cde49547a78457256a11547bf87c30dbe1e047e691b10b3a425478184fd09f63fea72ac1d9011e07a47968ea11caa13746e18ffd0e1649b2937c81b0c1e207c0c98371230e3c3c937839326321c24385828b051a3f3c927880b03d24a927d3cef9101e52bc405808f10260e4ca0091751f4e3a4a904c1d91df2203c3d394af1016023c40987ef094e0dc41c9920928020c6485b91751dce4d34acd8e49244a0674a5c820d237255d49bb96089f9f484440d536190364d8499a916ea1fb1e9c87e523d8dee49ba9a9c81b0dc2181c365865920e549b6828881aa42b4854936514d902e204c407880b229a4d4c37485372479453640788170f5a204c40585a9229a0f7c6958fcf1aa9402e77c8a2f20153a8e7658ea29dcf1e1c0ec86f729ae53ce4098ef9101e1e9c37b84a7295e53cc3f7880b011e4394a5c8ecb244a3b9a95ed173155e4af28bacef9101e076408d90b71d9645d269bc813082e34dc6978ef9101e52bc25394f30fde33cc40593252132023ca0092251db634048fd52bda7864af485b900ea79b3be440794af1016204c3f784a71a5e34dc84c841719e648949e693252c924a92805caaf28d629ac80554bb901e13243d394ba9bc307a40c991a31a0237848f453d3903e064c16493d31e0a0a3414581a52b4940968129354a9731374a5c4fa7a95e202c40987ef094e105c84c93251f4d44b6600912ca38b3be440791c52a5a52ec9c78eca9f873f0c4064ef5901e167477a4ea3a2ea3cd278ac80b0dca203c6be84151e2a3a8c35986b91de2424499a91a924213e56405808f1d5e30846118f95289a0bdc17a82f9007e5324ad382bd057e06848dd90149c1f3be440794af1016023c40994771c1e55548eb4e0f9df2)) (q (ReplayFast.packedGroup 6 0x1fc48b18f7b258137de4068df71e4a377491291691015467e1c9919f2339357e40f8d2b0592207477c880f1abe205a6fdc81f1a560b441698f6d05922074386839310363be440788190fb637ec40981931e4a20342468f0909920c2c17e8789258257ac6a693fd2066458c2068fd90cb23542784cef91bf6207c1c98d2b05a20b4c7b688131e4a203c406870d0592207440d881709921e247844dfb903e34ac164881d10321f6c16882d31eda0e4c77c880f094e37ec40c881f1a560b441648ef9101e57c43d3830b2b0137ee40681d9006a0c6c08d8dfb1bee49ec76592992556489486087a71fa239f47f885211c824c7aaf8c81f1a560b2440c95f1103534ae40f95911a563fac406811b03b2517418d803525323a0c405843d10353fae40d9335155e3fac77c8a2f103e564469588130726064c78292952462269ca3c9173249a51ac59b881b210620749a78b4d27aa1fc440786f7270e3d7c5ff958926763fb45ce8c1115064da48018bc11e4a29ac50d93552c024774b10939325464b9498991051cea32f4730931b1dd24744893881d0dee1e2440787a70992202c8c786e50cb24bf43ed91d31e2a4f4c9fe5127971250f45d19126a69f1bdc3c4880f0c324d3a841c235103e0e4c0c98f0506f60ad418b82152106561c9f894331bd609f40969583254948c611a8193056a0e4c77c880f011e3cb40f4923122d6468c68081dd2bbe1374927820904a2093c01b925ea52b34ac40f839303263c143f8881b1df2203c40b9295103a1864ab152959df2203c40b87af0bd61b849d2819307264a54a7784a3255a579434d907f1aae10646ae880b011e07a491891a31d2248640979638a1eb00c414090f4a7a73924680559b862e561caab82392b353fae40f8d2b1df2203c1c98feb03264f4c782881d034a06ac6af92a5102e04bc09682351cde4464927820928293fae7f58ef9101e400cac88b372b12207c1c98aaf178228bc54094af101626a40479479257a29acade946b2676572426492211fda331c40e8bff0dee3d7c74a8cc72b2e207274acb89285a3a5437b87891df2203c2648f0910353a565a691dd287a4e4c74a92e526264a443f78feb103e0e4c5578ef9145e203c60894771cea57e465e8a1b1cc24d5498d94431dd24fd4a1b4cc7ab2234ac91082351df2203c3d384c9295e202c04784a7056a207c1c98317042a0dc48419587280a4fc46638e312c3634ac77c880f295e207c1c9880b011e56449108235062e0ad410a93f12b0e4c9c9858f0105160a3492790c4ac37586c187832f28ae4c2c67c95eb21923ee4a72530b86e2085418b8235033606746f38e6f2616505412e825f04b65394af481c32041488640d8ef9101e4e9440b95cf1e8e4d6a695c81f0726206c40c8d2b046a4884406831b02360c3c99c9549101a046c0ec927b2182206c77c880f269a4e646d5880b1a46112c7a38db71c8e52929ccc80d1df2203c25387ef269a046c0ec8393295e202c047939921ca52e4afc8ea31d9620749128d33256d552640993351e494886910881d0f1220643ed8ef9101e1324aa48813103e206c822819310360e4c99a90b6a443564459b8ef9101e400caa48aaf1036207c40c8d2b1026064c1c9922125c2286c92e9599145e4094b008b872b8e49345418ea72c3e50b411a87a7173a0c5cadc8fed1fce56245e08c11225a304440f8ef9101e34ac3d395912a92204c5ce881910364bf426481931506400c32c8fe7170e2cdcac48393155e2f0451785eb2bb60e4c8e190b6abb7286c81295db2c023a9cae3924d2c3e4ceca168d11235e4c4c535944328fe378c9fa962d17463c2ca3d910921b21f6c3c49044a1b330045ce881f0326203c8018b3707262abc5e0881b28864fd4b168ba31e16474486c8e6126363ba46108c2305f250c4405808f03d248c49c080b11f1544b65a690f31a224774a1e93a717464c4c6f18f0b28f644248968f5f0fb61bdc65e941d1cc24c6c77490fb225244946c28f8d14d6510a7c6d3f5152e2a64aa585851a663e32896cef9145e20648128fe7170e564440f8393155e2f04600912d23a244a486c91251cc2361498d8ee914d657d2970c317101e13240c982350cb20e4c01a811b1b564b848b895e9254a202c1978e490dca389ca5d92931cfe092c9a3827d224642a2a3fc6e1046a0c5cadc88190cb251fc9f293ff2a963f547c586ab22c644bc85d8e791e7150c66108c230ec61d943b09431101e132471383df27ae411c7c99578a08b206432c9044aa93552440f8819103a1f6c246878924463be440793ad10364bf499084c90cb2129c96087a70dee4e2477a85cf2076202cafc87510e9e3a2c7e48f69081a3562aa4d549103e3be44078d2b0f4e1324aa3881b10320e4c69c880b011e42dc40c8fe717822e747f68b872b222cdc5a68ef9101e400c40d84c9103e1e9c69c89a922e629ac5578a2f14364094af391dd287a2e8c7858def239a51ac9ea9445235e4c4cac490f31a22378c40584a70fde0e4c608934528f62a048848e4d03d24ccc7ca8cbd1cc24c6c77491d1180212343c4925920c255baaa4c81f1df2203c69587a72b222cdcac48fed2a8e2d348798feb10323f9c5c383931782064caa48a8114d6202c4d4808f2b7e45cc95e8b9d295a50b48ee8d11235e50f49898de317463c2c9a2cb9d1fd6) (ReplayFast.packedGroup 6 0x4cec7f68c0115062f045ce8c1123464f5440d925729fe11347a353d5969a4f54b008cbb25b24ffc87b92e514d64602b00caaf145e286c92e880f101a400cac695c7249a51acae6933b180220745e0944d2c0233c28d1c81f29f2204c40e934d18222e74ac882b5042a3be440790e1101a13243d38fdd1036461cada8aaf145e286c92e90032b1a571c926946b2b9a2cdc99d8fed18022f0440589a91d5e023c79691a3201e5134a9d91fea3032cdc5a693d51822300440e8bc123024f0c6c191dd19e22e24b108f13204a517cafa8d84ab6b48ecada9646aa77461c3d384c9103a0dc410a86192a76361ca598ce91d6249d27eecaaf29f23be4517880f2b224d3440990e11436497440690032b1a571c926946b2b9a206c40b8b4b1fba47dc9d28cdd101626a47e883d7011e07a4807960b21ae2e742f5881b0dc218643d384c9103e20741b8821518022f048c394ff1b0e52cc59b8f4719ea477433893c51da230447a150e1903e438497791891015438640f88170f5a206c30c881d064600d40ec8371042a064c15a91f721c2202c04781e92b763adc6d48e5519ea56b2962c6f7056a4b14b2094d6a9f35644a7c881b08823be4407881b29424eb49de52ef903a3954a0254f9a9f210f440d54f9a9f24d3440f881d06e2085415a880b011e4bbc406940b03b200d419195bb2ac2505c7de961520ce3ac497694b11a19558677c881b2ac2203a977c81f1df256449a694f91712202c4d4880f10364bbcae78b4d1e1e2abc517917321be400ca3c8a1b26aa511ca358e1520563044975881b1dea11049914ef5901e13243d384a71dea2abc5179173200651e450d9355288e51ac7f68b9d10364c8440f881d06e2085460082b51782366ca6c94b323922cdc3c1878d2c8e43049ea94f7288a34448d792e5262639d4884910d1dd64c6c7ef94930b2a3e82787c81d280a183c78755cf9df2203c40d95cf26b6110c7a34f0f811e20741b88215056a076401a8323277650147de95bb1e1e585467a8eb12b154bbe77c880f25de206aab0c817274a573c7a3935aa9f33be4ac894f9101a203c3d39560a9f320749a695911df2203ca7c946f280953e6a7c8816a30f183c8c3534dab22207c9a690f31fce4ca48df5601945e203c4068a1b20064094b0051bf90321f6c4098aaf10363be4517880f101626a404781e922e6403c0ec8ea10cb21374a3e88171d5e46fc40d880f28fa205c40c86591352403c01a87db0f1204e43678f8926924b9c97a8e252826514ca5f51bf943a40948df96009fcf3f9c77c880f101a206440d90f30fb613243c490449fcf4ca40ec881910363f9c879934d10262e1cac88aaf103e3be4517880f101626a404781e92b7e45cca3c8ea1249a573426e946b28fa4cf45a696132c7e43cc40c934d1df2206cac8880f1016023c0ec881f102607a475084dd0cb21f6ca6a8725256558fe5ff963f17824b9440d947d102e3fb45a68f5f21fa2cdc8ee943d274e4c4c9428f0b173a2e8a879d34d15062abc77c8a2f101e43cc4068a1d24ba4094a158f7d28ea29ac8c04f7d955e43cc50e925d269a3be4517959110324094a1595cd2b8e4934a35933d1fce30045c38bc1101e3df4a7c88189efb205c5a68fed2c2658fc9728b9d235e4c4c7be8f0b174650f48ee8b3728a24cbc8a750f3a65243cc5ce95911df2203c40c881b1fce300440e934d10262e1c557881f178228bc40589a9011e07a4adf917328f2403cae6924d03b25334a358ea107220e3409994f9102e2d348158fed1d5e34446cd92e5166e4f54a2291af262632b4948910d1dd64c6c7ef8c111ce932b665690f5289943ce5ce8819269a2e1cac88ef918022abca7c8817169a3fb49948fe7178228bc40789a92b7e45cca3c95cd249a43cca358d112c264b948d793131efa3c2c5d1943d23ba414459b500f9506204c517880d1436403c9aa9564a69b206440d8ef9101e4d349d692cca37f46fc8e7901ca19f51f440b534da6524d344068a1d10363be4517880f135245cc9aa9321219e579c5218a45237e473c28f8ff510323a1432c87ef27221b7ca08950cabcf2abc53595e6a19f433c7f68b9d1032206c32c95911df2203c9908a2f135245cc9a6880d0fde3c345218a45237e473c28f8ff527223a1436f94112a193c3686f8a1d13524d54a3c8aaf288e51ac70a933d1822300440e8b87103253e4a378b4d166e584c8ee943d1e19433e40c94f9102d3c4e6088c01103a2f045d18f132626433c79b50519036183c8c3534d9df2203c9a6881b25d64142ab0c81b25d61104991956120a2206a786cba3170e20645e08f0d1e264b9498992d1219f39d47859109175e2ec496c910d0d82433c7755591955e207c5e0881b1df228bc40783932b222cdcac48d2b0e1a0b2416882d3103a2ffc7b68c111ebe37ec15a8d5f10262a0c0c98f25233e203450d880b134e400c9b4917328f24d54807924d2c02587c99d830906160bf48b78789297657ac8198a6b1a9a341c94b82492886458c96090310fb61d4c5c4954b173a35c4a1693f523ee404497291af2c5a0a048829313174639d47b74d5f9bf6207c69582d105a63db4ac883931df2203c6af830b1bee0bf41858ef9101e1e9c25382b505a20b4c7b682c9103a0e4c264878922363dac6f38e6f1c163cd49528ebb265a39240d190971c62))) (q (q (ReplayFast.packedGroup 5 0x1e9c383920126b20ad48b0959aaa5354a4ad8881d1df2203c3d3959110361c1c40684c92ab23bf4900901b0fca4fcc40994af0a72581c2539287101620647b982b51ec64264a2995a926464aa46df841b25da4c947e58d0b06aa39bc67492a4a1335644406870710364fcc409960710323d8c15a8ef9101e52bc405808f0a724a1c7b987e5213254a4ad8881d0f4e1324aac920120364d6411a82c91fa6561cb1a8d0b1ac23a4473753f3ab221f9440d866f2a5256c440e8ef9101e1e9c383880d0992556477e920120364fcca2986210c3e4c8c6fe92151b7e20647b982b51ec649d4954923b19763abc03596090dca10646a753f390365644a948ef9101e203490087a70e0e132477e901b26b20e4c11a93f30f9a56142a195a32b22206c9f987cd0e0e56142a1901b2b6220744068ef9101e1e9c9ac82c92a5208d4770878d0f061f9426495591dfa480415a8fc724c63c9c7038eaf2426375c7e455a3ab461f9440d866f101e13243d387070dca4dbc7b390b321e217a46b6867d0d4e105472555a39016568c7264fc99f923cfa9f9d01b2b622074ac887071036203477c880f0f4e4d641649529046a1f9426495592402206415a8f6327e63c9c7ce8e311b3a371c75782831ad235f4b1a889320f154a680d881b1df2203c40684c92b22205ca94866f1c461b846ad8eecab6356c44068e171df2203cac890bf0e0e406c40d94df244a150c991933526623dfc96190f12286458c9da533590360e4c99a90b6ab633be44079591217e1f2c3d38707103613243c495b10cf6150c9354e179df2203cac8881b102e385c40681d90f961c1c80d866f23ee537c978933510164894409922d28f9494e406881924a65012a3ed47d24161374a3153b5a76a542280dd01b1035494e929881b0c1e19bc8598e092b6d41e622e9078ab4720643e686cf2b46411405780b1063a0922711cefd1c46110c6db5591ab22111440d5591ab223be440791a31036207ca7c8813269a548440d843d10155486a90880d03b2064c04781e91e5a3adc26e92c5219d468e99491a2a4eb20741b8927525524bb28d1c81f23460e341c89591269a0ad440e82151df2203ca7c881321c2203426487a71fba206c8c395b5155e28bc50d925d20065634ae3924d28d6573459b933b1fda30045e0880b13523abc0f48f2d201e2e74a2695c923ba023c15a881d042a13243d391872b6a0dc430c953b1b0e52cc750905d19ea49d468681d71b72373caf951dd969a47746088f42a34756449a682b5103a085477c880f29f2204c870880d09921e9c7ee881b230e56d45578a2f14364974801958d2b8e4934a3595cd166e) (ReplayFast.packedGroup 2 0x3be440787a70e0e561499a85430ee64b0c26e8dc31eda3adc0f4932910154d6680d959110364eec33192411026064ca948ef9101e1e9c383933526b14eee77c880f1036564480d95b1103a54a440c8323042a0dc49dd920122665014a798819280a064c99a8e5524a6202aa79d4f324a944ce8998816a403)) (q (ReplayFast.packedGroup 1 0x206c85394ab2b22206cad8881d2a524d64a29860f0c42187caab8dfd10314d66ad8881d26b2502c80d959110364eec33192411026064c3e6952903b2) (ReplayFast.packedGroup 0 0x40890a71036111469d8814a14f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400088000800000000000002800000000000040044020000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400088000800000000000002800000000000040044020000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleBLeaf.s0 := TripleBLeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400088000800000000000002800000000000040044020000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 77, 86, 90, 102, 155, 157, 215, 231, 235, 250] 0x400088000800000000000002800000000000040044020000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 43 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 51 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 77 ≠ false
    have hv : Q7.OrbitH7.ext p d 77 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 125 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
