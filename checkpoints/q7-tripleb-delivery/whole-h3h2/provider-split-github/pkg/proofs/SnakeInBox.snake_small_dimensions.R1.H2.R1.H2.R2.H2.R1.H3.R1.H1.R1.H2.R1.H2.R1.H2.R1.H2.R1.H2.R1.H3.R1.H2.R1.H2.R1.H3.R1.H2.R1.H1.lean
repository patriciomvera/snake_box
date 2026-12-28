import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1548f8)) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0xf616c2981b) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x10e1dd)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1da334658c5)) (.fork (leaf 0xe21bc2782f) (leaf 0x12589a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1822fc5d8af)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1d239c728c9)) (.fork (leaf 0x14227c4b88f) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e635469893)) (.fork (leaf 0x2022043c841) (leaf 0xf15db256))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x6a054)) (.fork (leaf 0x17e2bc5382f) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x17a2ec5589b)) (.fork (leaf 0x1021842c851) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1da39471865)) (.fork (leaf 0x1b22e44c889) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x19e32c4784f)) (.fork (leaf 0xee1cc33857) (leaf 0x128820))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1762b45588b) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x19a31461845)) (.fork (leaf 0x1d21c434867) (leaf 0x121892))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1de39c678af)) (.fork (leaf 0x1822844f821) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ae34c63857)) (.fork (leaf 0x15a2744680d) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x13a26c0e81b)) (.fork (leaf 0x16e2d459893) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 59 1 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 93 [94, 85, 77] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2b3)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xc217c2d857) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x2023846e8a1)) (.fork (leaf 0x1ae27c4b893) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x19a3144684d)) (.fork (leaf 0x1021c434851) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1161a7) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x2023045f8a1)) (.fork (leaf 0x1ce1dc33827) (leaf 0x11f80e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1e23b4728cd)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x15623445883) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1322240c809)) (.fork (leaf 0x1622bc56831) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1822f45d8b5)) (.fork (leaf 0xe61ac31823) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ee3a473867)) (.fork (leaf 0x17a2744d895) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1a233c64851)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xeadce252))) (.fork (.fork (leaf 0x2a03403805109c13024010) (leaf 0x2023e478881)) (.fork (leaf 0x1da2f45682d) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1151c7)) (.fork (leaf 0xf61bc3584b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1c62cc51883) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1c23646a859)) (.fork (leaf 0x11218f) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xea1942a845)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(start h 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 56, 8, 104] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1568fc)) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xba16c2681d) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1a23346288d)) (.fork (leaf 0x1de1bc3582f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xde1a433847) (leaf 0x11e80c))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1d239c64869)) (.fork (leaf 0x1be27c4d81f) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x13224444809) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x640a813024043084)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1762ac4d83b)) (.fork (leaf 0xd619431843) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x17627c4d893) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x106a0b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1622b45588d) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ae33c648c7)) (.fork (leaf 0xf21a432829) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x2023c4778d1)) (.fork (leaf 0x1822844e821) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xde19c17827)) (.fork (leaf 0x1e62d459893) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1f22e45b899)) (.fork (leaf 0xbe16c2781f) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1e6394718a3)) (.fork (leaf 0x1422644b889) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xea1cc32855) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1722c454889) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1c631c61883)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x120810))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1da3345686d)) (.fork (leaf 0x1c22844f89d) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b235c69857)) (.fork (leaf 0x19a2444688b) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xba1540e815)) (.fork (leaf 0x1e22c457831) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1ca1b434865) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1c234466851)) (.fork (leaf 0x1f61ec3585b) (leaf 0xeddd43a6))) (.fork (.fork (leaf 0xb615429813) (leaf 0x4e01c)) (.fork (leaf 0x1622bc558a7) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1b234464889)) (.fork (leaf 0xda1ac3282d) (leaf 0x124818))) (.fork (.fork (leaf 0xb212423809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1c23746689d)) (.fork (leaf 0x16228448889) (leaf 0x106e06262))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1b23542c855)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(prev h 17 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x184f022aa)) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0xc21742d81d) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1aa2744a893) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1ba3346584d)) (.fork (leaf 0x1de1bc35867) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1e23a473869)) (.fork (leaf 0x17e2844f81f) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3a43686b0d41a630849052)) (.fork (leaf 0x18622c41803) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x79072)) (.fork (leaf 0x1de2fc5782f) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1f62fc5d89b)) (.fork (leaf 0xd619c32863) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x13e2744d81b) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfe1dc2b837) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x10ea1b)) (.fork (leaf 0x1762bc5582b) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ca354648c5)) (.fork (leaf 0x1d21a433849) (leaf 0xced96242))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1de33c5786f)) (.fork (leaf 0x1422744c821) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1be35c4b857)) (.fork (leaf 0x19e27c4888f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x14227c1081f)) (.fork (leaf 0x1762d459893) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 60 6 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 105 [106, 107, 109, 97, 73, 41] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x2bb)) (leaf 0x1722dc5a839)) (.fork (leaf 0xc217c2b81f) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ce394718c3)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1e61d439833) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1d22a453889) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1da394668ad)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x15626c45883) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x13a2340e80d)) (.fork (leaf 0x1822c457891) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1ca19431825) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ee39c63867)) (.fork (leaf 0x1ba2744d81d) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1c2344668c9)) (.fork (leaf 0xf61cc3583b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x5)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1d232463889)) (.fork (leaf 0xe21b435865) (leaf 0xd55a3344))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f23646a859)) (.fork (leaf 0x1a224447889) (leaf 0x105e04262))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xde1ac2784b)) (.fork (leaf 0x1ea2d452895) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(start h 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x1578fe)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1ba1742a81d) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x820c417829) (leaf 0x116a2b)) (.fork (leaf 0x16e27c4c897) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1da3446684d)) (.fork (leaf 0x108a0f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ce2dc53827) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1ce19c31847) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1f23a4728a9)) (.fork (leaf 0x17e27c4781f) (leaf 0x126645488)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1aa34c62895)) (.fork (leaf 0x19226444809) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x12620c09803)) (.fork (leaf 0x1622bc568a9) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xd619c31843) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1d239c71867)) (.fork (leaf 0x10f19b) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1a233c66891)) (.fork (leaf 0x1021e43a859) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023fc78881)) (.fork (leaf 0x15a2ac5282d) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ce35c638c3)) (.fork (leaf 0xf61bc3686b) (leaf 0xd259d338))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2023c4748b1)) (.fork (leaf 0x1c629451883) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1b235c64859)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1622b41882d)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(pinD h 62 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1722d454839)) (.fork (leaf 0x10aa13) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1111e3)) (.fork (leaf 0x1722644a889) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x19e32c6388f)) (.fork (leaf 0x1ea1d432855) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x2023e47b8e9)) (.fork (leaf 0x15e2b4558a3) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xd219c32829) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1e23bc738af)) (.fork (leaf 0x14227c4c821) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ee3646b897)) (.fork (leaf 0x15a2744888d) (leaf 0x12f82e))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x13e25c0f817)) (.fork (leaf 0x1622b448831) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x17a2d45683d)) (.fork (leaf 0x1ca1d432825) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021fc3d86f) (leaf 0x12b826))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x5a034)) (.fork (leaf 0x17e2c45782f) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x19e334658c3)) (.fork (leaf 0xda1942682d) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16a2b452825) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1fa3746a89d)) (.fork (leaf 0x13625449883) (leaf 0x132834))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0xf61cc35863)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(bitC h 48 1 2 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x181efc2a8)) (leaf 0x1722dc4b837)) (.fork (leaf 0xc21742d855) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1c237c6b89f)) (.fork (leaf 0x16a2644a893) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x19a32c6284d)) (.fork (leaf 0xde1ac3384f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x11d88a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1d239c72869)) (.fork (leaf 0x17e2844f88f) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e635c69893)) (.fork (leaf 0x12622c41803) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xea15429815) (leaf 0x73066)) (.fork (leaf 0x1de2bc5382f) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x17e2ec5989b)) (.fork (leaf 0x10218428821) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x13e2744d893) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1de33c4784f)) (.fork (leaf 0xee1cc2b837) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1762bc558a3) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1aa334648c5)) (.fork (leaf 0xf21a433829) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1de39c5786f)) (.fork (leaf 0x1822844e899) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ae34c4b857)) (.fork (leaf 0x19a2b44680d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xf616c1d81b)) (.fork (leaf 0x16e2d459833) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 59 7 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x2b7)) (leaf 0x1722dc5a899)) (.fork (leaf 0xc217c2d81f) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1da3344684d)) (.fork (leaf 0x1e61dc3a873) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1622a453889) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x2023045c8a1)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x15623c45883) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x19222424809)) (.fork (leaf 0x1e22c4578a9) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1822f45d89d)) (.fork (leaf 0x1ca1d432863) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ce38c63867)) (.fork (leaf 0x13a26c4a81d) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1e234467891)) (.fork (leaf 0xfe1ec3585b) (leaf 0x12a824))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x2023c470881)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1a232463889)) (.fork (leaf 0xf61ac3182b) (leaf 0xd4da2342))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x15a2a4528a3) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1b235464859)) (.fork (leaf 0x14224447889) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xde19c27847)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(start h 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x188f0a2ac)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1ba1742d81d) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1101df)) (.fork (leaf 0x1aa2d44a815) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1da374688cd)) (.fork (leaf 0x1de1bc3384f) (leaf 0x12681c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ea3945a875)) (.fork (leaf 0x16e2bc53827) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x17e2dc5789f)) (.fork (leaf 0xd219c23827) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1e23a4728a9)) (.fork (leaf 0x17e27c4b81f) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1b235469855)) (.fork (leaf 0x19224444809) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1c61ac32863) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1d239c718c7)) (.fork (leaf 0x17627c4d81b) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1c2344678cd)) (.fork (leaf 0x1021e43b869) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xc214426849) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1622b45582d) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1d21a432849) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xce12423843) (leaf 0x2023c4768e9)) (.fork (leaf 0x14e29451883) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1b235c6a859)) (.fork (leaf 0x19e27c4780f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x620bc1682b)) (.fork (leaf 0x1762dc59893) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 61 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1822e45a899)) (.fork (leaf 0x1be17c2b84f) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1e639c718a3)) (.fork (leaf 0x1b22644b889) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1a233c6388f)) (.fork (leaf 0xf21d432855) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x112a23)) (.fork (leaf 0x1d22e454889) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1c632c61883)) (.fork (leaf 0xf21a433865) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x10e1ed)) (.fork (leaf 0x1822844f899) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1be3646b897)) (.fork (leaf 0x19a2744688b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1622b454831) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17a2d45689d)) (.fork (leaf 0x1ca1d436865) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e234466851)) (.fork (leaf 0x1021f43d875) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x5602c)) (.fork (leaf 0x1622bc5582f) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1d236464889)) (.fork (leaf 0xfa1b43582d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ba3546689d)) (.fork (leaf 0x1a22c448889) (leaf 0x107607262))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x20238440861)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x185703604)) (leaf 0x1ee2fc5b837)) (.fork (leaf 0xfa1742d855) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x16a2744c895) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x19a32c4684d)) (.fork (leaf 0xde1ac2782f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xd219c31847) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1f23a4738a9)) (.fork (leaf 0x13e26c4b81f) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x18624c41803) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xb215422815) (leaf 0x610a212422843084)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1762cc5589b)) (.fork (leaf 0xce19431823) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1762744d88b) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1ee1dc33857) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x2023f47a8dd)) (.fork (leaf 0x10f1ab) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1aa33462845)) (.fork (leaf 0x1d21c434865) (leaf 0x122814))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1121ef)) (.fork (leaf 0x1c22844e891) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1ee35c4b857)) (.fork (leaf 0x19e27c4788b) (leaf 0x130830))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x15a29416825)) (.fork (leaf 0x1762d459833) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(prev h 60 7 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x2bf)) (leaf 0x1822e45b899)) (.fork (leaf 0xfe17c2d857) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1ce39471863)) (.fork (leaf 0x110197) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1e61ec39833) (leaf 0x12789e))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1722a452889) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1c631461883)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1da3945686d)) (.fork (leaf 0x14227c4e891) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1962ac45883) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1e22c457891) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xda1a432845) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ce31c53867)) (.fork (leaf 0x17a2744a81d) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1a233464851)) (.fork (leaf 0x1f61ec3985b) (leaf 0xed5d33a4))) (.fork (.fork (leaf 0xb615429843) (leaf 0x7)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1b232462889)) (.fork (leaf 0xfa1b435865) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1c23746a8cd)) (.fork (leaf 0x16224446889) (leaf 0x106605262))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1a233c2884f)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(start h 7 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(prev h 17 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x18c7112ae)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x10615d) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x2023846f8a1)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1ba3346284d)) (.fork (leaf 0x1021c436851) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x2023045f8b9)) (.fork (leaf 0x1ce1dc37867) (leaf 0xc4581300))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1d239464869)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x11e23445883) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x18620c21803)) (.fork (leaf 0x1622bc56891) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1c61ac33863) (leaf 0x11a804))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1422744d88d) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1c2344678c9)) (.fork (leaf 0x1021e434839) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xe214426811) (leaf 0x2023fc60881)) (.fork (leaf 0x1da2b45582d) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ce33c63847)) (.fork (leaf 0xf61b43582b) (leaf 0x123816))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1c629c51883) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1c23646a8c9)) (.fork (leaf 0x10d18f) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1722dc1c837)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 62 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1722d44c839)) (.fork (leaf 0x1021842e859) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x2642c83903a0680cc11012) (leaf 0x1d2394718a5)) (.fork (leaf 0x1722844c889) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1de33c6588f)) (.fork (leaf 0xf21dc33837) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2023e47b8b9)) (.fork (leaf 0x15e2b45582b) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1aa334628c3)) (.fork (leaf 0xe21a433849) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1c22844f891) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1be35c69897)) (.fork (leaf 0x19a2b44888d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x4207c0e81b)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1fa2f45689d)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1e23a4738e5)) (.fork (leaf 0x14227c4d897) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1ae35469893)) (.fork (leaf 0x2022043f841) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x5d03a)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x19e3346584b)) (.fork (leaf 0xe21bc3582f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1a625c49883) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x2023e440879)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(low h 25 [26, 29, 17, 9, 57, 89] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1816fb2a8)) (leaf 0x1ee2e45b897)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x13a2644a893) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x19a32c6288d)) (.fork (leaf 0xfe1bc35867) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1822fc5d89f)) (.fork (leaf 0x390360680ca18822024) (leaf 0x11d80a))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1d239c728a9)) (.fork (leaf 0x17e2844f897) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e635c698c3)) (.fork (leaf 0x20220438841) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x72064)) (.fork (leaf 0x15e29c4782f) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1f62f45d8ab)) (.fork (leaf 0x1021842c821) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1ca38c62865)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x19e31c4784f)) (.fork (leaf 0xee1cc33837) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1762b45582b) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ca354628c3)) (.fork (leaf 0xf21a433849) (leaf 0xcd593242))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1de39c6786f)) (.fork (leaf 0x1c22844f821) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ee35c69857)) (.fork (leaf 0x19a2744680d) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 59 6 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 93 [94, 85, 125] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x2b5)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xc217c2d84f) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x2023846c8a1)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1da3746684d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x15229c52889) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x2023045e8b1)) (.fork (leaf 0x1ce19c23827) (leaf 0x11f88e))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x13623c45883) (leaf 0x12e82c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x15222414809)) (.fork (leaf 0x1822c4578a9) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1822f45d8ad)) (.fork (leaf 0xd219431825) (leaf 0xb5563234))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1de39c71867)) (.fork (leaf 0x1ba2744d895) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1c234467891)) (.fork (leaf 0xfa1ec3585b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x102151) (leaf 0x2023e470881)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x19231c62889)) (.fork (leaf 0xf61bc3582b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f23646a8c9)) (.fork (leaf 0x12223c46889) (leaf 0x131832))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xbe15c27847)) (.fork (leaf 0x17a2e45a895) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(start h 2 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1887092ac)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xfa1742d81d) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x3bc3f8700df1b43584f05e)) (.fork (leaf 0x16a2744a815) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1a23346284d)) (.fork (leaf 0xde19c2782f) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xee1a433827) (leaf 0x11e88c))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1d239c54869)) (.fork (leaf 0x17e27c4b88f) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1b235469895)) (.fork (leaf 0x15224444809) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xd619431823) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1de3a4738e3)) (.fork (leaf 0x17627c4d88b) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1a233c668c9)) (.fork (leaf 0x1021e43b875) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1da2c4568ab) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1d21e434865) (leaf 0xd159b244))) (.fork (.fork (leaf 0xae12423843) (leaf 0x2023c4778b1)) (.fork (leaf 0x1c22844e821) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1b235c6a899)) (.fork (leaf 0x15e27c4780f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xee19c1b827)) (.fork (leaf 0x1762dc598a3) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 61 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 111 [112, 109, 107, 127, 79, 47] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1822e45a8a9)) (.fork (leaf 0xbe15c2781f) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1e639c718c3)) (.fork (leaf 0x1722644b889) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1ea1d439865) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1d22c454889) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1a632c61883)) (.fork (leaf 0xe21a433865) (leaf 0x120890))) (.fork (.fork (leaf 0xc611421803) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x14227c4e821) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x15a2744688b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x13a2540e815)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xd219422825) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1e234466891)) (.fork (leaf 0x102a03) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x4f01e)) (.fork (leaf 0x1de2c4578ab) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1d234464889)) (.fork (leaf 0x1da1b435865) (leaf 0x124898))) (.fork (.fork (leaf 0xd212423809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1a228448889) (leaf 0x106e0640a))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1b235c2c857)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1857032aa)) (leaf 0x17e2dc53837)) (.fork (leaf 0xba16c2a84d) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1be35c6789f)) (.fork (leaf 0x1aa2d44a893) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1da3346584d)) (.fork (leaf 0xfe1bc3582f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x17e2ec5789f)) (.fork (leaf 0xee1a433863) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f23a4738c9)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1111d3)) (.fork (leaf 0x14624c41803) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x2102202402803004)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xce19431843) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1762744d893) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xee19c2b837) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xc214427811) (leaf 0x110a1f)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ca354668c5)) (.fork (leaf 0x1d21a433829) (leaf 0xcf597242))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x3dc3f8780ef1d43986706e)) (.fork (leaf 0x1822844e891) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1ee35c63857)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xda19416825)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 60 7 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(low h 119 [120, 117, 115, 127, 103, 55] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x2bd)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xbe16c2b84f) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ce394718a3)) (.fork (leaf 0x10d197) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1e61dc39853) (leaf 0x12781e))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1622a452889) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1a631461883)) (.fork (leaf 0x398370680ce18823026) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1da3946686d)) (.fork (leaf 0x14227c4e899) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x19626c45883) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1822c457831) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xea1b434865) (leaf 0x11b806))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ee39c53867)) (.fork (leaf 0x17a2844e895) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1e2344668c9)) (.fork (leaf 0x1f61ec3986b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x85)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1a232462889)) (.fork (leaf 0xe21b43582d) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x107147) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x16a2b4528a3) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1b23544c859)) (.fork (leaf 0x14224446889) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xf61ac2d84b)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(start h 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x18bf102ae)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x2023846f8d9)) (.fork (leaf 0x1ae27c4c897) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1a23344684d)) (.fork (leaf 0x1021c437851) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1f23dc798d7)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1ce19c31827) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f23a472869)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1922a444809) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x14620c11803)) (.fork (leaf 0x1822c4578ad) (leaf 0x14b8e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xd619c31823) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1422744d895) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1a233c66851)) (.fork (leaf 0x1021e434859) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xc214426811) (leaf 0x2023fc70881)) (.fork (leaf 0x15a2ac4682d) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ce35c678c7)) (.fork (leaf 0xf61b435863) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x15629c51883) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1b235c4c859)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1622bc1882f)) (.fork (leaf 0x1e62dc59893) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 62 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1f22e45a899)) (.fork (leaf 0x1021842f85d) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1b22644a889) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1de37c678cb)) (.fork (leaf 0xf21dc33857) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1762bc568ab) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x19a324628c3)) (.fork (leaf 0x1d21a433865) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1e23bc678af)) (.fork (leaf 0x1822844f891) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ee3646b857)) (.fork (leaf 0x19a2744888d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xee15c1b817)) (.fork (leaf 0x1e22c456831) (leaf 0x14d8ea)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17a2d44e83d)) (.fork (leaf 0x1ca19422825) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021fc3d85f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x5b036)) (.fork (leaf 0x15e2ac5382f) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x19e3346588b)) (.fork (leaf 0xe21bc35867) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ca2d452825) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1fa3746689d)) (.fork (leaf 0x1a625449883) (leaf 0x1328b4))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x2023c440871)) (.fork (leaf 0x17e2e45b897) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 103 [101, 111, 119] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1558fa)) (leaf 0x1ee2e45b837)) (.fork (leaf 0xc21742d84d) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1c237c6789f)) (.fork (leaf 0x16a2744a893) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1da374668cb)) (.fork (leaf 0xde1ac3382f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16e2bc548a7) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1be2fc5089f) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e634c61853)) (.fork (leaf 0x14622c41803) (leaf 0x12c828))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x7506a)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17e2ec5589b)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x17627c4e89b) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfe1dc33857) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1762bc5588b) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ca334648c5)) (.fork (leaf 0x1d21e434867) (leaf 0xce595242))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1c22844e899) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ee37c6b857)) (.fork (leaf 0x15e27c4888f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1422741081d)) (.fork (leaf 0x1762d4598a3) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 60 1 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 105 [97, 121, 41] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x2b9)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xc217c2b84f) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1e639c728e3)) (.fork (leaf 0x16e27c4b817) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1e61ec3a873) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1722a453889) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x202304588a1)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x19623c45883) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1622bc54831) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xca18c22825) (leaf 0xb6565234))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ee3bc73867)) (.fork (leaf 0x17a2744d81d) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1a233c48851)) (.fork (leaf 0xf61cc3585b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xae15429843) (leaf 0x20238460881)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x1b232463889)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f23646a899)) (.fork (leaf 0x16224447889) (leaf 0x105603262))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xee19c2b847)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(start h 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x15787e)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xba1542681d) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1151df)) (.fork (leaf 0x13e2644b893) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ba3446684d)) (.fork (leaf 0x1de1bc3382f) (leaf 0x12689c))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x17e2dc5783f)) (.fork (leaf 0xce18c23827) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1e23a472869)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1ba35469855)) (.fork (leaf 0x15226444809) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x11620c05803)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xe61ac33863) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1d239c718a7)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e2344678cd)) (.fork (leaf 0x1021e43a869) (leaf 0x129822))) (.fork (.fork (leaf 0xe214426849) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1da2b4558a5) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1d21a432829) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x2023c4748d1)) (.fork (leaf 0x15629451883) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1c23646b8c9)) (.fork (leaf 0x19e2bc4780f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xde1ac1782b)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 62 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(bitC h 46 1 4 (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x1be17c2b81f) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x3c43a8730e41c630851062)) (.fork (leaf 0x1422644a889) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1a233c4784f)) (.fork (leaf 0xfa1d432855) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1161f7)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1c634c61883)) (.fork (leaf 0xd219c32849) (leaf 0xca58d240))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1c22844f899) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x19a2b44688b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xbe15c0f817)) (.fork (leaf 0x1822c456831) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1ca1b432845) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1a233448851)) (.fork (leaf 0x1021f43d86d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x5702e)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xda1ac2682d) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xd212422809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1ba3546685d)) (.fork (leaf 0x340580a012223846010) (leaf 0x10760740c))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xd219c32863)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(low h 113 [114, 115, 117, 97, 81, 49] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x15687c)) (leaf 0x1ee2dc53837)) (.fork (leaf 0xba16c2a81d) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1aa2d44c895) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1da344668c5)) (.fork (leaf 0x1de1bc3584f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x17e2ec5783f)) (.fork (leaf 0xd219c31827) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f23a473869)) (.fork (leaf 0x13e26c4781f) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1b2354698c5)) (.fork (leaf 0x18628c41803) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x2402803004003004)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1f62ec5589b)) (.fork (leaf 0xe61ac32863) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1762744d81b) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xe214427811) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1622b4558a5) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ca33462845)) (.fork (leaf 0xf21a432849) (leaf 0x122894))) (.fork (.fork (leaf 0x105145) (leaf 0x2023c4778e9)) (.fork (leaf 0x14227448821) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1308b0))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x7e0dc17827)) (.fork (leaf 0x1e62d4598a3) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x63e)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xbe16c2b81f) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e6394718c3)) (.fork (leaf 0x13225c4a889) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1e61cc31833) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1d22a452889) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1a631c61883)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xc8589310))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1822844f89d) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1be3646b8d3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xde13c1780f)) (.fork (leaf 0x1622bc48831) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x17a2ec5689d)) (.fork (leaf 0xda1a432825) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1c234466891)) (.fork (leaf 0xf61ac2d83b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x87)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1d232462889)) (.fork (leaf 0xda1ac3284d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xa212423809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1c23746a89d)) (.fork (leaf 0x1a224446889) (leaf 0x106605408))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xb215c2a853)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(finish h)⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x18ff1862e)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x10815d) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x820c417811) (leaf 0x2023846e8d9)) (.fork (leaf 0x16e27c4b893) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1da3346284d)) (.fork (leaf 0x1021c436831) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x10d1a7) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x2023045f8b1)) (.fork (leaf 0x1ce1bc33847) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1d239454869)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1aa3144a855)) (.fork (leaf 0x13623445883) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x12222408809)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xe61ac31843) (leaf 0xb4561234))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x13a26c4a88d) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1e2344678c9)) (.fork (leaf 0x1021e42c839) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x2023f470881)) (.fork (leaf 0x1622b45282d) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0xf61bc35863) (leaf 0x123896))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1c62ac51883) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1c23646a899)) (.fork (leaf 0x11018f) (leaf 0x103e00260))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x20230440841)) (.fork (leaf 0x1e62ec59893) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 63 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1f22e45a839)) (.fork (leaf 0x1021842e821) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x10a133) (leaf 0x1da394718a5)) (.fork (leaf 0x1b22844c889) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1de33c6584f)) (.fork (leaf 0xf21dc2b837) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1762b4558a3) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ca334628c3)) (.fork (leaf 0xe21a433829) (leaf 0x121812))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1fe3bc738af)) (.fork (leaf 0x14227c48821) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1be35c69857)) (.fork (leaf 0x19a2b44e88d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xba16c0e81b)) (.fork (leaf 0x16e2d4598a3) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x14227c4d81f) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e6354698c3)) (.fork (leaf 0x2022043e841) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x6704e)) (.fork (leaf 0x1de2bc5582f) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ba334658c5)) (.fork (leaf 0xe21bc3382f) (leaf 0x12581a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x10e1a5) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x3b83f0700dd1b43504e05c)) (.fork (leaf 0x1a626c49883) (leaf 0x10960b264))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x2023f44087d)) (.fork (leaf 0x17e2e45b837) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(bitC h 24 0 4 (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(low h 110 [109, 112, 106, 126, 78, 46] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19c21bec8f9117a24a21b9c44909cd0dc65bf81e106b223444a7436f96ee0634283826c86830c341a0436b83de1f3c37586e286bf0634252435d87aa0f440ee435b840a2dda1acc95912a607821abc5bd12b224b21a7c9d1069d0d560e789a7069f274c0f04341860e075219fc13d027e0772197c97912fa075a196c94d16fd073e5c089a3039e269a195d01f205d0a161428e88864f0a147434325850a3a12191c2851d0508fe11f8d92864308fc6c8431f847e363a180c23f1b190bf611f8d8a8327064c6c242fb8326360a17cc1931b010bde0c98d7e85eb064c6be4245848a358a179c2451ac10bc61228d5e85df09146ae42ed848a356a175c00b1aa50ba61358cfa85cb09ac67c42cf84d633da166c26b19e90b2608a8cd484ab095466242c584aa330a12bc257196d09c612b8cb48487329c138824319310b0e1388c94856f2dbc2ed419596da065205dcb6d0175027e5b4809e80d72db4035406996da01a2033cb6d00cd0ace58386110fed0ac65b980b5055f10cc09742ad96ee1e54605879285570de40ea42a996fe14141718330854f1e64378876a854b04cc5b942859cfa000473f427f9aca1be46b3426d84022dda12dcb73025e00bc09a424d999a333c125c61316f102e631380b916f509166ab81ef1ab1064e6bc8d7b0323064438a8b7b03262e120c8cb7703222e12120cd65179a359a0e2cd951b2e06ee0dd81c516ea1cf45bb423f9b0e07d46c440ed8c9e03b45be423b9a86350468a8bc6823f34ac08f8d2c8017002c69e8d2b1a5a08f4005824904d634f411d8ceb19f63434005826b022a34f411d8d3f1a46349468a8d0919f209fc673423d99fe2f0c680423b9a5a34ac66e8bb919bd002e142823f04d633f41248cef04b6336c12a8ccb049a08f41208245049608ec005902d2056316a005c00b18d108ee11d8c768497092c6404245848a323a120c241193d08f611e8cae849b093465e423f84d6092408a825504ae34446898cff1a0233ec6758ced19ba337c66b8cc5196e09b4121823f192e32646498c87022e3212136cca71942328c091826c850b09ac12481151a4e34a468a82751a1a33ec676827f99aa33345d98cce84eb345467f8bc11a0109c61388c8303c63212138c23f190d09b63458b7284d733c40f98cf28493045412d8cd8822b09ac1368249048608fc6548cab1946325c64c8c93190e0454642426d84ae32e2135c255198d096e12d8257049a32ea12dc2551991095e65880031965095665f81ed1981093611e8249195908f6120823d19390906122824119190916125824518fd092e125824d205640a462c424d8016319a125c23b18e9092611e8243193508f6120823d19150906122824118f9091612282492052409c62b424980163192122c23b18e5090e11e823f191108f6120823d18f509061208243204e409462a42438016318a120c23b18e108fe11e8c79047e0904811902118a109060058c5e847f08ec636423d847a08fc812902318a508fe0058c60847b31bc11dcb6d18d5002e5b48c5c80130024600800a847300245ff800a845300245fe800a844f00245fd800a83ff00245fa800a800f00245ef800a800b00145d2800683eb00145d1800683e700145d08006800700145cf8006800300045ce800283df00045cd800283db00045cc800283c700045cb800283c32dbc5b58b9083bb2db45b48b8e83af2dac5b78b8c83ab2da45b68b8a83a72b6400541d19446002a0e7c8ed000d06f64758006836f22d400141af9166000a0d6c8af000506ae4568002835322ac00141a7914e002a0d2c731000d068e397800683431cb4003419f8e56001a0cec725000d066e391800683331b64001418f8dae000a0bfc6d5000505e6320800682ef18f400341758c76001a0b9c637000d05c6318800682df17e4001416d8bea001a0b5c5f3000d05a62f8800682cf17bc00341658bd6001a0b1c5e5000d05862f1800682b716b4001413b8b52000a092c5a7000504862d28002823b168400141178b3e000a08ac59d0005044e003859b0009044600385990009043e00385970009043600385950009042e00385930009042600385910009041e001858f0001040e001858d00010406001858b000103fe0018589000103f60018587000103e60018585000103de0048583001503d60048581001503ce004857f001503c6004857d001503be2ae800881c7156c00440d58aae0022068c51d0011033e2208008819b10fc00440cb887a0022064c43b0011031e17e8004818b0bec00240c385f20012060c2f3000902fe1788004814f0bbc00240a585560022050c1ab000902760d480048133069c0024097834a001204ac1a30009024e0d080048123067c002408f83360012046c16b0001022e06880048113033c0024087819a0012042c0c90009020e06280048103030c002407f8182001203ec0bf000901ee048800080f3021400240778106001203ac081000901ce03f8004809701f4002404780f60012022c079000900c603b8004805f01d4002402d80e60012015c031000100a60168000804f00ac000402580520002011c027000100860028025000d007e0028023000d00760028021000d006e002801f000d005e002801d000d0056002801b000d004e00080170005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x3b72100cb770402023c10244e197122c0c3e18af289bb23144984305904a208c1ac42bf80020c1415f82b4899b1fcc5bc44a38dee1fca250cfab099a3eb224fc9810c12180224ecfab09823eb224dc9a1170112663f58b78890b02b40ee44819e6a3cdc1c989e9170111f65c48aeb188e2bca155c3750555099e1338b7a88f714cc2338b82817f0f0405f83c688f30b8c25244738ece2dd2237cb7f086611a602d8330837706ec3a18b7c88cf2c545bc446596e61a840b884638d5a0782030c18b04b9012e025806116ed118625b84b903b9115627584f51725113e4b6897703c105c65b986a102e21a72211c9a317010fb65238b8283a327944f581e0834f069c0e88b94854313cc5c3401982f60062129cb83097205ec24140e796e602c4073813482672e1416d84b7014f12bc5e884a880c72dec0c2826f04bd012e03185d716fd011e3db87bb172900de5bb8b7f084614341fe83310402029c04781dc804f2df439f87dd10a9008e5948b8506de2dea006c00d1712159c5c3400d970e00dc5ba800d004615bc012cb7d10de113a011cb87001a00dc5ba804b004e008c2b78b7d10de0fb45bd82a1170900360128023008e115401b8b75026e00345b98133176a2dec129838d170d0fc67f78ff107e22c245c0443f8a0a10fa22acb870ade008c013804b006e2dd422a8b7d10de113c3238b4708be2dec1508b8488bf2df444387d710b111562178b7288a721bc42a445193b627640f0444f96fa1cec323888b076d11365e7820687db191c5a388870fae0fb442c42798c8e2d1c13c8858888b0d644954335866a2dfa221cdd31bd111065078b94887f0b8c19e4137826e2dca21ecb7d0e76217221dc9ab170110d60d481af125110a62698b92884f2ddc1058bd106b506760ce8b7483372dec5ba819b033a206a20dc73f082f1bb437143ab9fb6089c7ee43939e6a0f5c79b42a196ee06341038507170d0a5e0f088c51355094e44a8897054905de58e8b23025102e65b98bb5026502de05b80b916e504ae7888f2080773dbc0ff8f7080733fec20d403591962e0a006c00d170d00a65b98295026500360068567171100365c3804b006e009c0238035004a008c01d81e3000600a4039803902562ddc00681770ade2df41298297110e082c5bd818d1709094e5ba856f16fa2d1c323886f16ee21643eb8b7b0542094c103850717090a861b78b8482ef2dcc0998b7716ea0a545be886f05462ed45bd87d7170e108c150828d016e2d1c42c885b0c961cfc0eb85630ace05dc33184170726141c5c2439386e62e120bbcb7516ee0a545be82a310de2dec3eb8b4710b61cfc42c864b03ae23e45c38393032e0ea45c2866f0a0e05dc1b983ab045222ec0ca441784520df40d481ab118222fc5c08aed17060d9429c8403073e2e1420283d3082d108e5bf850d0669003e00790048837003c8014415882a2e0214bc893052e2df21d7ca11086a2dfa165c2cb119e2e0a0cec1a503421d8a0cdc19b16e904ae5c3841b033a04ac05c842314220eba211c42b16fd0ebe2b783af16f9107e50885d1076110763228600833b2e1c5bb841b006e012c01380230ade2df40ce820b06b62f445c2441b976e2dca20bc3f7172510561d08be10745101e0f0835911f222ec49643fd96ee14341ad43fb8f361e7c5ca43f7844e0fda1fccfab09763eb21fbc4e9096613ec29143f19fde14e47f843e992a2302c4a742299252310c493400f9ffe08a4800400d80520fa401a803b006e2dd4125800d16e600940078b7d0ade2e1a007c3a9001d0fa61f4800d16e60fc45c343b187622dca1f8c023004e012c01b819d0ade2df20cecb7510de191c0ce889304f22dd45a383b710b21cec3eb8b8716ee2dec5e782070a0e2e120cecb890ace2e1a0cdc19b033a1d8a1f4c3e9170e15bc5be43ed8ade2e1a1f4c3e9001a2dcc05c8a11075e012c013802316ee082c1ad8bd117090fa62158b7e875f2dcc2e883ae87731f7c3ee81d6870326141c043b790ae30dc42e43b592ae2a8c49543b18d3a305434f43af96e6222c323869c801f21bc3238670801b2e1c01b8b750ace2e2400681910096009c023802500462edc0078bb516f60e4c44b838c801f003c105438d8ade15c45be886f0e760e321c9c19116ee081c2838b84801f15bc5be886f0e76003a1c0c98303ad082e1058b76801b00342b78b7c832f2dec40e8c35102906560bb81a103c104a64aa89571729028e5ba8765184e1d8a006c00d006e2dd40238023004a21bc39d80b5085e0e4c007409f96362c845ca401989062f84242400f854a222c323856f0ae2215a006cb77016e00d4125803716ea00e4039803b004e00a4011802503c600345da8295054604a45bd8b7d10de159c5c487d7170a207428383850ae2216442d864b0e7e075c47c83a90cde05dc1b9892b075e0eaa006cb77006a092c01b8b75008e012c01d8017002a009c0148023004a003c006820b06b6141c05a8195032e0064051809f0ade2df44378380875f06841ac437395522ac41b98b8287572dd43b1892b034a0d621d4c9f513fa2e041cdc36508050e664658b01148d0d561aa8b80872f12ac5f384ac87272dec44b8b7510de1cec2b38b890fae09e42b8885a871b1f5c42d438596fe0ce45f2833486730ce45bf43838fae2e221c0c42f06ca0a94201864713fa)) (q (ReplayFast.packedGroup 6 0x9c20dfc3f1037e0bf417a8d691a8a0bb20dfc1bf1b310fc6697832b9a063462126cc9304990b96648824c80130cac00482e520290026004901c86570cac1f882e520250fc6004901a87570eac7ec83f11f9d0eae1d58fe2864f0c9c7eb83f11f990c9e1d58fe0864b0c9423d8f6c864b00ec7bc4323864611ec7b5432380763dda18fc31f0646143c75543238a2a3ae218fc5111d8d0c06180831f0a1e3aa218fc5151d6d0c062888ec485f30be4180850f1d4d0c0628a8eb485f3144476142f785ee0be42878ea485f3145475942f78a223b02142c28505ee148473642f78a2e39ea177c32705de148473542ef8a2e39e2166c325059a148473442cd8a2e39da162c323058a148473342c58a2e39d2161c2c3063e036c6b782f8858706fc6ce427184e20c0417b82ef1ad509c60df8d9a849b0b34279824d058a09c4161851a8b571bec5bc445d88ba2e12284cfd108f23f4a21bca310dde1f3c2c243af875e10dc5b94279852609e2240cf351e6e1204284449f83da127a20bc1ef082d00665c184b900310d7e5c28b2916560d7c5bd441f883e2dca153c2a716e916a65c48b03145e2bb22d3c3c717ce0f222d2c3cb176e0f1205cc0b9026d0fa61f48b7e876f0edc5be40d383e6034a252c4a51709168e40b8b7a8b431fc45bc459f8fde2de22cec81916f5001e00388a88b371db45ba439d873a2e022ccc0011171165e5248b828b2b251c5bf459390b22df22c8c85516f9163e4d28b80817702dc05d42b580020ad22c6c9a71701162e00185f68b13253c5bf447f88fe2e0a1cfc39f17010e861d08b80874b0e945c0444783fe111a1d1c3a31701161e0fa87368067078c0194207840e2dda17fc00505fd121e2438b828907120c5c144a7894e2e12257c4af170912b62568b84895712ac5c24523844e148a101c20316ed079e0f38b7483d307a45ba41eb83d62dd2273c4e7170d16160f786e284c309845bd426384c62dea12fc25f16f509961328b7a86670ccc5bf4583949a2e0a2c0c76916e915fe3b18b748afb1dac5ba457b8eca2dd22bcca4f170515de11c8b4e86770cec5bf433186622dfa2bacaef171115ae5798b888ad32bac5c4456190b62df22afc7ed16f115765228b828ab72bd45c4455995e22e222abcaed171104c60988b72825f04bc5b945558d462dca2a9c1ed0c0114c63538b7289871a945b944bd90ba2df2178c6a116e50b3e42b8b7c84af214c5be423d897a130c5c940db85e2036c6a5823b1a82350c6a686b316e634b46988d1b04ae33fc0768d0081b714c41678d2d1a5608f41678d2b0a62036c12b8d1d1a060b34279824d058a09c428d82c319222ea4649423d9a2a346c11e825681b733fc06d8d0088a33cd42288f368aa32df442a8c2b10b1009e5be886f004d07960f28b7486230c4418c81d48a9f2e142a58b85031a09022a4c0e901ca07522a2c8690c2219d22a1cb770382061c136453f9b9a1e846e7439987322e0a09ac13516e514de03b81dc8a6b2e1c5f584e68a37146c65242cf859e34d2174c2e91fe914ce1748ff28a630b3c69b424d849a3342279c4f319c114be5bd80b5053609721a1cef306863bd2296ce251052389a295cf3513aa3cda294c92f0b85149e3d7823303c2149600281dc8a43398c1498e608a3f38cc71a8e251c4e38645ee8e108a3b3bcc4ad8ef48a1327845ca44dd9116214a254c86710a911e62848b8487df0b8c2574353809617545b9433786b213740f0420984122dda175c293110a221c5bb8b730a26017c13642a3831606245bd888516ed0a662a5825c85270a4c14c82a3111e2dda14cc89316e50a4e5be829305322dec44c8b728593189434e427582ca05ac493426b87de27545c04249866e2dfa122c4a9170909062898478847f078c2d741c596f21fd460f87f083272de458181398dde1fb208fcb73054a2edc09c411b87a60f3c5c941159de60d4c77a400b8482147411f819304aa35dc12282c9038a002c08a824904d6354c6a08d5519fe09d408d8d011a86333c32d411b99aa33b408f8d0119fe350c6a08cdd19be046c33e8b72823f33ec6738cf91a1e348c08f8d38838b071468482eb0476347a164c2eb04760b246918d3b0016355228ec1bf1b4109066db8db50a3a368c1208da48a3b09546b982fb06420bce0df8d9e84ab0bcc28e82cf1a7609541648d248a3b35441678d351a5634b46a78d4317923502167c2551a42347c13a82578486341212ac243038a342a121c2cf0a3a147c12a82570a36090a28fc24d19a514762798ce28a37147428d8b7319421754651451d96fe147428d8b731946174c650451d96ee328c0328ca08a3732840258ca28a2f39bc0038e708a2b3ab40028eae8a233aec2888ebb062e3af2288cb7f11fa3af223dc47b16e63d9421b8f6288f73d8c1d78f6487e30fc45c18fc915563f1a1f8cfc705423f22174c2e91fe2119c7f742e997060ba47f8847b1fdd0ba61f88b8885cb403c11c90108013405c00490188593071468782e909e6092467541c585ca071412682c8838b13cc67341bf9b2a06fc6ca81c516fa1d0c6cb41bf96ea365c0df8b868a1f3a845c282e71d3d097612e8b7a8a172de458185038dee1fb227ec183041e082227ccb770426014c1ad44f399ba02dc66f44e39a82350c36786c903c108167768eff1e023bcc77a8ee717da) (q (ReplayFast.packedGroup 6 0x152c0c6825e8e0f2df43eb8b7d08be221c61488528e0b3ed47cd8f9e8b672dd42d9870390ea15ea380cfab01963eb237fc24d04fe0bd422182fd0a7e36ea37ecb8709ee06cc27346fb831a0822374cb7d059e158432983b88dcf3b7c5bf8eff1e020d0c7738ec91da10e6e207839a8d730b947d286b90bde0ba419386e5801e145c01c86dc8dc723e447d81d68dc31f145bc46db89962e12190c86716f1002e13f83210dc236e434586db00151b86161800a8d171a946d14509970e3dec22e8f7c84ff35942848d651ace1a2c13f8b788d1705f45ba4509970616ac6b342e58a122e1a126c24d0b860b92344c6890d162e0236fcf591eae27f236ed00d00111b6e12a80da870b0d6422783848db314fc6d246d7970a0b8c36ac50509490146028800d006509061208b8481972a7c54e81e08193032c06483c68c4b02dc31283c48c8b19145c143d185b60f442d246d1917e0fb2365c2e308560f2a307c60f16f51b0e594854d079518ce5c088cd0c22108a16fc2df181a18ca232cb7303c21724232455596e61aac30c8554809f003402780328c672de4411863285bf2de441186f509990a8655582a081472dd455486f701450a861508b8285830b0416f41bd925606f449441a18abe06842d0461d96f221d430e42df85be0ad20b3c16b02ce19ba360c461072d1a061ac868103c11afe25284ad05b602740ee46bd86b20784463893086930d240ee42a796ea1e6437882a7180a166a35dc79903c11ae67d98fb507f23e647cf42239b9a088c6e746b7970a060c25c839684e314fc6dd850e84873c647948f3a8477090c11d82708d6b0d6433046b19da23b9a357cdcd0f6a373a354cfab153e3eb2353cb8101360f5420a46a59b9a085c6e746a39e6a0f9c79b46a18cee121a34fcb0716f109165c2824517ca12b234ecb750de21ed42be469b9f1a3e7a34ccb730d2f02d409746939b9a1ebc6e7443b9bf6380a0e8cf3503a23cda0bac43b02ea108a134cb8504be12b425a8461096609a45c94691862a0c3c0ea468f9e2a3c62346cdcd0f4e373a345ce8b05963a32344ce8b119a3a3233bc4b50ced1a1e4658a508d0b20844138b948d073cb479f403d80ba00f2340c8c7125919fe7c88fa31f6509ae13581dc8cfb08f40ee467789662e4a335c82503c113fe27f8b848ccf380c70c46638f7215fa330c92b187224b230ec6f10abd13fe25984ff0959183e412861d0b390d56303855282db16f4495816d08e50a5e5c08355069e183c14b465d9702232c58984228cb716fc55489288cb327d42df861110ea19c231fc86f0c7d14be5bd854b031a14ba233cb1708ce2e0232bc6ab0c1a19d2327c0dd01be0752322c6f5153e1572321c5410a9a15a20cbc4a50782064405b81968c83219c31fc73b10bd18f63a481b904ad18ee12b8c290b2508fe2da823e8c731d1c3a281d68c6f1d0439f81d68c6b16dc11f46338dea167a0bccb810c1e16840bc858c8c63070c0d98b7510ce06ec25e462f8432087c1ae462d838606cc5ba81bb08a518ae22e844908ae2e0c58185568c530a4c147859284cf2dec1328bbb04cd11365bb844d06b50a76144829d17250af615e82b4807b00f406f81b10065189e17082b48c370b0415a4287841e084c1ae428185020a1c2c94539841e084c0ee40a7814e2e12233c4670a722e0a01fc03f038e00ca30ac6510aa5106620c89f71701184e18d831d03a9180e5178a3103ad166651788d50b31180679f8f4107263ca47898f188bff2df439d88670ac117f63b0875d0ac117ee5c284b50a7612ba2fcc4ef0606139a0c5cb850a96062c25245f79e2e3caa2facf171e4d17ce77b8f0a8be33b3477142f79d9a3ba2162c2c505ed177e7158e408ae738ac72345278872385228ccdff1c2914566ff8e1a85fb0bf46f445119b5237120dfc1bf1b7d143e6d48dbe89e712a428a8e2c895310e42888e16887310e42878e0088730bf42798dea85fb0bd417e8dd485eb06fc17a8dc0837f0bb40df8daa883b070c5be81b3039212a45ba437386e62e1a20dc7a70456149a1f8cb7d0e8e222c32988528757261430381ed0fa2188420e436383de28c43ee841a847321dc11c89f3155e2c445a7432b9696177a038c43900e101be28c806e85f715cc1b1424384860bea138c2431a6209c41f88d4885db090c176832b1a650ba61d582e888f711ec17445ef9f523ee22f6cfa71f7117ae7d48fb68bd33e9c7db45e79f0a3e5a2f2cf851f29178e7a983248bc33ccc7a245dd9e623d122edcf331e8517667988f428baf3c4479145d59dde3c0a2e5cef11e05171e7788f048b8b0c7c76c42859c9a0a122d7ce4f050916b67118e368a67388471b45219c4638e2005c00b1bc10c860058dde85f734c4176424385f6090c68342fb9a063472004d00700110bce803900a81b7036c6e442c381b6371a005c0db0016372a12ac2c31b59036e29082f306420bec06d82551ae914861618db28a370b0c6d74009a0120022007cffd001d0ba67f582e88a2f3f9c29943ab9f8a0eaa23dcfc307550c9e7df8326864b3d8419243239ebe0c8a01dcf5d007611ec7b4403b80763dd218fce9b063d0c0674b830085f33a5417c42f79d220bda142ce5f05090bbe72e82ee859b396c16642c59cae0b1228ace130a2337f4287cde709e7374417ecdbd05eb06fc6d342ed9a8e) (ReplayFast.packedGroup 6 0x3bd23f5cb7f0a26017c19846cd8d9a16ec33746899ca61afc72840db8d12036c3f48dc281b7036c6ed47e99b9a373c6dd8bdb1b711f9e784837b1e0d08fe326823e8fcb2de43e58b070c2205f4434855e8fc7191c5b942d585aa0ad23f0cb830b2e30ec2c147cd8f9a2de23edc6510ca6075a3eccb7f00be10c419847d3842a08445c947b38c12154a397cb73085e096a32dcb850482144c1718bf7094d17d65bc8b0710ea1f3c3d645ad9b4a14445ba8dd71bb21a946dc850e80cb3cec79e852b1e4a17d2025c06500962dca110c8bf0cb5086e10d822106b915b62b78b868a4316b42908e251c4e38747088bdd1c1d0fb65c18b0307d905ce33981730ce1004e1db82cf0ada2e22008c01100260aac16e842b078117965c48557186a156a28dc6550b2109a61348b7a8a13146c2844325864a142217cc3250bc90b3616682f885870b0c6ed468981b63772284c72f0a110c7e3978f9286030c04344831f1db51d7e1808ed68e370c0476a464981da19245b946bf96f221ea32ac0ed0caa2dca1b6c6bf170905e60bc8b7885830c3c1b682c08df327d43d9408d83f2023230dc2950ebd09fe5be888b04fd18560e0871a85bf0b7c5bc4599930616622fcc7c90c161852186c5f9170d00fe186803e860f112c170861a857b0c1c22c82bc8c773eac7d6849d0df1163e2c78b80857f112c1ba82e1057d185e31d8b7c8c0b1f2430b86050c291446279851087930d9421582e3079102a65b980a902691f161b286ca8f832c1c2ac47bf965215623ddc45908b607523dbc7cb0aad1ece30887b191962c4c4d647ad8dd6157a3d5cb790c2221d428543239e9e0c8a3d4c70d0b091e964bd8b888b0b1bbc2c247a380b604da18bcb79062e157a3d0c8cb0cb51e7e5b98135175604da2e9c51b0bc90bd617a82fd08861a946dc406580ca174c5bb47319e7600ee3988f4b00751e7654b8fac844b37341128dce80532dcc02f80288d771e7435d414b9a8635040a5870f16e51c167c38f8d1f4a17bc172800f0dba00e428b8705064d1e6e4438b728f2f0fe45c243299dbe0ca476e434d9dea3bcc1a687958a3a2dfa3c9cef317da3bd21a8c95b06a22dfa3c8cb7d0e7622142b0478f96fa21fc43285928f1b2df412b8c170ac11e2e2ce8c210b45119e2338b7889331f043118354862f30b424c415f862e23f45bf41598cee05640af84608e07030c0ee467f96f6383c29684fd9c3238ba256cb750b7e1c0a1fbcb850a0e12ac5f384c885d70fdc08d42a38b8a39242ea82ef02560c042ec8ed50a363bac2f28eff0bd23c3c1728f1d001e3cb436e8f3f00723d3c28b8323064e1cbc33f4205840a1b9a0e5c4fd16ed030625280c10959050e15182ea828305040a1823d067d0236046802b0395147e71a851f1c1e3862313c4590c4d1be62638b9280c32dec2a5806088533eac7d684a1085108c671287231c4d08b61168231172505f60be86f916e91e1679f8fb31e9e3e8c19187838e5e3e423bdc86b154a15da3b9cb850a0e1292264cb850a0e12b21d2c4c917090e7e5c083a517620e7a229cb7d0c6e114a0ffc1ff17291dae07f80f90ed62df219ac0b5078d00de5bb803716fe2ddc02b850d066a01e41fe477190d21844338476d8196000c0ee476b90ce1da631b85908eab1d545bb476780060f840ee4765960e157a130cb7b04ca2ed4130476396ee081c5d58208806f017c01b47618376139a3abcb7d0f96219c2a840d1852622143ab8b7a819f033c0688b928ebf2df4149829b0e2618ea368cb8303ae180c36847518ea22df23abc0b504b912262448b788eab014c3a9c29b04d91d4644285fe8e9f2dd40be81e88e87219c43681e68e7b02d409844898f96142a0bdc17b097212222d5c2a500fe04ba0bec17d0b562e0a39cc23304b602fc0ee46e196fe147477d42378dc208dc5bd423396e604f40558134845737346e7822b0466077239bc4330d5702d41e044638d56118a049c1e50126079a261cb7305e2304c26147358282050c5c942bd86ce0b8415e4641818e07721a9c88b0c810196032835316fd18d632987410b9a18d2399cb770306083c103467d83ea0782047cb85094a12bc047867c8dbf2fac1cd45e393e227ec5ca44bd97022c1c319427f8c8e12f212ac27f1b762ddc5ba8da50d4a09546e18dd68a371b7c2f1403b8dbe00ea279c27f0a350b1634482c485f31a2417c424d84fe09342798e4686031a2418045c58d121712161c27f0585179e13f825481b709fc06d452784fe093429344a984fe093425441bf849a09fc0df447b849a09fc2798e4085fb09fc12682fc85eb09fc12682f485db09fc12682ec847709fc126823a887309fc12684391c350b96172847a85d30b94174432785ca0c9a284c5090bcd179628485e486471b7c19143258dbe3d5419247318a123e02397c5091f051cb6325864d03ad1cae4fd8576859723341658b808e53075415582e10781137626e8b7c8e4f2e040eb871d117a108a392c51f1bf2380a391c83d10720782390cb790f7a20940e2471f96e610cc09a82a50162016c0ea42e785ce2e122c7c58f1872163238ec97f1302075a38dc507031209b238ccb7301b204d238bc3db07c62e4a38acb890fae2ca42b447138fae2dea388cb81081e1052387cd430d663502385ccff1a021922121cb811e2a0e4c121470996f6)))) (q (q (ReplayFast.packedGroup 6 0x7d408a48af915e2dca3b3c52d1c2109be1378766908710bc4214335885e0cd246dc29b025d22b67088e2f069222b411845df858a177c139ce251c4e08c4139826f0a4923660c7855e8fab08443ea48d7863e3e8a15bc04b056d22b6349844282cb059433847939b4a2dd45bb8dbb0d4a22b2370c88f0f261b82469cee71161234646880d90f35234632a80e104ad233e29c87d308421fe21e0c42f0781233679a8f3707bb0f741f28b9291930d9408d85a6918f0d9408d83ca82bb05740ac48c39c920bba460cfab0db63eb245dc7bd10d2164a45ccdd7110120ee155883a916f3e1c7928f2d0bc2174c5c18f190c023ca41918f8705ea1e0c7d58fad0d521c1426581d10e610f9e05583e7078522d61918f3b0f0600ec38248b38836373a458cefb111d22be14d82b0915b143c22148ab9e6a3cdc2aa83e507ba08b21e0c0b1078122a626a8fac914f110c702467d88861462242c35d0909186679a8f370d4619f2298c6190a6119f64f5867c914b146442748a39df6223c78c47af96021eba450c86910611e9e6e68dcf045607cc3d348659c0a219244fc00509c52196707867f1c322192242c3cb078e0b5c242489d9c8a0b32320c3cb0ff2190244dcd1516e634ac387852691333cb42f086010ba6225e19185e90f063e8c7d98895864e0ba20aac155172501ae025806a85bb0b7415a48938a4e213a26bc0e5016204ba26ac4d509ae0772435c5bb125505d64658b0102e91a167d5886b1f59019678d8f2900ca1a1479d47d58506079a06bc0ab0f3d00fe02c80d7007d1ede14682a48f23075c310c6210bf10b3e44584dd185e0b3a372c5f10be519d65c48b070f6d140e5bc8b130a05187671288291c4d05e65bc88750c3a05e40f0448396fa1f5c3c84467890e120c23386e48c471f54311416582ca19d2448c7c316f1064e5bc8611032504e63088b130271188e31187b28cbb184432e4767905207722aac6a303ba0f8679a83e11e6d11962aa846483a33cd479b86a30ece07423d7c8cb08451e9e3d387af03c114c6088810f08c614c4604855490b738947174697885e1a5a42ac1f303c11f9e5838b78809b27d4393400d801a013236ec1630cdd1a161c98f128a2f2094411868512be078201cc5170071019e025806685eb216c36e42a38fce216c15140ed90aa03b417a470590b61c1235cc85b0d711bfe42a80ed0dfd17ce3f385f2849b03b442a824c8baf1f9c2eb412b8fce04aa293c0ed10aa149a254c0ed10aa12a20dfc0ed037d11ee076885508f50bf6076885505f908ee076823a88872154221443990aa03b421c400b90aa002c6fa8e0c801f216c007403990b600e2447c7e71e19220e42a8df0910321546f6487d8fce3c3a43dc9f50b8619c232ec9f50cb921e63968498809b013401948778c8e118c33d466b904619aa436c64901d6164a020c04110211b960be855e81530a2c0a380a885d3216c17486e490d71b6c0f980ca90cb38c46fd851890c7152c3b947038a76151c3e945738ae60b3203acb8916061eda017c02f00ea109a23bc08900ee1c0a23ac07504190e7623a84770739217e2a0854b0e262e2242ecedd0f263b7a42dcb851fee15347fc462f9c3e147a227c359089e2dfc282831305c610ac19d419596f2254c4ac83590c1a065433c4277852609dc2c9421b8c5e086c08d46798cea300c33c4859816e02ac2984829905209cc5bd41958abe06542d048579702231424d48559bc608dc6f2472596f6384470e872490a710bc5b948518f063e8a427c5df05892136712826f1c4d13f61398df91c4e380c27e484b97d6100a422c4311087036420148418ace2e1a385c71d17010bb617680ed99fe340438580ed16e51f367028e19069108de11b87cd16f920fe38d8eea89372e044fa8611093520ee0ea80b3078120e63e387c903ad0bb6176823b0e1e34b241bc8ff120619c209bcb730a9602d41e18b7305ce0b6c171833f026e0cb233ec3e113ca19f209bc04b026d1aae2a586aa8e6f0b8c2a58736906b0f5405585a690672df4434855090632df43e58550905f02d440e482d859a38bc722409981320772415c3691031207e01d8f8c903b20741e04329816a3b741948737103b2fbc1e1455b8ab615a240dc243007520661ae83d1078e205e05581dc90272e0430888128d130f5c4d642cd8d120b32162c68905890bbe34482ee8b5f1a242d742858d120a1240acb73085e0d9405a85a704b60d72409cb81160e108a2adcc310ab519f633e81dc85a70d9c16982b48beb2de430885f4902303a402c80328e1b1c3421b42a38d1238242908e1d050a10ec1514803970e1124400c4f109cd12c60c684b08ff30f2c04183c08feb15042a6856a837b0a8427881bd0fa316fc5ba457597122c1c4bd8574840b3bb410246dd9e323cbc2f085d30bd20b9400786dd0072145c1938fb31f461e0c1918f3f0c0214ac792443b9c66147c296843a8db70e9436d81dc88bb11745c347238e462de23dccdcd0f72373a3b6cef312ce3bd21a4ce311bf2146205ec6db017904567798ef5022a0d222bec59b180a15f20bec17d16f1182e5bc860b0fa2157a05ec3a50ed901be03780bc8dab2e1436a85050fe7024425746d58daa2e1220bca31082d1dce5c2818d0ee509265bf833b175a09223f8c861110215823e7c7cf0fa2075a3f7cef3089e) (q (ReplayFast.packedGroup 6 0x1cd41a2834b102e1e7a1a3c567171225fc4c08637170a2dcc218805f12ca242c286895f0ac6159420482e3129217ec19e83470e3123a6301855680532dcc02f802911d20a92499c293126525965c18b790ace2e243e587aa92c715b422f495f86f621124aec3b90aad0b761ba82dc90e304ac2ec4147828e2e4a29ec53d0e6915de4388576925f18dc49749578536150a4a8c7b50b0d0a5e58382968f4327d43d045038c22140a4a7c449170925362a582e30961252e4fa85bf0451250e43789428a6f1e342c882930caa14da4a4cb7300be10ac2868b850d6e0b8c19e886f0ade09f43c682930a6f16ac29b82a4928f2e0c55486ed14620e62011cb2900460a6c5bd47bf97121f5c3df4945970a063426449438e5a164210ec21d03b92506149828f100115de4f98576927f131c2608b92927b152420147c197121f2c3e0421984322e4a12eced1040a3bb444185c71e5a175c2f0825c927706cc40149398c9e100a2bbcb4315fa15da400c86f0c8e0eda3e3c29b06dd1eb60d988008f231f1c3d6432f865e1e4248ac1c7122924de15084e6926b024404e8762926706443c0826c925f1bb42bd492584e2248e34588b8924321fc2b0491f9f760c9a48ec183099108360c1820c8f3b1e747d548a99e363e1c0328f2900763d0419182f91151246e43388390b2109c628888b904e2220248ccf13122f22c41e242c9910e0b22122cb85030612e4122430b96e6071c0e081d50a920c2a48ac1c103a91f6602f84310fb2256c19e49118f96219c48748f79bf2380c47b8b788e732dcc06c8b73053602d42178738921f164460c85608a37056c0c7871c84fb09f428d4317862e2de2486ce2f05dd242e2b88b86899f350c6a08151099d242611d8d2d0c69133e0a584cf02a5240e31c823e85070a0c5c38507170923b638d88ec91eb042c37a88f491fb2dcc14a84d691e7193447944df85da137a232cb73110e1192448c4090842212a23cc479170d126e622849a90af3bfc2eb47a991361a7a372c76d11611a7e427852d16f1149e76982051dce175c34f88988a2f2de429385168d3f147445845178a5a213a26fc51111710c3e465892885bb0c3c16e44d996fe3b7428e86e485070a0c2b38b8689a3257428b441f800a19aa141cb77083e2e24141898112fe18e45bd87d7110a2e1c2b785710f1911fe4c0871d0c061ea220fcb7d0ade2e1a1e2cf8711063cb42ee85d309a10e3e4f2885686872dfc76f834311a50a0e1c78b7b05060f145c48b2911221a7c2ac43c58ae22e1a1c7cb870506137c26c83c516f62e243eb841f0fce15bc2b88b850ab214145bf847f0a9a2ddc4428b79071d11fe5bb8b7910650e3e3f3878d13ea21a430887e50c9619343a2846708fe1c9c248838e883f2dec5c3828317120f14580856f0ae2179420f481386ca103c2d2c42f01b2212a20fca2f14622dec3eb8b7716f20f2e3968832878b2e1c2b78b7c85af383c16b8b7a85ff0b6c17f438f86ca0e3c1e585a5083e0f12007c9f510250026007800891e323c45be476791fa2de21cac39508fd054e0a98d428b9f15cc3b3824c838b21a40e2423f8b9e08fa47fc75f1dd5237646e87ee91fb184443481a089fb3b7c5bf8ed309fa3b9c764834311610c5e3088869062d23de28a82cc91eb1ef433587f686ff0dfc1c583c690b71d3c2af44238c12108a1a4c34910b519fe33f889c91e727d42da877082732de43e38869027123c611d8d2d04ff21a413f48ef8476143a476ceeb114b3bfc441488f8da635021e1c8b1111e1db42f88231109d0b5e5bc8df90a5a2292141c567170d079e76484fc818f031c16b83c281270a0c04988ab03cd226645d889891d73cbc79f48b380a61182456c0b50f3d08be6e6822f1b9d13f617b88b1111e147476f85f0869338445bd88ad09fa0d22311c64b0c4522564598dcc817b3eac05e8fac89a33c64268487d863e1c147d183f91f6617bc44a45af8dea161a298c53116e50c062d78300850b0a1418045c58b5e1712179c2850b89003e00782f28baf21f42eb48bb90fa3c7a441c87d1e390b0e161888281b7036c44142ef9c960bba440cdd911010a8e2a68b84839f002c1514179839e05e245ac8bb16f91ebe3d78b8089af135c5b942cf859e2df20bac1751701218e4318b84806b13dc15084f1006a08a20dec4ef037919761ea854b06ca10ac05682e3079918d64758b7c889719745c042778caa09da169c2b905a50b0622582c0872f0e5c5c2461591f618d21b3c61516ed0c1e1b3830680d3012c034406580ca090a454c7830e090b1647682c48f6f0a2c397471996e61cd43db8b9285a32dcc39a8718856b0b4415a430b815e04ba020c30b008111ee23d82c489a33cfc79488b483630a6c5b9404183620102267c4d1099e077244bc2930f1909964548faa84bb174c79f889681030974040826491c738bc2b940a981522dca166c8e30f99093612682cc8887110c28a48ed9bf211ea0a2c145023d07ae0f58ba703d1095612a88808b5b16b4440488f9dfa223a475c647110e22ea474c2930ac1239e19f879e91cb22143c648e38ece38ba470c3650816100a312c2db0b49107e05b841e876316941e58625075e0ec227ec443000a13f4115461f9a8605446a045f98c3e17e20aac8c512a624ba0a9cd4102a605523d9c7b303ad237e5838b8891bb) (ReplayFast.packedGroup 6 0x3b9c79b8f130256245a021c97b06f6242c5c38fbb0ace3f945c28f9b03ee15bc71d82e1113a0c3c6d285e701b62dd4352898112fe03f431c8dbb1b8622e47048e051c3e147c461875f1dd6002c29083010b8e11fc2178b73110e0ebc0d98b830a0e2fac62381a312f6242c3eb8b85188e1fd45c3856d06f63eec2b38fe51f3607dc2b78e3b05c222741878da50bce036c5ba86a5130225fc07e86391b76370c45c8e091c0a387c28f88c30ebe3bac00585210602171c23f842f16e6221c44881b31f0e2e0c2b285631e8e3c9426d817d0092010c764851d1da23bfc77385d7116222641d885c90d0905f64438b751c763d1c4bd8f2512fe311c3eb86e90c76149c0f58b7902fa0a0438c86be82fb07940be880716f218441a341eb9c760b5a0d1c6fd0a6a0a841f288cb0af2063c28d81a30e3a1f6c2e6811d02e21ad204bcb7f08560b8c01482a90fd60cec5ba805716e634ac49d81b30476025c5c38b7f005236942f380db00162dd43528b8508560b8c3f58d2b0476144445c8e090a422dcc44381b30a0e24ec154805700963e6c71d8fbb0caa234423286390dfa14d42a787931d920a8470788651c0a0bcc70e889d0a3e3b44461871b1dd6171c10285d703d60b5c27e41eb9706232c7c38f251176226445b88c10d0a3c4c1ea8997079209d442c409790961b7c2088f131d9207ac22e84db0ada1fd436187f90186077429c809683d736942f380db00162dd43528511117238242908e3b05e62e0c5bf8057170a25ec1718f9b1e8e2604623854f1c1e387421d88c30e36097444e87cd0f260fc40fe86030fea129204bc18303d6025c253425d9dd6171c0958f8717063c9476886e71dce220c45b88b11dea25dc30c868504b9119622d84590c9d11065b9878f08ca21cc50384408e331bbc3ed46bf8d7e133440382d68dd31f545ba43b19f0e3c9445d8899116e3eac4608f13091a0f541d8447f9e8e212c36f84111e263b24095851d1da23bfc7738883116222da170c30f130225fc07e8639170e15bc4858b750d4a36942f38dbb1b8622e447b879312122de20e7cb8505c2116443140fd92f62e1c1bd8891061e36942f380db00162dd435281f71f362e142b78e3b0ace3f947dd890b1e8e25fc4c087d701fa2e1c2b7890b0fae221c3c640fd96e634b421785c104761b7c76485111e26147445c8e090a420bcc2ea812b039e15bc71d8da50bce036c5ba86a50476144445c81b31f0e2e0c28385671fca15942b18a310ada03f45bc41cf8e3a1b8c0e78e051c3e147c461871b1dd63bfc44188b711623b9c76888f71139073e11d8793120503f607e8f4712f63c9421b847f0322203c3b18e0f0422083c455863b039d0f961508398861f07dc5c3856f121625fc4c087d70c6e23441f28b8306f6170416c89fd061d0f965b9891116f10c3e4658aa9128e08a42db871c83ef2e1c5c285070ade38ec2b38fe50aca2fac2b1890b12fe260449d8b751b4618dc0fb891116f107de4bd8b8706f61f5c4bf89810c6e234444885e701b62e1428384490d6e0fe47cd8fbb1e8e3c945b98d2d085e170416c823b0dbe035c76489fd04e23c4c1a2851d07ee06440c68e0f03ee26041b18aa90e3a1b8c2db830e83ef3e240e78f351e6e0f842aa83e5067e014c38c811f09d207dc29a467785c21aaa2e7c63911c917061bd80d908220b622cfcfb304470c9c111456d8ae2159c23e42a796ea1cec15345538b7e2aa43b7454d8f92154a26ccb770412030429c419383261c72086c10d0b7621da23dc4a90b9d035e5b9813d01ad0ce6708847a815f2dcc05788da83d707ac5ba433383aa184c40842e98a0e0dca115cec909b1088e48582e8843b2dfc1998be9067102de6e68dcf04562dd429f8b7704460872050c0b70d2a04ba048c0a10122097a29bc86916f1107e109805708990d1e5bc8b030b3d0d165b984610cee014c146814d05490b66217884a848b3e6c43e8b8480530c4c4b2894f00522e142b38b8916f21f2c43389651216143432c824516f200a42b38b8912160b64433896285b3153c5bd424596e6017c30d8433068a1f042a6824501b22dcc5c285ab054a04fc19f846105b212ba1a2c97f0ade26043b440338c6e2442014cb7910ce00cc308830d0c8e2dcc218805f0caa2e142b38b8916f21f2c43389651216143445786b705c62dec19e83450caa191c5b9805f121625942b38b79086222bc5bd864d0c962e243e5886712fe1c7431b86eb0052252415986cf083d0d163e0854d0ada1eb409988170ec214da186c9f50b7e19ba019c0330a9e2dea019c655170a159c5c48b790f96219c4b2890b0a1a0d1432a8b850ace2e245bc8b0710ce2594485850d0ca23064019897f0ade18dc37440338cea1f043df854d0ada091432d82e31222062425781bb0e7e18dc0d5805d126e0c34171842b05520cf44ad86e30cc224c42e089f7006624a21a2cb73068e017c21887c10a9a091409982e3067e0cf42fd8029068a1d8202ec42b00ae0174155864092530aac20148e997122c04474429996f6063414c463f911618fa40bc64b10de2e142b38b890fae2dcc02f89651216143415084ef0b7e27d4204847d0a9a091409982a905c60df419e86370a6d10264fa85bf102e22f420448178c9621bc31b872d033215ea204c1b712510d165b9843100be13a427685650e32))) (q (ReplayFast.packedGroup 6 0x2dca255cb730536123224bcb850a9604ca249c7f116f9123e16d8185067d0cc619d8045066112365b980b50e5d122e0fa8450891325745c4409984120f1404c447f96fa18dc48d43cb96fa1f2c1e54459970a12bc5e984aa811725642c54085881a10143e9407d810a01f412f40838116020c12f426b9e6e1a8c135444d83662dd2220c7cb160615aa21cc7770edd0b7e5bc8b0305bd057636381e082b3015c1ad415782b205740ab8460883f2dd437584ac87fb2dcc218805f0b550fb6601892c87c71bb40c88553042e1d8a1e4c43112790f1e16583a2878b0824018826c876324cc1d2cbd504050e8632a8402869b0f541d04347881e2112187c30f171101ce03985ac861f1efc62687148497092c24443038dee2c0c2c142e19e5e17842e985e905ca002401c83271f663e8c3c1832307263cfa14ac293052a0a6c5be87130f190b5e5be864710650b360dc874916f90aa63f984a485030eb479a427586de0824018836c84bb2e1417186d4840b2df43e585fe83fb05f444e41f7970a0774230891c83e31d945bc41a383462de20f5cb770366141c1e884f903c72ddc29c81dd03061d8a0e8c6f707d906c628683030df9068e3e588670a1504760d9863d16ed03f615084e681932df4430887f0b25030e5bb81b30a1a107a055c5070df9029e5bc8b130c16180a04bcb770a1a017c4ab407389e62ddc6dd8dc31249017670187251c3e10ea021c01d002a02ac1ae83c6806b2dcc05585a7011204c2016cb87005a3b740148b7503662e144bd82e308563b7c2838beb0ade242c1bd897f1302311c3eb85cf006a117426d856d0fea1b0c3fc804316ea06cc283873303a2017c3f140438086030c19e805f16e618d45bc4035970e2e14283893b170606cc4bd82e308560dec4c08c47006a14d415088cb0b6a1c7430181ef0fea0f942bc87f9014e1b540c783a50a7201743c6829307f9010e5ba853903ba015c19e80730e9e0c5a016cb870ade242c4bf89810fae07ac5c38beb170a141c49d8b8302722e147cd8b870a0e010c68a890b0ade2fac2b38fe5012e24ec35281b30ac6159407e81b10fae26044bf85cf1706068c623871d0e5a078c08e803509b6116c22c81d503a20324109802d0e9e0c5a0f5cb750c6e17d44a141e59b9a02dc0f885aa83a306cc28381cb052622d45bc40c98fae311c22e87f5130225fc2e780c916e618d45bc40c988b2116c0d9850712f60dec217854905b202c41e085a7019202fc24b81dd0ec60f8c3e94035970e06cc29a89f5006906c617684f301b61f5c4c0897f12162e1c2b785cf1b76370c45c8e091706068c3c98e051c3e147c00585211c76230c1808fbb0f1a0a4c44381cb16e613e40d8897b0aaa10bc7c38b830ade38ec2b38fe51e8e3c941bd8c47146215b43fa880d0ffa202440c8e0f10ca389c2c28f13113a37ec3af85191dd6171c427812b1da6149c77382050d0a1b941e241b18e5a16444348b78834715bc485897f13021f5c31b89430f1a0d8c51888090ad903f65c3850712762e0c0d987d7130225fc2e780971a2a06c4149893306b6084c07e8637034506c65c3850703661f5c4c0897f0b9e1ccc68a82ed09e6036c00586a51b76370c45c8e090a4224ec7c38b83012e38ec7dd8f4712f63c943c686371b4a1e4c7028e1f0a3e230c18081b1113a1d7c77585c701fa000c1098207084e113470781e51c760bb427980db0d4a370c45c8e091c0a387c28f88c30ebe3bac00585210602171c6d28f8717063d1c792842f051a074431a8b7883a334b430f85171da6149c77382051f561aa424e863b0bae124c24a81d1118e0d3448c41e596e61ea432385270a621c020d1c417128503f607e8d2d0c6a2de207ec2ed09e6036c35287d7130225fc2e78dbb1b8622e470487931c0a387c28f800b0a4238ec4618301170e06cc7a3837b12f6068c07e81e516e61f1c16b41e58c6a2de20d8c6a505da13cc6dd8dc311721e4c47b41a385da1e4c6d286a509e636ec6e188b9036622740be88650e1e06c41b7417d85da13cc6e188b91c0a10e41668b7881fb2e1c28381b30e66155449d8f8717063eec792875f1da63bac2e385271dce08147d58fad0d0a175c26383a50eda176445888bb1e5a22a42f985f11d921bf4247848b091a233c103409796fe10ac17187eb16e618d45bc4043970e2e1428385671fca2fac2b78fbb12163d1c4bd837b12fe260462387d7012e2e1c5c285070ade38ec2b38fe517d63eec4858f4712f63c944bf89810fae07dc1878b751b4a1a942f380db0016010c32a88d101b218e45b98d2b1b76117c11d8dc30f2622e47028e091c3e147c29088c3060223dc44e875f1dd611942e386fd1d92147477f85d71da2234c06c86551f0e2e0c7cd88991f563eb4354879d153a2a6c2204043861e36942f380db00162dd435281f71f362e145c3856f1c76159c7f28fbb121625ec1bd897f130203f431c8dbb1b8622e4704852105c222740218793047624246958dfb085e17047018ec91c3e147c28e82f3118617543af8eeb08fd010e5c3856f1c760b8444e830f1b4a179c06d800b16ea1a944c0897f01fa18e46dd8dc31172382429081b303ee2e0c5c285070ace3f945f58fbb12163d1c4bd8f251c0a387c28f88c306021d7c77585c70086117430186fd0a6a047476480350a3a3b444c689971dfe) (q (ReplayFast.packedGroup 6 0x2e123d4ce0f16f6002c29985210a5a37ec70345818b022dd2226c02908991e7e2b38b868dff2de428d861110d22362254cb790c2207c219cc4a906711b7676e8ee716fe1bfc1a18ec88d3f15bc485878c8afb15f45ba40af96e610c405743b182c21b720c8cb77052606441d843398d3e0ce2057cb7300be02ba292c14b0c3e14942714229854213c43e88228851f0a4c14786168f172df431c827e874b2ddc289818d05a20a6c02f83a48dc310ac36f431b89e206cc29a42d596fe147476e8ec90e363bac77f85d71e4a3b4477388b11216226215dc44906360aec16a41738b7e05ca1a1c3430dc222c23a9c79b16f51d262b38b88839b141c3d640b98e9214d2022c04500ee02e2038c07103990b465bb805f0a260b4225ecb8112f612f237dcb89130a0c3a2c0c78b0b0100760d98021003a005c28381e28deb0c6c18345b796ea03fc07c8aa90b6e1bea35ecb73085e04d2327c1130e45165e22e84490b2d128e5bc88750945172e5c4897b0f8109b61d2826c846b08d438b45c78f061ea22c6cb810fce16322c3cb771b7214fc13444b982520fb2119cb73096e12e419f842f023e08cc459425397061124129418183022dda294c641095d122e245826a8a1f13bc5c344478b8e172c42e8eea887b1504415439f90461bd43e68586849f091c127812e86db0bb4287436190d218445898320860b041408f42fb90460c1417d434986b20bee43586bc85a32ddc0c6875282e305c4294427786922272134cdc31171046e5c0811b073d07061e2836d0411055e3a78b7916260c5a070cb7302821e7a06fc73b0e92200c5ba40dd8ade2e1a036c28b05a101a65bc87f301c22df4434806901c22df432a8b770f9615c42a8406981b203845be865516e603745c28507039e063448a87f316f21f2c3fc8867087a09dc0708b7d16f22e142248b77039e037c3f987cb0caa193c0e080d916e62efc0568015031a152c26484ff0a9e125c28388670a6a13bc276890b07fe1594383862902ae09a40418069088e01b417d836084ef1b041e2857104ed1fe606e81cf170a1124283891516ea13c429a443d96fa222c21e47f38ace2e221e1c2f707851fc670e8e328fd70cc432047cd952a2a645ca47b596fe3b7428e88d287871f341e1476d8f721db233dc6110cf507165bc87cb03891e464398b430e551c6623187188417217c3fa41818302083c105455f90de2de441c86f70c0e157a38cc869095913162628b748cf321a438c457f96ee017c5bb81890a2609b2266cb750b7e15fa15ccb790f96133215ac2b90569150e10b87b516e9099e6d181df1b49026604c8266846321342928230895b183433c418796ea18dc55486f7095905b60b681e080d32ddc0c38543078a01a2394cb7b00c21ca239ac14b0d5e227c05b421f843e2e4a2bdc6070ce105665bb821302b115ce5ba873f083d13162df857a849b03b46fc851905da09c447b8b790ae6093430e8231000a02da25fc79116f10916554855c834b0c8c01d8325048905060a084bf098a1cd20cfc19f034a1fda20dc1d70dc608fa1a6cdcf1b9a3894713861d107a106a178cb8101360d320b8cc3b125505ae0b882f102d607823eac6f70df51f3642e88b08f9302ac5c246ff91621bfc77a47c79bf22de470c85151c221e4e484879284bf187412f403380662df23d6c4490a691ea67d185eb0b3d1e2e614857e84eb2ddc5c2818d0a0e073c056891504e91ca62a5872880b32ddc0e380590c4112ce5c284fb09661162164cb7314160b223b7cb870edd1dde32c88750c223054186476f8ade2df43e588670dee2c0c30887ec81472dd42df80a284bf14b41188b7b000621340ee4037806e2dfa105cb7704122ebc105407f80fe021c12f476d8d5e215405b445188a2000c1354769885e2382233cb79160e18442d042c797060b1c25b846683ef07dc5c447658c0601d23a5cb8912fe23a218ecb8912f623a2006c31d00191cce5b980b10e5d07de3018b030af104ce5c284490a0e1adc5b9813303ee0cfc029811e83a32aa40e847218c9a192c3014425884a1014425471996f21834390471396fe10cc17187ea8d832e1422486c086070c0c5bc41d183a22e0a37fc8b10786258477946fd80760e4c79d46fb96ea18dc2bd46e78f9621a431446e580522dd200ccb8309e2006236ac6070cf11b0e5bb85070df50fb61f689308d7f1954323885310951ad63238853074118fe5c4871d0ce9062e5c282e3031503b637f80ed16e918f62a885910b262ddc149805f04da06ec0da8b7485870b0c6e680db0bce36946d18bd91b9d0d865bf895b06c111ee5bb8b75036a1d2a17ec47b16f10936126817d85fa05f2199c915066507f617e81fc8b9f173c5be410d821604320b6c16d16e910262048b748c47250c5be402380462dda190c11311e9092e190824a86070c0c5c143e589e20f92055c0ab170d18863e38b768c170c4c5c342d986f60b622f9c513129917c6283893a8bc324445be45858c8e18fa164c2c916e5160e4008b7c847f1d1c11f427f84fe2df2007c00f170115e65c4856b1892155a2bbc78b16f506c60d88b8681430a4c0504315955e15da01ec315007909f6485827c8adb243c5be455592fa188a298c97d0c4109ae1358f3484e309c42d645278ace2e1a28fc01b002a02da28dcb7d0f9621a448744fd915a) (ReplayFast.packedGroup 6 0x245415582bb03ba0cfc0a8830c883f0df420f872c8427159c5c3404180960a4c5b9842f09ae2e1c184821316ea01045c28b870f7602aa109c6d50d76242c5c38b730f0e0a4c434804b0be213142a085910e0621a4025829316e615045c385910f0e10bc26b821317091c0e5c18b030e06040c07c4703861218dc000855b17021da42a4836717091b564208b888d7715bc5c345fb8bd217ea2a0cb8706122dcc21784d70caa23845c08b85057e2e0c3b742bf970e13bc0e682bf122913162b38b86868337e433e421389de112428382130ec10c165ba86f70989058e2a081ea82c3058c0b0859c84270d9c1a0420f97aa0a4c1b7875301f7083c10987031031034e07d8304815b2dec056882900fe034a126cd2d0e9637e47018e1916f22dcc12688e30c3e09ca259c8f909651a5e24f8609137226b2287ca2f17062e1c5c2850f059a07322ffc7cb1bf2380c16b82550f5501c63fc80711b8636946dd888b0bfd19ee6dc8b77053e06fc3d446798f3e11f2228c4511f191896477888b1a5917ee3c282228b8f386417e42f59f36145417a8f2d0726171a2ebcf2d0b8f176c79f85d30646171a2dcce3b16ee2dd43528255114e1f1c17e4297852e2e02131c293110a098a280c765171108d65c285070d8104ce2ac82a3026508be6e68dcf045e08d405b431196fe1414188435b90d21b52042c405081a02145c9850106b5168e3dc8dfb00b900de5bf8313006d1676434867a8b3319e45bc4245848a2e0a2c5c6c90c1a19ba2c3c69716e515de5b9842f11cd0a9e5ba8867054d146e5bc87cb095111160b984448a33222445a44bd847619f40a588948963141c25844b3917e1662166c1bb03922dd41668b76886727d43d744238b3a15dc0c885a287b73eac54d8fac822b04543ca43cd96fe0c4c389434b9712260c38a42dd90ae052428c411d8c8e18b45bb888b0b0a04745ba42cf8166161c6d242b185c6152c219882e853f36e438d4167914a175c0a4c85d1dcd04c65b980b504b5016e5b9805b056101de5c08981084501560f086bb0b72059c367858a802315bc5c282e30892189400884610a0a17ec259805516fa0524323405596e610cc02a80b506260cf403b834b02620a2c14f87bc82932e14282831316fa152c32d8b7701be15c41678b78802302b45c2854b0a0a0b8c22485fb031612cc215865d170200442b38b890ae22e142a5865b06262ddc282856f16fa037c28d8b7880232dcc2b2801116e610ac1ed8149079a1e8c15540118f7a02a42a4801105ba1d244fa84bd16f11ef62b18b928f472dcc07487a28f53229c36c81f8898b2dd455484c48e1b1d1438642918202040c3ef862280270a4c14880128f3723f444b84d6816702cc45c88810fd20db217acf1317023e6c17a426d84da2dda17ecdf916f220b417e852d1c2219f23a1c74310b51d463de87508f272dcc218878196e62dfc5bb83fd006d114601d84511e751cf645c868b0e951a1e5b9829b0e7918965c2850508b10f7e554868687b314e4312853907b20f7c3e946e596ee086c3b141b1970e06c4372431185c610cc188463d8c7a1e6c2c9446985da1c92188cb7f062211a40ea40a390ea028a157c05f055d1346268866a86bb2ddc104835b0306014c1ae477b9c32243232dc65b17091d7e3e58567121607da026c04d17011d2e03888b911021fa4477471b8ff2370c44085871b4a23ba24dc49b1701137e5ba8da30a7e137a24dc8cb1626126c22546ff84ea0bb429087b910011a5613a82ed0a421c94400464f8dfe2df217dc82505f5175e78088828abf3c0445d45199e02175a28aceff1175111e3af84468a231d7c77644f38e36111a177ce3105dd0bf6718889c85870b0c704400b8586002a06dc0db1c0d0bb606d8e0884eb036c00540ed81da145211dc0ed0a3107e60768e0481670bb4288408d85da13ca038c23b0a21019e0598274805707e4015808d00e2019a07cc0f90abd05f60be82fc8be31ea45be45038a062de2114c4ef04510c6e18d8b86839b07345c3444188822e222d6cb0f0ef507460e88b828ab7040c3a543558ab62e2200ec01d16ed0036074800c850b17c45c3423f91f608fa138c10b0c9d01ce3c08e3b04e236ec16187c904e21e0471d8dbb058601cc138878112160dac3c985ad170e17840dd87cb16ee191c30b869506aa00cc2b385a9170613bc0e68b8480e734b411d80730fce382414288c31bf201723e4cd2b047601cc3f38e09050a230c6fc805c8f5319343b5479384e22e1c208878106f638ec6dd82c30b4a34ac11d80730fce382414288c31bf201723c0c56f170d16b65c3856f16f912665ba88670fa910ee71d8dbb05862dec70787a912120a14039843a86d736ec16182550fce38ec14288c30ffa1e4c3f8427f930a1262138cb87121620345be85ad0e761f2c13f8b7301b20c2447884f301b638ec2ff87510eae1fcc326828511861ff413885871b461e043e4836b0ace18fc3b48b808b5b20345be87cb1c7636942f380db001637e47038521050a230c02e85ad047634b448582d6901b15bc5c347c988ba1f22400c8c3050910ee21d88c28ffb382439247f9847613ca3f8ce091c0a18ba32dc18d0cb51ee65bd8e0f0a5a1fc2118c61d0a3e1ee411847f3801614846fc8e068fcf002c70485208fa30e0438a443b9c12387421d47ad8f76))))) (q (q (q (ReplayFast.packedGroup 6 0x90c17e82fa805f2dcc0298151005d11ee1b2842f0a0e06342b280b50dca169a222cb85060a2dd20c0c3650856030c0c08484886f133c0fe441f968a146220bcb870ace2e221b4c5671fc909ce7dd82f4843f20b40df861f06c209ca0b1c369106a058a087c647021e087a1e4cf25079100f6215803d10750f7e23085f2879318040a48f2c878f3c942ee85d91e5a0e4c7898036829314540a4855e86c3350c3678d4086bb1e741ed8b9485eb111c195812b0bad0a1e4618286802b3c947698ee70686157c79685dd1f0e180417c86470c223e6c4348b83002a0bd44fa810d0cae1c0200acf87170600541b0868506b90f0e208884286bb18642fd432b9dba2dfc47f832a850f174c76e883f1e2a3e6c5bf8f2506563b447968ee71e7e069419182430f0622c47d1801506c217bc342859e836b0a6c3f186e683072dcc06c857680ff1acc261807e825b04b440c415988560e6a08fc2870b26164414981b506b902165b9805f06ca10ac28985930c7a16441498183031206d426b81590d22109c40c83c90422151c29d8084805f2dcc029802f023d0dde1bb837b0bc90ef64c085f886873b4c773834287672184490439986ca10bc40c436786461e0c35c8243103d09c671382711c490456010801f02290d86084810b0fdd005e08881130fdd005600a801702290d5e5c0840f04961c440e8434595522e141ef8399097611244a2434182ae3b4219fcb851712156431582a30181074612583c703a10cde5c4898503ed0cae28e88a4860f2e243e586fb03ed038625283b301c10c165c3850708920c6a17fc92301650bf66fc823a800f218443f8821000d0bee42783c285df2c1c4bd89ac85a7159c1078200857716fc2fe84350c6d0ade22182fc852f0b340d983048463370c39e421f82221c62109caa308e5083e3e58b8881a7384406941c7816638445bd8145038d0806485856f0b25057e453815e806b2e1c01a87cb0ace2e220e3ce1902ad02be5b98549015e07520c7c86916862bfc395416d93e225544954167970225ec14b416196fe0c4c3c9415f9c2238641a082ee82af20b411882fc806f3b4401b4145914e1cd40fc41258b9a0cba075cf351e6e122c1f983eb043d034e45385c681432e142a5865a809f2dcc230814f0689010638e86f8806f14440b3403592161e1c01a888716f62e1c149804b023a0dbc5c2403592162e1c01b81250082034c0258787170605140508293006a012c3c38b87006e049402080d3170605144348b73014203ac2c88293009e159c0c74035970200d42b38b86806b00d45c240cd8b7e15ec23f40a197062dcc217829300961a64050856716f6055c5b985671712012c149842f0d322dec3c381b3023e0d945c2884b0ac6109c066820f04fe1d7a0abcb8112162e245c1849f005a14020a2c1b302be2dcc21782930caa192c42385670f021b8c5c28b89086e141c0c840d3806e01040af82851709010601b8125170e21a45ba85671712055c5c3804b008200dc2b7878710d20a4c5ba85bf1216159c069841d1712009c0278b81028a2dcc1498b87009e2e040a88b8482af2e0c18286f715522c0c39f86d1020603e20a8c3670dea15220a2c15f16e610bc1d487810dbe15ec37140d396ea057c1498b73085e135c5c386550c96211c08f85ab02a22e040698b870ae60a845c2808f0399034e39686e3000224543c0408f8dea245201bc90b006d013e2df8b7313ea19642ce80d9028900de020878716e62e1c14988690096013c5ba816d038e00dc0278b75170e06cc27881cd170900de5c1803701d61644090818f170200d45c2403797122c0c5ba81b300960a4c5b9842f0f0e047c2d5812f006e023c0258b73085e1a645bd85ab023e18444fa816102ae034c36f82d90f5d023e5c08365109610142068b850a0e109c017820f042215e41df83bd0aca1174047403586ca2dcc0748b89036610bc26b86210a0e0d9c3dd8b7b09f2184c2a482d303c600d413f81f6831f04845c48b83160621a430889f502c20adc195874d08f6063c3f641c78ace2e1a0abcb75036621a4308854510f60d84364833703c20a84002853902ad05b65ba8b8705262dcc21786550c9a192c42386990b562dec0b68b75170e06cc27881cd170905b65c1816d0ace2e1a0b6cb890a0207dc301837b09c20a8c4048b85086e07ac385404f970e2fac0208b73085e2e1c3c3804b04262e240e3821300822e1c3c3804b02da10740278b84838f2e0c37b8b03038e2e0c5548b8905261954326864b108e1a643688603082e2dec404856a838f2e1420e8b830f422e041b2886915522c0c39586f716e60a4c310850706ce1c4c2138b7b126621fc4448363038e03ac2a485f10c4e1b44165860707da0d5c26887f6838f1e845c08aa90dee16fc5b9842f023e0ea436f8673088a0bec36987cd12a106f66fc8e02809f16fc1498b73085e135c5c38621050a141c1b38713039a109c1748b7b040213b42b9887f0ade15942f8804f17120c54330871d02ee1f02027cb81060e086c2a481d50b560ea40278229125611840ee82cb12b60bfa0b6c5bf05262dcc21784d7170e21a432a8847023e16ac1d4815117021b7c2c58b85170e0a141838915039a109c17481bd0d3a05b20a8c42f0caa0ea42df8b8710d218440148b7f170a0a14283836708921adc20f8937038e) (ReplayFast.packedGroup 6 0x1c5b98b8700762dec5f5842f01b20e6c5c0807d170e2e145ba81b309e2073203ecb83005a112a032ced10f69018e02585d106dd00ee5c48567170d00c616b8254802b0a4c444812902c1001e00a8b8100621ddc0034031882e00545c08b07170a2dd44fa803100ee232c1828b828063105c00a8b81160e184400387cb11e60134485864e802b242c00a402f97062aa439f87410da100564348015082e1f2c2f880070c8e00bc0818063170e18b45c2845f16f6009430b829306de1b0c018877700762e1c2838b7b0a9615940c686470f9618b41b281cd09da086c20a807d0d8100ee5c18b0301f100be0038015082e2e1c5c287cb0c8e185c149886908be2dec2a585651c76345404680251b76370c17f8469118618b436186951f760d941c98f471e4a1ddc78a8065000e21a420b86470f96164400a80270be22e14182875d0eb200ec01740659b4602141b681cd09de13b4764847b043613cc69586cb0256071c76e85670bb23b4441f8fe50f6a0f2412181a480a713bc0e6403b96061b42015c07d015a071200ac90b16ea00ac5bd80071c7634540468da5016611a44618b85031a152c34a8e11170e06cc352836507261c3c3238507082e1f2c7a388691e4a15440da8dbb039609b41e2818106da04b45bf8edd01a634ac44d851d0baa23fc16288571da61b742ec83c906460c9400a8305170900567c380530f06159c7f28fbb0e0a00ec121801480a72e1c792822b00ca00ec18f8fbb06d21c12017cb85060a2e0a015c007121618d2003c4170f9621a40158b83000e00bc2818b80805f001c20b802b17062c0c5b9842f170e2e1428387cb06ca014c485802e80a72dec2a5818d053602d433b84a307a21c241378053061611d4343408597061bdc5818869155216dc2b986d0805f0d94003802b17062e1c5c28b73079a00bc042864b0d7e01440c340859a2a023400387511b76370c17f82ed005e368c696836d028a18bc13a85211c76230c18084170f9617c45b98365085e2e1441a839300562e0c37b8b031f0e2e1c1e685071e8e21a479286170c3618b420f80c91f7602140f681030c0e1fdc1908827104a1ffc3fd80bd0cfe127c78a8063109603a43d685350542022415e856703aa3f942bf8f9b05e90226303810317061bdc43485bf019a0d6c26685e302d2074c34088370489021620b87cb170e18b45b980070c361d442f88365085e2e1441a802b17062c0c1e6850708fe180c00087f500a2212c07280e90a921eb40c481c080c727f4066405193fa102c47c8220805f001c3a884170f9617c45b98365085e2e1441a802b17062c0c4348b87005e192c35f860313fa102c3fa856703d6140414982bb052900be0d985f106ca10bc41a8b030a0e186c2c8811f03d61d6c2d387f508ba180c29a860703be19c421389fd0246212a003c90b01122e1c5ba81b3082e00ac5c18b03170a2dcc1e6842f0a0e1f2c4348365005e1954326864b0d7e180c4fe840b081a10143fa80fb00c62e1c20b8b850a0e2dcc0158b75036600bc32a864d06ca1afc5c18b030f96192c30187f513fa102c2b38501005a3c542b58fe5085e3eec71d8d15011a09d46d280b305da148476482f30b5a0f3428e83d1106a0e4c7c38f471e4a001c2b28beb06ca2dcc1e8840b081a27f4217883503660f3428382e300be1f6419e86cb07820f4c1c38627010a116c3dd833300a2170c0f1817111f2173a042c2e316e614d412082a9019e062423b828d0e3d001e76e85d50256176404281e30732173c44281f5035e06b434f877d0eea1dfc196835902ee1b14003406396f615940da80b509fa20542d387090122018c1e980a5012a071415c8455172607a432f86ef0a460d4437181708113105c0158b811706112c47981390e39021604680b305da34b45b9861f095607e43dc867f050d00be5b98365085e2e1441a8d15011a369405982ed170e2dd40d986a5082e00ac5c18b031f0e141c3e58f4710d238ec2a88593023e36ec1b582930b4e0db427c816303d602d445381e311823f943fa8b7b0f7219fc22e88c3088e3e6c7dd853509ee0b5418982b5010900ae4858445170a2e1c2248b73085e141c20b87cb005e1954047830909de1da43b08b81052a00a418d82bf039a0de4058879b01ce1ccc2d3802b011208d2047c02f0c96111420b87cb0be221a40a98e3b1d9234540468275170a2e1c22485070636368c05982ed0a420bcc01786550d6e11145b983cd085e34b420b87cb1e8e0d9441a86bf13fa159c7f2815116e610bc28381c9011e0a54058879b0e660abc01586c082a3073415082290ae61cb40d581a90c860e6430f84ab03f22dec3dc8751118616fc0a88f15170e0d9435f840d13fa0e4c224850706363eec3258f9b07f20f342178f25039a11ec150867f0ae61cb4371822112563e244ad82f517d6017c21f41539702184458389f5097e1c9a0a8cb8706ca1afc4fe84490a0e0c6c1e6842f0716169c058808f039a0a842b9837d0e5900be5c38b850a0e112435b844516e60f342178d2d082e1f2c7a38d15011a09d44348e3b1e4a186c31685511f760c6c0e68dbb1b4613bc27484ed06da02cc764814505da1964317852117023c5446185c507260d9441a847b09e62dec707867f025614b476883c7006e3cb479f802f087a07741cc8fe5000a14ec2a381a502a6)) (q (ReplayFast.packedGroup 6 0xd4c14789850c0a08241e28559067e00fc151894508e2027406581dd0aba020c1658365074500b6003856717121f2c2b88b030af22e1422e8091005a033a06ac23f0412076c0ec8118819f0244003856717121f2c2b88b030af22e1422e85630aca2dd443386f70b6e0cdc2ac82a300c62512066cb750f961d7c24c81170ed502c65b98b7f14162e14056895302d60d64149888b03e6152c26c40ad96fe282c2c440a783662e14283853509ea13ac2b2853d019d02966d2874b04aa34b41d5878a81232dec2b8856f0122159c2b8800716f602245c0840f061e0dec2d2409196e618d2017cb7f11f60dc41ac802e81132e2459485ca80ff3b443da8f1880fb1e741ed81ff0c7501d65c487cb03ed00fe5ba85bd0cc500f63aa893503b900ee5bd8e0f0a5a1dea018c3610499001e5c3856f000d00be2d8892c80570b1c0ee4007970e001c01d803f170a141c0c6802b0062242c5f5802f039e116c5c08365081e24e42d28b73007a178439d8465112211245c186f71606139422e85630aca0d5c3f080e30436130414e86c2807b2e04207836508922e0c22e854b094e0eb40e8402f970e00ec2b1890b000e00c45c0840f06ca00fc5c285070a9615940158945007a2e0c12580630bc21cec0dd8b830dee2c0c5c08867031a152c3e58091005e194414781c107aa02b415c406396e60a6c05a80d900c500f601f8b87170a152c4a28beb0ac6242c00380311702103c1b285070aca00ac0c6803b0d6e13fc35380890bc206ec39d8761038211b42358289023500c6015803f170e2e142a5803b160e00c422e844917061bdc1a24031807600ac01e86f7007e2e1c5c2854b00622c1c43385b7014e0d12031c42f028204d201ec02b0076001c01f8b85170e152c4a28b8300d2029425a818d09fe141c58387cb1216158c5f585e103761cfc3a0873b0ec21c74236846b00fa1dcc1b2840f0dbe22441d6829d074e026c0e0403180762c1c015803f170a152c5c3803108ba11245c186f7068900c65c381b3005600a45bf803b10ce00fc5c28507000e00c41828b8480632e0c37b8535005a0f9430a80a68057242c015402d8a962dcc14d80b501b2033c35e402b80761f2c06b82d706d636ec6d285e700761f2c06b803105da2e1c003803f170a2dd401e8f470d4a3e6c71d8f2500c618ac232837b112200ac5c08f150726103c36f85a5085a34ac47788a70c5e230c2dc84571fca11247c3856300ea09ca015cb87000e00ec3e58b8500c618ac1bd84651122115c7f284491f0e0dac01f8b75007a035c0188f47019a36942f38f9b031a152c71d8f250aca158c0168fbb08d2230c03a807f0d4618740158e111c7620b42ff8e1880570bd4789899b07aa21a4015407f970e00fc5c28b75000e00ec3e580630c560dec23288910aca158c03a8e3b1b4a179c06b8031089206cc283802d08d2230c7dd84db17d6033446584571fca3e1c22d836b007a3b745bf851d0baa36ec7a38b030d4a073c7cd818d0a9601fc1ec876280ff34ac47780d305aa012420886e9127202c45c38007007e2e145ba803d1e8e00ec0668b0303663e6c3e58f2505b60a0429c82f500fe1d0a058c4a7047a24fc29c874f0b2d00ae13c802a80ff266c78940759f563eb424e84c70161018e01d803f036a2dd45c38b85036600fc361821504220634283854b0382019c2b289450076001c2b1871700c60dec2d3842107ea1f4c06a80ef05e200b4384406396ea2e1c5c281b3007e1b0c10a85070a961594108818d0382158c003803b0f96033403380e10396035c01e8b7f00c60dbc1e280750b5228c429a87db03b2076c2258365081e04b404d88c9075e0ffc03f811881c3159c5c340d7800e00fc5b980b5170e2e145ba829b01b21af401d854b0f96033c31582d90209033e2b281b30a0e251429a84f5028100f60e7854b05c6153c22d803c819b2e0c5c2830516e902c60d9829d0fa61b0a052cb73053608ca04ac4490a960b6c25b84b081130d9439c407d90ce18444fa810d02f1014e31c84dc807f01f401d803f1702001c029824b16f602242078365170a242c048c6f716061c1c2f08651037600bc1ce81cc80a7242c71d803b16f601f40448b87007e2e04003840f06ca169469587f9170a2e0c1828da30e960bb43dc88c30dfe3e247a38fbb07263c5479287070bc219540dd81bd0dc2014c2b3867f011e3b247f284471e5a3b4409585dd1e7e1ed42e98366811f3b245bf8edd0a3a23b2044cb8716e600fc5c08007081e0d942d2403f80fa2dec01d8b871216159c044803f077a1c1c2f080330ca61cfc287863e807f02245c3803b0ace242c5c285070f96001c5b9803f0b8218ac3e082a3061215942b1842f01b20f0c155818901c20e5a044c03b00fa1dbc4858b7b0c6a01f45c3802916fe14744858b7b0ea210ec76e85d51d9238ec0448da30bce34b43a582ed0f72230c41f8857000e2dcc5c28b8307f211247c4803b062a159c7f288670a0e1f2c7928beb085e036404782a115461d847dd83b30ac2222424085d91e8e1b7c2e98f13114a3cb479f83230f0617ac1118fb31f463e6a047c07d01122e0c5b9842f000e036406b8b870076159c485802916fe2c1c3e585bf13ea17c42b9837d0e5a1c7430d813281132e0c5c384f1036607345c2408583ba0b6c294407d921601f45bd863480fb) (q (ReplayFast.packedGroup 6 0x8345b9864710de07ac5c480290fae221c100402996ee0784106802917022aa40f58b8916f6030c5bd8b850142153c32e818d0a96117410486db060507865b9820d03d607845bc422397121f5c37d85f103ed08865c484b316ee06cc283805f074a2dec3eb890b0df6086c31b872d0f1a24cc1b1421f955216fc5c4890b061e260c0e7c6fb10de073c10dcb890fae1bec229421985a2242c08e41e190de2e2437b83ab0b6e1d7a0c3cb77036621bc39f86ed1282154c10b86c280d301a40c341a396f2068c303818683533e1c01e4123989a156207dc1d303aa174c19188510bda048c07d41339602232c38e860900ee1a243e2411586460c9406bc8d71216035a04ccd1502d6078204acd2d16e6147c0d440819a2a04ca01fcb770a96063404a80810131005e7648d15114a045404680b305da00fc31788c3006e229400b81fc83c337e4701411b823607820f6cd151e6a3cdc351861913d622540f641e39a2a087c15b41338266078c15b421581a61ac20b8c389070e121a086cf9b1f1205c4295810c81db2e147cd83f901d9084e5c0871d0895064e5c08193089508365be856f170d038e45280e284132e141718513094d05965c081670c2227d40b2411b8c220d3c08d41ff909e0d341624133856e14fc1a68da5026504665ba88691702059c30889f511e62c1c186872702d204620c3c4b3030d07e6259823f0e1a0e0443c841a82cf2e044fa816683eb254c1ac8463095907ae2b38b86837306e40f541ed86c207f20f5c2cd0f19046e46282ee800b187c2718005023507a668a816b0cf6229c0f1cd431a82052c364889483bf386413b40a381462dd20edc1791f0d07662fb86fc83ab0e4c47541d38726176a0e8c7990de61cec2a941cf925e1cb20e4c165069d01fe03f8116838f023c01e408b8d5a1724045401590fe00520a7c02f103505367d58fad09420994269814d029d07060e08b86838b036c05841c38fae221434f41c18a0a200a0dec3fb04262e520dac37b12f61cda0a7c14f1725057633783b102b904466dc8b771a2a2dd46d2836d022104566a18d4102961b2446e41118cfa1b640884017822a005c3d341af921604320c4cb0112161a7c0298557130218e2030cb7b016a01840c441ad8c0619e20d4c61f067106964658aa91295044668a81110cf906262a4848c83071f5c18789830df6173a088c68d047612f408884e281cf21bc39d85bf15521e3431183630dda10e206bc0d701cd06062f68f9a82f30fe45c241719f122e0c5c28f9b07f205c20bbc73b110a1a7a0b8c117170105ae04682ce82a32e24594815082c72e24594857482c30b0c3924153907e03b20a8c97b0ab103867cf80091f6a03820a2c67f01d90506789808e807b3c941c9803c82532e24594838106a9038e2ed88b10ba617a478c80a711d6038a01ec5d90079038e004832301c503b67648f2516fe00bc768812905ba0f2406780ec81f7029c07d40479636011a099c063105904b64668227090103ae07580b2815b172405641298a3a1452092c51d10ad048e7cd8b851f663ed47d58fad0d523e7c2658450807b174c01e411f97122c6c2e5411b8a7208340ee41198dd615f208bc393021b176c47580ed85f203b2073c0a701cd03ee070800881d71a2c134400381d6000c07d40e390a2038a034c64b04fd00f634180ec805b2e1c0168b83000e2e141828b7500d22e0401e85310ade242c2b38b8912f600cc45e800e81f3070c0dd856c807b2e1c0168b83170a141c224803d01f1040e76e8b7f0a3a175201ec6b7007903e60348b81170e001c5bd890b0ace0222034c02d17062e1c00380f9170a1124431806907761b7a07dcf351e6e09ac1f983eb043103e64858b8716f603e42b7863481f32e1c4098b7280ff3b2403f40ef819e3ca42e980cd01db17a419180a710a2039e00480e39f660386193803881af0c7c2f540d5863e3e92067cf2d0bb903367968f40819709d429940b184ea1482005c00b0a41029e7f282e480733f9401c4085810a2e1204ec7d11711019e5dd80668137107c5be40918e960512041c433170101c61488b7c80cb1d445be4063807e03b2029c0ff0ab500fe05981f8807b2dcc05a8497030500b60168b86805f3b24032402d800e159c5c487cb0ae22c0c2bc845d0122153c04880070ace2e243e58571160615e45c2818d0a0e28bc518845d0ade2fac5bf802d0b9625ec151835f067e2514173803f0fb604945058531065e107429a805300660a842388b75119602ac322802f0dc607cc01e80b0807f001c2b38b890f9615c4581857908ba024401685cb054625145c285630aca018a016cb7f0122001c2b38b890f9615c45818579170a28bc518845d1f763f942b78beb17023c54016803f01560c1476480831e8e0eac76e8b7f0a3a38ec69587f904ea1f2c038873d05da148417985d502563e1c35287db083a2e140c685071f36001c3af80530dc600cc2e68dbb1b4a0b24477846901a6057c1958ed10f6a3c6417086a901620b9c4314083800e159c5c487cb0ae22c0c2bc8b850a0e11745188a2f0fb6107429a840f012206342b780d90536029c1d58b850f961d7c02980d50136152c26c403f800e159c5c487cb0ae22c0c2bc8b850a0e2fac22e8a31145e00b43ed841d01fa14d45c0840f012206342b78b75019a219c37b824b0e0e) (ReplayFast.packedGroup 6 0x9c22986e302520e040d58b850f7e0ba457f8af9097102765bb803f0a5e2e1201fc20d16f221a45b98647007e221c169405790d22dcc323888705a500fe5bc820d16e6191c434803f11160b4a01fcb73000a2de410681eb1706242c5bd8b890f9621a43238b770c5204745bb8b7b170a141c01f4023800a2e0c0f58b89041a015c01183130386025e5c280758a0a037a011c005170601e448581eb041a00145bc886900ea008c5bb831308622e042b78b8300ae01645ba85bf1712001c594805f0a1a1f2c2f885650ac60054324864b170a1124014804f05260a5430781bb0e7e18dc174809d035606dc496819b070901e65bb83051709013e5c2805f08620ff409782a5009e0b8c1df84ae802b2e243e585f10b7e2ddc003831304fe22d4316802708a602741c08001035606dc5c287bf05d2050c57f8af9125a152400a407580ae07ac5c4820d16f21f2c4348b730c8e221c10040598c8e21a45c487cb110e080202bc00516f62e0c008402397122ddc003844d00be25ec011890b0f81014e1b280b50ade2e240128f470eae081401e864905263eac7d684a10aca158c24686bd084a134c0a384d48053025c5bb821905820164057400d96ee0634224850d062610ac32e83df00ae10fc03c820704060a4c3184005841a07ac5c48005005200345bc8b81160227d44658077000e18444798b770e1a0132009cb890fae242c2b780530b9d00365c281eb1712083401487d7000a2de40038b770e1a03840068edd16fe14747648d15011a004c6d280b305da02c41068075085e00141b2883516f2001c06a862f0b8a17540f58b771b720db4014852d07263c945ba8f151bf2166444a80310256023c2ec86831e8e10bc1b28835017a001c5bb88951f763c947cd8115103600bc15b856f1c7503865c4890b0ade035e02983ca81ab369468a8db906da2ddc0598b7503d2229c696810f1129003603a842f000a0d9441a81eb1712083401487d71a2a02340098da501660bb40588b751e8e3b24189856f056214141718e3b0b460bcc46184f301aa22147dd890b038606e43a2874701be3e1c06b8f1516f204ac581800705ae0f2c6dc8d2d145e3e6c1b681e9041619fc1e08037007a02f44608825001a1eec0cb40d792162e244fa8b0103121c743018559054604ca06ac20d000a2ddc0038b7880eb2dcc014820d0c8e221c5bc886905a5010657d8aa50f2100a6002820d03d62e245bc88690f962c0c0038b7700ea2dfc11f80e1170a0d945bd80d5016a10bc106800516f2001c5bb807516fe08fc0f58b890b4e0f5c0148139008100a67cd8393000a3c9403a8d1500263694059808d08d208345bc80071b720db406a842f06ca20d45bd854b07a202dc0af8f15011e1a0c5bf851d1dba3b2417680b10b8a175441f88570bb23d1c191832510d207ac5c487cb16061aac0148fab1f5a02f424a8a9d0212183413087230b4100a67dd8029000a08345bc800716ee21a4323888b05a500a606b8029029d03865c082130c221bbc3f640d5800a08345bc800716ee2dcc323888b10d20b4a03acb7903d62e245bd807501aa2dec03a800505622e1206acb81089606d45c24075800a08345bc800716ee21a45b9864711160b4a033cf8d01aa06040538f9b01c1001668a808d0026369405982ed01622dd47a3820d03d62e24764890b0ade2fac71d82f300ce1f5c5948075061e2ddc6dd897b1f7627144e089bf136206cc352836d1e2a3cdc453862f118613cc0958b7910d22c0c27083070c6a2e147cd845d0c9a16d45b98d2d0a0e0c1407e878f0b2222d404d83cd1f0e063c0ad8121052614740b6835d000a2e145bb83cd074a0b7c0ca8588800b383c33f8ed10a22038c77382f71dba145c02f814b000a208c2114067970a08340f5806700a22de2033cb7b041a242c0f58b8916ee14bc5b9864716f21f2c58186e70af20a6422e806681872c0c43489f512f618443d88767039102861158f190bee076405040759712242c2b7818280a32e2458187cb121615bc2bc8721106500c64868df9088500a66968e111a2a0db46fc867d16f600c40be4013841a07ac5c4886f00521cec061842f00ea03ec5bf823f034a2e041b2890b0ade2fac0e180e716f6014405a86bf0806004c07280e90e522e1207dc20d005221bc0e88aa90b7e07ac5c480fb170227d44658927121615bc0b9864d01ce10d40ba844f170905ce5c089f5155216fc465892702e6113c5c240fb80ea030c10680290e7607ac5c4836503862dec39b8b8480eb0834014873b03d62e242b7890b00e203ec326807516f103ee106802903d62e242b7890b10de20c45bc40e78772039a061c02903d62e245b9856f004900a61068b770052001c5bc402996ee061c0d981eb1712083407d80c316fe12cc014856f170a141c4858b7710de2e2437d821b0c6e1cb41f18362830f07ac10680c316fe068c5c440fb96ee00a42978b84818700a45bb80fb005215bc10681eb018608845c240c383d608342b780c3171212cc55485bf1216073a07dc3cd1709030e5bb80290a5e2e12014c56f041a21bc0f58b8916e6191c0148b7f0966030c44383b70c6e0eac5bc40c383d62e241068b7300522dfc30a84b301862dec5c48b85030e075c1d58b78818707ac5c4820d03462dfa050c1d503a60c8c19280d702f2242c7c380fa8053)))) (q (q (ReplayFast.packedGroup 6 0x70c0098097170500de014827b000900a65be856f170d00360068b86803b0a6c3f18628802f2e147cd83f9022d00362b3800c802b36946968d151b72044404a85de801b2e14006856f17122df400e8b83062601d40e18b7b002100365c280150ade2de45be801d17062e04002823700522dcc323800c802b15bc5bb850d16f22df44348017003a2e0c1898b89000a08dc5bd8b2900b22dcc218805f121615942b18015003a2e0c03c401596ea16fc00a86490c962e14224804f05260a5430782cd0c6e24dc1a5819b036e06ac1c283ec802f3d1c00e8f8917062e2478a8b8116f2001411b8ec91a2a02341b2842b0ade2df471d8869000e2ddc6dc816b05da02c4179803b1f76242c2b2856310620b5c32486bf16e634b420282b1016a3e6400b803b17022de42b78b7d000e2ddc002823712160b5c5b982b11f3234b47dd8e3b1d923454046816b05da02c41798db9003a2e0c7c48f1502ee14fc7088469118613cc0958df900a6380c02e8036802f36941b6806116ea07a431788c309e604ac0388b8116e60ac47cc80b51a5a3c540028ec904a2091c12780430652096c132883f002e00f2038c03d1c22077c01b406196e610a4054828b029a04d202ece1903c500ee5bc856f16fa001c5bb801d17060c4c5c48b7b038601d45c2401d9e2a2de400282371d9234540468f471bf2036c0e2801d16ee05ac02e8e030b8a00ec485827b1c760b5c4618b7309e604ac5c2805108562e041b28b89121621a4418864b0c9a180c22082a3008638ec1898f1505622dec33f8f9b0386166401b80751f7602f40d4403b8ade2df200ecb8916f22c0c00282370076001c485827b0ac615e422e8b85003a153c5bd403b8ade2df200ecb7900c21a9471d80071f762e244348297008214347a38f151702001411b8ec91a2a02341828f87121601442b283070c6a088c6dd8f9b01fe19345b98d2d1b4a0dac052836d01360b4c3c7805f074a007417688a7052606442138e0f0b4600ec33f8211042e13cc01b8ed100fa04ac08b8f1903ce145c6a18d410a4a1b4c1cf406180c2001a033cb01056206d403b88e880c3087c5ba403f971227d44bd8b0111960c7401a864b0d2d00d65c481230ad100160028b868047206c1918115064a05e47c38066800b242c106802316fe027411f803f03d62e240028b79170a01c4073806116f62214043802316fe147476e8ec91a2a023401a816b05da02c40f5820d000a2de401f809d170a01c407380610b4617142ea8b8916f621a42178b8307f23e6c7c48f4706ca3eec41a856f1c76120c46180d5107e0512043c56f01f501862178b7f047e2e243e58869016a152c030888510da021c44281b9170613c42248365103a14d42d3884b092205c2043cb8117122c1c3e58869062e119c403847d0f82066438e40618a9602d42178b7f047e2e243e58869010e152c05a8565085e2e0c27884490f9600641b286f50732169c1e7856f17d6158c16b8833074201841c4838705161a82043cb81160e18442b782d710661924325804d020e1d143c6829301a2098c098808681f72e043088b070f9620cc3c6864b0e8a0132043c135030a1fb4043819903ba12241bd80be81cf3454046803502d60bb4058802316fe147476e81eb041a00145bc8f471d9215bc71d82f30baa03ec0118b7f0a3a3b7468a808d006a05ac17680b11d9215bc71d82f30baa08340028b7903d62e243e5809d05ae34b40388db91e8e039c04481771e2a369404c812b06da18bc46180e91bf20202073c20d16f207ac5c4810900462dfc28e8edd1a2a023401a816b05da02c4764856f1c760bcc2ea8db902c2230c41f8857041a00145bc81eb17121f2c04e883305ae34b45f58b8300e213c45c28449007e3d1c06480e91e2a1f94217836501ce0e82084cb8113ea18442e5897b1376163207dcb7b0b4602244618f15013204ac33f80e88193384404c8e19105a0d3406440e9805e3c6407240e787220e52072cec91dba20fc768802f02922e0c5c283f91f760432064ce11013238646dc8df903c501c60028b83170a0fe47cd8d15011a00d40b582ed016236e404e802316fe147476e8f891e8e08340f58b891d922dd46d1853f0e760db4453862f0b8a1754038856f038638ec0af80d31f76054a038c02316fe147476e8ec91a2a023401a816b05da02c404e8b750a7e36e46d1836d114e18bc2e285d503d62e24106800516f21f2c2c28d2d0e7616fc1538b83170a0fe47cd88691f123d1c2b781c30d3e38ec24980711c22057c44680d31f76046441f8ed1005e04940a481171e3202be78d8f150456184408f8315058a0c3444781bc806b00145c18b85060a2de4106809d03d62e243e58b75006a00fc0f58b89013a08345ba873b052a2de45c28023000100d60bb8b7a80031f2c5ba85850e7616fc283800716fe21a42b78beb0d3e01c43c480350ef2166c23986eb06e6106c37181fb000223542ca83af061502765c28b77013a00141828b82813b34540468b771b7603ac17680b1000a2de41068007007e008c5bf851d1dba07ac7c48b831e8e3b245ba8da306da0274485856f0aca158c0448e3b0c6a2e0478a82f31a5a17540488fbb025618bc461808f170a3e6c1fc8449022e3c64017867f02ae06346fc82b700c6089426783f6804f2e243e585f1000e09fc316809b0192) (q (ReplayFast.packedGroup 6 0x1754022803d11f2012c5c18f8907f2000c080873f0ae61bac0198aaf15462404483859b16e634b4048862f1186010c41f815710ae3b440178149022e3c6478a8611061a172c08f82ef1642069a001cb8507f200345bf88f9000a08dc5bc80130be2011428e8edd1a2a02345bb8dbb01d60bb40588ec91c760bcc2ea8017005621a400e836d0a0e2e247a38f9b0046188c39681d702c206ec3b086590756230c36184e91e2a2dcc696883f000604ac04880e300820d04773403d801a2dfc28e8edd1a2a02345bb8dbb01d60bb40588ec90056001413d8e3b05e617540098b8717d6158c2b2890b0076368c1b68b750b7e2e142838f471f763e6c00b8b7910d208dc01e82a1155224dc5c18f8901f20fe45b98d2d012218bc461883f10ae010c0ab8ed1005e052408b8f191e363c5411589f50c22055404482c709c6097c3b68e11112500f60068b7f0a3a3b7468a808d16ee36ec07582ed01623b24015800504f638ec17985d500762dd45bc8237121617c40098b89170e158c2b28da306da16fc5c28507002e06347a38fbb1f3615cc0b6803d07022dcc69680910c5e230c41f8857009e2e240c78b750b7e2ddc43482970dee00d43b185811642011a027cb831f120fe402081571da200bc0a481171e323c544fa8771081218fa013cb81093605944bd8b830c96003c18288bd004e2dd2025cb7503462e22022cb89089218ac19b8b8280872dd46dd8d151b460db40488b770083005c5c2818d000a345470c8e1104a2251427f84cf1bf2018a01ec5bf00262de40158869001a2dfc0878647075618540fa81d711aa02b4203403b96ee2e14009802b001a2dfc5c48b79000a08dc1828b8309662c0c485857914621cb401d88fb0dc60cdc3038035139a153201dc00d16fe147476e8d15011a2ddc6dd80eb05da02c4764802b000a09ec71d82f30baa1a945c381b300262e245c2850716f20c145c18b03046e242c2bc845d0a6a005c434801d0d86099c1b688a70c5e230c41f8857031a085c136804b096628c43968beb01fa072c7a38fbb1f3600ec009802b001a2dfc5bc810f14160d241b88c03011500ee5b98d2d0a4a07f4768802f029237e406183391e2a0282018ce3b019203a200bc0170ace2e1a013c6370231008e47c838110f21b8a00bcb7b00262de40158869000a08dc5c48023170e2dec5c4800d16fe004c0158b79002e07e45c18b85110a3d1c2968d15011a383c065851d1dba0014764827b12160e345f58e3b01122dd46d2828505e63c5405980990baa0bb42d1867f0256230c0744023970227d4308816311e6155458387270332146a00bcb8716f6004c015890b16f2009c32683071f123eec011800d1a2a02345bb8dbb01d60bb42d1800504f638ec46180891e2a023c5bf851d1dba3b242968e0f019617142ea812b1e8e005c78c802f0cfe37e47014027804600345bf802b17d62ddc002827b16f62de4485802716ea0c145c24023801a2dfc009802b17122fac68a808d16ee36ec07582ed0b46001413d8e3b11862dec5bc890b01123c54047851d1dba3b242968e0f019617142ea812b1e8e2ca4434823717063e1c0348041052e088c18384411f761a945c28f9b1b4a16d447d864d08ba141c1b6809b0f1e03f4453816d0cfe0d7403f40138a4e2de4015800716ee004c5ba800d16fe2e245c3851d1dba3b2468a808d02d60bb4058853f1b72368c1b688a70c5e17142ea80a31f122e0c39d800504f6242c0e18e3b02be034c7dd8f47107e03b2009c0130ace2e1a009c023171200ac5bc8869000a08dc13d8b8700262e043088b070341008e5bc800d16fe00ac0038b77171200ec5c3851d1dba3454046816b05da02c47648e3b05e617547a3823f1b723c944348005046e2e147cd890b10620b5c3248b731a5a10bc5f5801307522e0478980fb0c222c1c0958293110a2dec0b080b50b0e04c446186bd009620fc04780cf03262e0c7c483f90ba617a47dd80ed014e002401c83271f66214419186831e6a3cdc0f6838f13d601546d2401397122de4015800716ee001411b890b05ae2dcc2178b8506ca20d443488310c923e6c2b28563084a1afc009854b066a0f4c1c48387004613c4224817b07322054116804505160baa011c00d16fe147476e8d15011a2de4015800702d60bb40588ec91c760bcc2ea8b77171221a4485883106ca1afc2a58005046e0b5c5b9842f016a0dfc78a812b0ac615941e88335045e192421288351e8e36e47c38fbb00462de4015800716ee00347dd8f8716e602d44858f471a2a02340b582ed1b72001411b852d048e05dc3978da501aa23041b6862f0062071a011c1611186023c01e88c10f6e18ea009c02b16f2001c5bb8b8910d2242c418864b1f3600345bf851d1dba3454046816b05da02c47648e3b05e617547a38f25000a08dc5bd85a302ee230c06a8fbb107e19fc42b8ed1005e0f1c1e4804312163d1c009802280872e0c7c480ec807700ac13d8004806f27d408d402b970e15bc5be402983e6183401540159a5a04446dc8da516ea345400a836103fd00360068567170d0036006803716f200a44798005046e242c044803f16f62e0c0088b86806f2e1c2b38b87006e2de4014800716ee00344798005046e242c41982d70c962dcc01d8b7b00862e2448589f51196019c5c240439706004201dcb890626) (ReplayFast.packedGroup 6 0x1162013cb850a0a0fba012cb7d17121f2c06b4015847e084a009c8d70bda00440048039002600540ed869a80472df43e582d680072014001401d90a2004a005c2c30015006610a88a280032e1c2b38000802f0a7c3fc8230802b3ed448f40139f66247a008cfbb014d003642b80ce800f215c2ec4005914e18ba001c72d0f6500065bc8b87000a000c5c480071702242c00985cb001a2e04583861112f60004007858f122624144d989b707d100360028003000e2e044858013002a2e0c006801116f500565c48b8112f6242c33a87cb146203845c34007970e00145c4890b00261f2c000856f06120b5c4508b730c921da2002cb891216004c43487cb00063e6c5c280011a2a02345bb8dbb01d60bb4058800517063e241fc800716ea368c1b68b871f76141c22484ef1e8e0c240e6856f0aca158c3b0811d1c761e3413e8b731a5a0a4c048862f11860c0400a8b77000e2dd45c38b891216004c3e58001000a2e0c2778b850a0e11240e6811d06121d845b9886904fa1da200acb811e2614ac00685cb03622dec70882a31dba040c0c68e1909fe2514060812b02ae133c19581af1e320d0c162842f03c9001e003800106122e1a003cb77000a2e0c1428b84800b2e2448580130f96000c5c2800116062e1c2bc850708ba28bc518872d0612107405584e716ea0a8437b800717121f2c3a08004800f16cc003401381ba2df2006cb89160e1f0c0a8400797121f3c002c875171207dc303850a80072e1c0018f251f362e145c480011a2a02340068f1301ba2df471d890b00262e0c7c48b7907f21f2c0038f4705ae36e40b58d2d1f76005c5bd8e1102c21a5400888c31dba040c0958015001a03745be8b8916f2000c002890b114219343258b8916f22c1c30885f5009900565ba8da506da07a470c8277065603bc78c83431bf2005200bc00301ba2e245bc8b7d12162284326800d110a03ea009c00501ba000c5bc8b8916fa1f2c09c80e0801b000c5c480010ade2df4485840b06ca0c2435a88a116f100164858b79000a2e040018b89000200342b78b86801b2df445086490ed20c245c3400592162dcc002864700062e2400688a116f100362b78b86800b2df42b78b8680072ddc001800716f1000e5be856f170d00060008567170d0006015800500022de411b8b8900062c1c3b34003801a2dfc28e8edd0056001413d8e3b1d9234540468b790002005c153801312162e1c5f5805117062e1411b828502d60bb405882f30baa36e416b8d2d16e61a347a38f15013204ac001862f02ee230c6d280e906da37e415b4017970e00345bf851d1dba00ac002827b1c763b2468a808d16ee36ec07582ed01620bcc2ea823716f221a44858b8500262e247a3800117d600643cb8fbb050a2dd46d186af06da012c453862f118620fc42b801d1b76345400c802b12162fac5bb8b85050a368c1b6800116ea1abc22485630aca02340758017031a001413d8e3b16f2034c12880570c6a132427f8d2d086d0076768802f029200745ba86f10b7e184458382b3033e06742cd81bb05d10076347810c80332e145bb8507001a2dfc009802b12162fac28e8edd000a09ec71d8ec91a2a02346dd80eb05da02c417985d5046e005c5bc8869003a06345c48f471f3600040858b831f0e1aa42598b03052e3eec2bc86c3078a117451885430916139c3968dcf04ce08041b688a70c5e230c41f885700322e140c6811302160944335880b09922a7c2d7401981a63b4477380e31e2a23cc01f4003801a2dfc28e8edd1d9200041388d15011a3844065816b1b7205842e285d5025600ac5bc82a70132386448680131e8e00c400b4001970e159c5c2801316f200ac434800d16fe001411b8b89000608fc0118003002600ac0068b7f17123d1c5c38b85002e2de4434851d1dba001411b8ec91a2a023400c8b751b46028c26f85bf0e7614fc13d890b02ee1a7c71d8025092638442348695052622344618d2d0baa000441f8db910ae0db4069802f01d202bc07240239702126c0b3816513ea18445838b830b76192c337872702d21d1408c830503e206640bf857910920ab200cc02b001a2dfc001801317123d1c5c38b85002e2de4434851d1dba001411b8ec91a2a023413d890b00a238ec41882d71706192c5b98d2d060a02640b582ed016218bc17988c30baa20fc42b801911f21b8c2e780c901d23c544bd8675033212a200cc00d16fe147476e802b000a09ec71d8ec91a2a02340098b89170a2e1c0018b7900a22e0c182816b05da02c417985d5046e242c16b8b731a5a026431788c3107e215c11f8045003214946dc81bf09e23d1c011800d16fe147476e802b000a09ec71d8ec91a2a02340098b89170a2e1c0018b7900a22e0c182816b05da02c417985d5046e242c16b8b731a5a026431788c3107e215c11f8045003214946dc81bf1e8e21a42df873b0a7e05dc24980d301d23c544fa8611062a172c1868155076a027c501815d0d9a1b1c1b840239b4a37e4040802f01ca03a478d8f15045634b40098b79005621a400282371a2a0ce404a8693005200da001c01300562e245c28b7910d22ddc0138d15011a2ddc6dd80eb05da02c45c28b87002e004c015800d16fe2e247a38fbb1f362de4434851d1dba001411b8ec900762dd46d185bf06da09ec48585650ac62fac71d85f105e6))) (q (ReplayFast.packedGroup 6 0x2e041a38b7316f200ac31a400796fa003c008800d1216173a001cb7b16fa001c00780031216005a00fc01b16f100760028b78800f001c5bb801b16f1001e5c1800716ea2df45bd800f110a2e1c00e8313170a070448581b8803b00145bc400796f22dec48580208007001c0014019800e008a00bc00700690056003803e8027001c46f4011800e00da007c0070705003600380328017001c0164009841e001e2b38b86800b2e1c2b38b850026001c0128f2500562df4107890b00362ddc00c804716fe147476e8db900522e0400b800b007217540278b8705863c4c71d8001000a006400d8b8700562df45bb800d170e00ac5be801b16ee0064025804f00022dcc05a842f002203645c385650ac6001c5c184f11e8e3e240128f2516fe147476e801b1b7200a45c08017001600e42ea88df00562df4107890b1e2638ec5bb81611186005423c84fb119a21c42e9800906461a0c04785c10c22003c022801d0062000200ec58f120a244c12983dd026e000200ac02b009e2dcc00080d9170e02d40038b8316fa083c4858019003e1af4149878c801b2dec025400596ea005429f8021047200140698b7b118623fc195800d16e602d47c48f250ac6159421780111e8e04b402140138056006c485801916fa083c5bb888d0f19001e00c801b00562df4107890b16ee001c446878c800f00ac5be890b00522e04017803716fe006c5bb820f007600ac5be890b00022e1c0278b7300522e04017837b0b4a10642d68d2d003636e401e8da511de15941fa84130b823b245ba8f47041e2dfc5bb80251e4a0064023851d1dba005c00580390baa3c4c71d82a300062dec0b080b5066a00744618011045e023c003812d01a61a0c358832311461424794873100263e6a01dc041047d00be014844a804b00a45c0802b12162df446f87a50b9626ec2c78610803300ac00d802917022df44858b770e8e1d1401d87c111be00644dd858f0c210066027802b16fa242c0148b8100362ddc3a3874500761f04001873b16ea2dfc28e8edd1b72005c00580390baa3d1c71d8161118634b46d288ef00023c4c792804d11fe0cac006802f00923b2400c83230a120024012402f805200ac00d8b81002e2df44858b770e8e1d1401d87c100062e1c0278d2d0e762dd4026802f09e22e0c012402f80523c4c5bf851d1dba006c6dc8b81002e002c01c85d51e4a2e1c0158b7d16ee1cec3a387450076242c5c28f470aca0b342b180010c7e117405c84fb005e21c43e080031c760584461832b0d060c8c28480090049013600d8db91b4a23bc5ba802b1c762ddc0268276807300ac71d82f300723b22027c90b170e159c00d8b77004501367088df90ccd005e485801b1b722ddc00b8d2d0046159c5c34029970e0004014881316e500a600d802912162ddc01140438d06174c19180088053159c5c340099f122e0c5c28f9b07f2002200acb751b461cec00a40218036010c5bb401d816a10bc05f40098bd20074004401f827e00a2008c0f301e2007a004c00900420042012c02b0049012e2b381c31711008e01580231711011e0158492801f003c5c44045805620ca021c02b00c900e600080731711002600480210071005600a8b88808306b45c4400380062e2201fc04d171100f63b78b8880771c745c4403793022e22019c97f171100b63ee8b88802b2df43128014804f0aac42140218ace2e1a00fc0f701ea01b2003cb7f0a3a3b747648f25107e001c00683930281006e01680008007000c5bf860b00362ddc000802d16f1006e0018b7f165210ac5c282e300020a8c00d8b870a0a1194198825d004e1004320401b921600dc61a801f16e60fc45be802100062dfc00d8033000205645c08b010bca1c743868b78806f15bc5c3402197062e1c485800316fe2ca4215801b170a0b8c15185050626112412e84af0fd60d941bb8b81160e2de200fcb8700420a8c5948b8500062dfc171801f0856006c282831308de0cc43dd8399095e2e043f5890b06ee2c1c5bc402185462ca45c2800316fe0b8c00f8b870a0a0974189846f0f75006e00d8b86803f0de41e0401b8056000c5bf83130002006c0168b7880370a8c61a8b2900062b845718b7d00362b745bb888516ee2df45bf845d004e09745c2850505c6000421583310fd607741b2801f16fe1174013825d170a1414171842b0fd60d945bb8b7d004207bc34f80df02762e0c51786030fb605bc5b983e70b1d00865be837906ea0c445b98646803f080412b80df170600da00dc45d00062dfc151801b004e2e1a00dc03b165211745c2800316fe0b8c15180c5170e141400f8b7f0856006a00fcb730626092200dcb7f0dae2e1428280c5003e008400d82e3043a0cec04280c7024e0c6403d8259017601bc035403b800200b45bc4003805600040018b77005a2de201bc66d0105000e5bc80031216019200ac8ef0b0634b2001c00116f22e1c0018365081e16945b9890b0045000e5bc8b7d006e1d140018b830029000e5be80370e8a1d1c5c0871d16f22c1c5c38b75170a30d427884490172003c3088869059622f42d08003050500de5be8885186a242c3c640338ace2e1a016c02b005a2df2018c6690c6500be5ba8093119900264858008805304f4014402b8ade2e1a00ccf250d06033435183e11e5202dc00c4029970a118422486c1091e) (q (ReplayFast.packedGroup 2 0xc5b9800700120a6c5bb8293001600045c086650c9a192c00a801316f1002e3a2800b0d3d0026003800d00122de2006c2930a6e0802003cb870002000c5b980d900b62e141898505000e116c0c54007800600045b980d9016a009c08286bc800700ac485800116f62e1c00e831300060dec00f8b77000e) (ReplayFast.packedGroup 1 0x16f20014000802b16f900065bc800316ee000448580188007006c5bc4001970e00045b980d90dc2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x44004002000000000002000000008000000088000000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x44004002000000000002000000008000000088000000010000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleBLeaf.s0 := TripleBLeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x44004002000000000002000000008000000088000000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 87, 91, 123, 157, 205, 218, 230, 234] 0x44004002000000000002000000008000000088000000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 61 ≠ false
    have hv : Q7.OrbitH7.ext p d 61 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j8.mp hpred)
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
