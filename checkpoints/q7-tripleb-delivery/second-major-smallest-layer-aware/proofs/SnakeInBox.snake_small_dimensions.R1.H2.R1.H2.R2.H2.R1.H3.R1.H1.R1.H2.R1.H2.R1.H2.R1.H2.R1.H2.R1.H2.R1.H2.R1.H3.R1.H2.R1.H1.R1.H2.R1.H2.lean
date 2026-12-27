import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x18620c21803)) (.fork (leaf 0x1a22c448889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xca13422843) (leaf 0xff5f725e)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0xc9d8c240)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x13365f4bc)) (leaf 0x1de3a4738c7)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ee39c5b8a7)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x11562326a)) (leaf 0x1b235c64859))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xe3dc037e)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x10c177) (leaf 0x148e8a512)) (leaf 0x1de3ac738af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0xf61cc1d833)) (.fork (leaf 0x13e2744d81b) (leaf 0x154878))) (.fork (.fork (leaf 0xde14427847) (leaf 0x10a60d418)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0xd8daa248)) (leaf 0x3603c0600b115c2a048030)) (.fork (.fork (leaf 0x10a16f) (leaf 0x13de74282)) (leaf 0x1f23a4728a9)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xb9d6c236)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x13a8c4)) (leaf 0x1d639c728e3))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xf0dda256)) (leaf 0x1fe2fc5b89f)) (.fork (.fork (leaf 0x15623c45883) (leaf 0x149862)) (leaf 0x3e47b0f41d03605c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 22 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(inc h 7 3 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(prev h 37 4 (by decide))⟩,(up h 115 [116, 119, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(prev h 14 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(bitC h 58 0 5 (by decide)),(prev h 43 5 (by decide))⟩,(up h 119 [117, 115, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(prev h 25 6 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(inc h 11 5 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩,⟨⟨(bitC h 54 0 4 (by decide)),(inc h 40 4 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(inc h 2 6 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 18 4 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 48 0 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1318b2)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xd1d9c244)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x13866927e)) (leaf 0x3d8770e81ce38863066)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0xb1d5c2b6)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x11c63126e)) (leaf 0x1c237c6d8d7))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xe95cb252)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x2022043f871) (leaf 0x14f69728c)) (leaf 0x1f23d46a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x2b3))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x110619268)) (leaf 0x1be35c63897))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xdf5b724c)) (leaf 0x1722dc53897)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x142e7e4fa)) (leaf 0x1f63ac5586b)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0xc2d7e23c)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x12be50278)) (leaf 0x1ea3a4728c5))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xf8dea25a)) (leaf 0x1151c5)) (.fork (.fork (leaf 0x19e2bc4f88f) (leaf 0x160eba296)) (leaf 0x5b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(inc h 9 5 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 38 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(prev h 0 4 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 30 7 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(inc h 16 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 64 [63, 56, 128] (by decide)),(inc h 45 4 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 27 4 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(inc h 13 4 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(prev h 41 7 (by decide))⟩,(up h 117 [125, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(inc h 5 3 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(inc h 35 3 (by decide))⟩,(up h 114 [116, 122, 98] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 20 6 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩,⟨⟨(up h 71 [79, 87, 103] (by decide)),(inc h 50 4 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1025fd3f8)) (leaf 0x1d636c678cb))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xcdd94242)) (leaf 0x17e2c45782f)) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x13f8ce)) (leaf 0x1de39c638a7)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b235c6a8d3)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x11862926c)) (leaf 0x3786e0db1a43284d05a))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xe6dc6250)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0x1f61ec3583b) (leaf 0x14c69128a)) (leaf 0x1ee3d479873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x20238440861)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1568fc))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x10d613266)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xdc5b124a)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x140e7a284)) (leaf 0x1f63bc7586b)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x11d88a)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x13b8c6)) (leaf 0x1d639c718a3))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xf4de2258)) (leaf 0x1ca324628c3)) (.fork (.fork (leaf 0x15e2444788b) (leaf 0x15d6b3294)) (leaf 0x110a1f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 23 4 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(inc h 8 4 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 115 [119, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 29 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 15 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 61 [53, 29, 125] (by decide)),(inc h 44 5 (by decide))⟩,(up h 121 [122, 123, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 26 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 12 5 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 41 3 (by decide))⟩,(up h 117 [119, 125, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 19 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨⟨(up h 71 [72, 69, 87] (by decide)),(inc h 49 4 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0xee19c1b827)) (.fork (leaf 0x1b22644a889) (leaf 0x152874))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x132834)) (leaf 0x1e234467891))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0xd55a3246)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x13ae6e4da)) (leaf 0x1e23a4738a9)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xb5d64234)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xe619431823) (leaf 0x139842)) (leaf 0x1be35c6785f))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xed5d3254)) (leaf 0x17a2d44e83d)) (.fork (.fork (leaf 0x15224444809) (leaf 0x153ea028e)) (leaf 0x1ee3cc6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ee35c5b897)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1358ba)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x12781e)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x145e84506)) (leaf 0x1da3945686d)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xc658523e)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x12fe5827a)) (leaf 0x3b0740e51c431052064))) (.fork (.fork (.fork (leaf 0x10210418821) (leaf 0xfbdf03de)) (leaf 0x1ce35c638c3)) (.fork (.fork (leaf 0x14224447889) (leaf 0x164ec2298)) (leaf 0x610a212422843084))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(inc h 10 5 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 39 5 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(inc h 1 5 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(inc h 17 4 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(inc h 46 6 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(prev h 42 6 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 6 3 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 36 4 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 64] (by decide)),(prev h 21 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨⟨(up h 72 [71, 68, 80] (by decide)),(inc h 51 5 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x19222424809)) (.fork (leaf 0x16a2744a893) (leaf 0x14e86c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x130830)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xcbd9031e)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x1346614c0)) (leaf 0x1d239c53867)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ea3946a8c5)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x116e2626c)) (leaf 0x1f637c6e8db))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1288a0)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0xfa1ec3983b) (leaf 0x149e8c516)) (leaf 0x1de39c6786f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0xda19426845)) (.fork (leaf 0x1b62744d81b) (leaf 0x15587a))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1338b6)) (leaf 0x1ba3646a8c5))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x12589a)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xf61d439853) (leaf 0x13f677282)) (leaf 0x1f63b4758e3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xbcd722e2)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x125e44274)) (leaf 0x1d6394718c3))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x12c828)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x15aeae292)) (leaf 0x1f63cc758db))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(prev h 7 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(prev h 37 6 (by decide))⟩,(up h 115 [116, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 29 3 (by decide))⟩,(up h 109 [110, 111, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 61 [62, 57, 29] (by decide)),(prev h 43 7 (by decide))⟩,(up h 119 [115, 103, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 57 [58, 61, 41] (by decide)),(inc h 40 7 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(prev h 3 5 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 33 5 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(inc h 48 6 (by decide))⟩,(up h 125 [121, 117, 109] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0xda19416825)) (.fork (leaf 0x1722644b889) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x106605262)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x123816)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x139e6c280)) (leaf 0x1d239c728c9)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x11a804)) (leaf 0x15629c51883)) (.fork (.fork (leaf 0xce19431823) (leaf 0x11e635270)) (leaf 0x1be36c6b89f))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0xeb5cf252)) (leaf 0x1822f45689d)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x14785e)) (leaf 0x1ea3545a875))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ba3544e895)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x2bb))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x11161b268)) (leaf 0x3d86f0d81ae3484b056))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xe05b924c)) (leaf 0x16e2cc53837)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x144e82502)) (leaf 0x1fa3b4758e5)))) (.fork (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0xc4581300)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x12de54278)) (leaf 0x1ea3b472865))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0xfadee25c)) (leaf 0x1ce33c648c7)) (.fork (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1626bd296)) (leaf 0x6d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 24 5 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(inc h 39 3 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 31 4 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(inc h 16 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 27 6 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 13 6 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(prev h 42 4 (by decide))⟩,(up h 118 [117, 114, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(prev h 5 6 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 35 7 (by decide))⟩,(up h 114 [118, 122, 50] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 21 3 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 50 7 (by decide))⟩,(filled h 44 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1035ff3fc)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x122814)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x13766727e)) (leaf 0x3d8770e81ce31853066)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1de3ac738e3)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x11a62d26e)) (leaf 0x1ba36c6a89d))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xe7dc8250)) (leaf 0x17a2ec5983b)) (.fork (.fork (leaf 0x1021fc3b85f) (leaf 0x14d69328a)) (leaf 0x1ea3cc728b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x2023c440871)) (.fork (leaf 0x1422744d88d) (leaf 0x1578fe))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x10e615428)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0xdd5b324a)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x141e7c4f6)) (leaf 0x1f63ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0xc0d7a2f2)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x129e4c276)) (leaf 0x1ea3b4748e5))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x12d8aa)) (leaf 0x3883906a0cc19031442044)) (.fork (.fork (leaf 0x19e2bc4888f) (leaf 0x15e6b5568)) (leaf 0x87))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 23 6 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 38 5 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 30 3 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 15 7 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨⟨(up h 63 [64, 59, 47] (by decide)),(inc h 44 7 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 26 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(inc h 12 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 41 5 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(prev h 4 6 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 34 6 (by decide))⟩,(up h 114 [116, 118, 122] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨⟨(up h 71 [72, 87, 103] (by decide)),(prev h 49 6 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0xde1ac1782b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x153876))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x10960b414)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x124818)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x13be704de)) (leaf 0x1f23a473869)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0xb7d68236)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x12263d272)) (leaf 0x2023846c8d1))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xeedd63aa)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x1566a5290)) (leaf 0x1ee39c5b877))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1da394568a5)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x11462126a)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xe2dbe37a)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x1448d8)) (leaf 0x1e23bc758cf)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xc7d8830e)) (leaf 0x1da2b45288d)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x13e84c)) (leaf 0x1ee3a4738e3))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x12f8ae)) (leaf 0x1a232463889)) (.fork (.fork (leaf 0x16224446889) (leaf 0x165ec4298)) (leaf 0x7f0fc1f03c0700c0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 25 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(prev h 39 7 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(inc h 2 2 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 32 5 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 17 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(inc h 47 4 (by decide))⟩,(up h 123 [115, 91, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(prev h 14 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(prev h 6 6 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨⟨(up h 72 [70, 68, 88] (by decide)),(inc h 51 7 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1322240c809)) (.fork (leaf 0x16625c49883) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xffdf83ee)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xcad8e240)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x133e604be)) (leaf 0x1de3a473867)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1da3ac568ab)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x13683c)) (leaf 0x1f23646b859))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xe45c1380)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x1021e43b859) (leaf 0x14968b514)) (leaf 0x1de3ac678af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x20230440841)) (.fork (leaf 0x1b62744d88b) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x10ae0e41a)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0xd9dac248)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1021c437831) (leaf 0x13e675282)) (leaf 0x1101e9)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0xbbd702de)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x125643274)) (leaf 0x1ce394718c3))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xf1ddc256)) (leaf 0x1fe2fc5789f)) (.fork (.fork (leaf 0x13a2444688b) (leaf 0x159eac292)) (leaf 0x1fe3ec798eb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 22 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 7 5 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(prev h 37 5 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(prev h 14 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 60 [59, 64, 44] (by decide)),(prev h 43 6 (by decide))⟩,(up h 119 [117, 103, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(prev h 25 7 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(inc h 11 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(inc h 40 5 (by decide))⟩,(bitC h 51 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(prev h 3 3 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 33 4 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 18 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨⟨(up h 70 [69, 72, 78] (by decide)),(inc h 48 4 (by decide))⟩,(up h 125 [127, 121, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1422741081d)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x105e04262)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xd259d338)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x140850)) (leaf 0x1e23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0xb2d5e2ba)) (leaf 0x340380600a113c26048020)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1388c0)) (leaf 0x1be36c6b8cf))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xea5cd252)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x15069928c)) (leaf 0x1ea3946a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x2b7))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x110e1a268)) (leaf 0x3d86f0d81ae3184b056))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xdfdb824c)) (leaf 0x1ee2e45b897)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x144681286)) (leaf 0x1e23b4758e5)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xc357f2fc)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x12ce52278)) (leaf 0x1d2394628a5))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x12e82c)) (leaf 0x1ce324638c3)) (.fork (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x161ebc296)) (leaf 0x6704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 24 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(prev h 9 6 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(prev h 0 6 (by decide))⟩,(low h 80 [79, 76, 72, 96, 112, 16] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 16 5 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(inc h 45 6 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 27 5 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 13 5 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 42 3 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(prev h 5 4 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 35 5 (by decide))⟩,(up h 114 [116, 98, 82] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩,⟨⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 50 6 (by decide))⟩,(filled h 38 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0xba1540e815)) (.fork (leaf 0x16e27c4c897) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x102dfe3fa)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xced96242)) (leaf 0x17e2bc558a7)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x136e6627e)) (leaf 0x1ce31c53867)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1d239c728e3)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x13783e)) (leaf 0x1c23746d89d))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xe75c7250)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14ce9228a)) (leaf 0x1f63cc59873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0xee1cc33863)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x10de14266)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xdcdb224a)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x14167b4f4)) (leaf 0x1de3ac5586b)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0xbfd782ee)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x128e4a276)) (leaf 0x1e639c718a3))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xf5de4258)) (leaf 0x1ca354648c5)) (.fork (.fork (leaf 0x15e27c4888f) (leaf 0x15deb4566)) (leaf 0x85))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 23 5 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(inc h 8 6 (by decide))⟩,(up h 87 [85, 83, 95] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 38 4 (by decide))⟩,(up h 115 [99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(inc h 15 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 44 6 (by decide))⟩,(up h 121 [125, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 26 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(inc h 12 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 41 4 (by decide))⟩,(up h 117 [119, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(prev h 4 4 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 34 4 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 19 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨⟨(up h 71 [72, 79, 87] (by decide)),(prev h 49 5 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1b22844c889) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x108e0a264)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0xd5da4346)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x13b66f4dc)) (leaf 0x1f23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0xb6d66234)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x12163b272)) (leaf 0x116a2b))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xee5d5254)) (leaf 0x1822fc5b89f)) (.fork (.fork (leaf 0x15226444809) (leaf 0x148860)) (leaf 0x1ee39c6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1f636c5d89b)) (leaf 0x17e27c4b81f)) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x113e2026a)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xe25bd24e)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x146685508)) (leaf 0x1161ed)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xc758723e)) (leaf 0x1da2f4588ad)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x130e5a27a)) (leaf 0x3d0760e81ca38862064))) (.fork (.fork (.fork (leaf 0xa611c21803) (leaf 0xfcdf225c)) (leaf 0x1ce35c63847)) (.fork (.fork (leaf 0x1a224447889) (leaf 0x1656c3298)) (leaf 0x640a813024043084))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(prev h 10 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(prev h 39 6 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(inc h 1 7 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 32 3 (by decide))⟩,(conC h 10 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 17 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(inc h 14 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(prev h 42 7 (by decide))⟩,(bitC h 53 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(inc h 6 5 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 36 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 21 7 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩,⟨⟨(up h 72 [71, 68, 104] (by decide)),(inc h 51 6 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x13a2340e80d)) (.fork (leaf 0x16a2744c895) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x101dfc260)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x121892)) (leaf 0x1622bc5388f)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x134e624c2)) (leaf 0x1ce38c53867)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ee39c6b8c7)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x11762744c)) (leaf 0x1f637c6d89b))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xe65c5250)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0xf61cc3583b) (leaf 0x1458da)) (leaf 0x2023c4748d1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1a233c2884f)) (.fork (leaf 0x17627c4d88b) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x10ce12266)) (leaf 0x1b235462855))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xdbdb024a)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xea1cc29833) (leaf 0x142854)) (leaf 0x1f63b4758ab)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xbdd742e6)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x126e46274)) (leaf 0x1e63ac738e3))) (.fork (.fork (.fork (leaf 0x10613d) (leaf 0xf3de0258)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0x15a2744680d) (leaf 0x14a864)) (leaf 0x1f63ac6d87b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 23 3 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(prev h 37 7 (by decide))⟩,(up h 115 [113, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 29 4 (by decide))⟩,(up h 109 [111, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 15 4 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 120 [116, 128, 104] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 26 4 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 12 4 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 117 [118, 125, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(prev h 3 7 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 33 7 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 2 (by decide)),(inc h 19 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 125 [117, 109, 61] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x7e0dc17827)) (.fork (leaf 0x1422644a889) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x107607262)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xd45a1246)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x13a66d4d8)) (leaf 0x1d239c72869)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0xb4d62234)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xd619431843) (leaf 0x11f637270)) (leaf 0x1be36c6789f))) (.fork (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x12a8a4)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x152e9e28e)) (leaf 0x1f23dc738b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x17e2dc4f897)) (.fork (leaf 0x14227c4781f) (leaf 0x2bf))) (.fork (.fork (leaf 0xe615429843) (leaf 0x111e1c268)) (leaf 0x3d86f0d81ae34863056))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xe0dba24c)) (leaf 0x1ee2fc5b8a7)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x145683504)) (leaf 0x1fa3b4758ad)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x11f80e)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x13d8ca)) (leaf 0x1ea39462865))) (.fork (.fork (.fork (leaf 0x1021041e831) (leaf 0xfb5ef3dc)) (leaf 0x1ae33c638c3)) (.fork (.fork (leaf 0x11018f) (leaf 0x14c868)) (leaf 0x79072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 24 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(inc h 10 3 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(prev h 39 4 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(inc h 1 3 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 31 6 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 13] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(inc h 46 4 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 27 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 13 7 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(prev h 42 5 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 114 [122, 98, 50] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 24, 64] (by decide)),(prev h 21 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨⟨(bitC h 6 1 1 (by decide)),(pinD h 51 0 (by decide))⟩,(filled h 56 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ae27c4b893) (leaf 0x150870))) (.fork (.fork (leaf 0xd216424809) (leaf 0x103e003fe)) (leaf 0x1d636c6584b))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xd0d9a244)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x137e6827e)) (leaf 0x3b8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0xb0d5a2b2)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0x10aa13) (leaf 0x11b62f26e)) (leaf 0x1fa3746d89d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x129822)) (leaf 0x1f62ec4d83b)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14685c)) (leaf 0x1ea3cc6a875))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x2023f44087d)) (.fork (leaf 0x1ba2844e88d) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1348b8)) (leaf 0x1be3646b8c7))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x12681c)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x14267d4f8)) (leaf 0x1d638c5586b)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x11e80c)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x13c848)) (leaf 0x1da3a4728a5))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xf7de825a)) (leaf 0x10e1c5)) (.fork (.fork (leaf 0x19e27c4788b) (leaf 0x15eeb656a)) (leaf 0x5602c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 23 7 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 9 3 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 38 6 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(prev h 0 2 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 30 5 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 41 6 (by decide))⟩,(up h 117 [113, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 114 [116, 118, 82] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 20 4 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩,⟨⟨(up h 71 [69, 79, 103] (by decide)),(prev h 49 7 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x7e0ec1b833)) (.fork (leaf 0x17627c4e89b) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x109e0c416)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0xd7da8248)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x1418d2)) (leaf 0x1d239c54869)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0xb8d6a236)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xd219431825) (leaf 0x12363f272)) (leaf 0x202384688a1))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x12b8a6)) (leaf 0x17e2ec5789f)) (.fork (.fork (leaf 0x13623445883) (leaf 0x1576a7290)) (leaf 0x2023e47a8d9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x17e2dc578a7)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x114e2226a)) (leaf 0x1c23646b859))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xe35bf37c)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x108177) (leaf 0x148689510)) (leaf 0x1fe3bc758e7)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x120810)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x132e5e27c)) (leaf 0x1d239c718a7))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0xfedf625e)) (leaf 0x1d232463889)) (.fork (.fork (leaf 0x16228448889) (leaf 0x14d86a)) (leaf 0x12620c09803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(prev h 25 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(inc h 11 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(inc h 2 4 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 32 7 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(inc h 47 6 (by decide))⟩,(up h 124 [122, 128, 108] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(prev h 14 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(bitC h 58 0 3 (by decide)),(prev h 43 4 (by decide))⟩,(up h 119 [117, 115, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 37 3 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 22 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 52 0 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x12222408809)) (.fork (leaf 0x340580a012223846010) (leaf 0x168eca592))) (.fork (.fork (leaf 0xca15422843) (leaf 0xff5f73ec)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xca58d240)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x102169) (leaf 0x133e6027c)) (leaf 0x1de3a4738a7)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1622bc568ab)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x115623444)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xe45c124e)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x1021e43b869) (leaf 0x14968b288)) (leaf 0x1de3ac7386f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1b62744d893) (leaf 0x1548f8))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x10ae0e264)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0xd95ab248)) (leaf 0x10e1b1)) (.fork (.fork (leaf 0x1021c437851) (leaf 0x13de744e6)) (leaf 0x3d03e0780e91c832054068)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xba56d236)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x124e42274)) (leaf 0x1e639c728e3))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xf15db256)) (leaf 0x17e2dc4f83f)) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1498e2)) (leaf 0x1fa3ec758db))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 22 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 7 4 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(bitC h 51 0 0 (by decide)),(inc h 37 5 (by decide))⟩,(up h 115 [116, 119, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 14 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 60 [59, 64, 52] (by decide)),(inc h 43 6 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 25 7 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(inc h 11 6 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(prev h 40 4 (by decide))⟩,(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(inc h 2 7 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 33 3 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 18 5 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 125 [126, 117, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ae27c4b817) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x105603262)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xd1d9c336)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x1386694d0)) (leaf 0x3d8770e81ce388630a6)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0xb255d2b8)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x138840)) (leaf 0x1c237c6b89f))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xe9dcc252)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x14fe9828c)) (leaf 0x1fa3d46a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x2b5))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x110619430)) (leaf 0x3d86f0d71a43184b056))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xdf5b736c)) (leaf 0x1722dc53837)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x143856)) (leaf 0x3b8760eb1c43285506a)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xc357f23c)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x12c651278)) (leaf 0x1ea3a472865))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xf95eb25a)) (leaf 0x1ae324638c3)) (.fork (.fork (leaf 0x19e27c4780f) (leaf 0x1616bb296)) (leaf 0x6604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 24 3 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(prev h 9 5 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(prev h 38 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(prev h 0 5 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 16 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 45 5 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 27 4 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(prev h 13 4 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 42 0 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(inc h 5 4 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 35 4 (by decide))⟩,(up h 114 [116, 122, 50] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 20 7 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩,⟨⟨(up h 71 [79, 103, 7] (by decide)),(inc h 50 5 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0xde13c1780f)) (.fork (leaf 0x16a2744a815) (leaf 0x14f86e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x102dfe260)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xce595242)) (leaf 0x1de2c45788f)) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x13666527e)) (leaf 0x1de39c63867)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1be36c6b8d3)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x118e2a26c)) (leaf 0x1c23746d8d5))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0xe6dc638a)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0x102a03) (leaf 0x14c691520)) (leaf 0x1ea3cc69873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0xea1cc32863)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x10d613424)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0xdc5b1360)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x14167b284)) (leaf 0x1de3ac658ab)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0xbf57723a)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x128649276)) (leaf 0x1d639c71863))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xf55e3258)) (leaf 0x1ca354628c3)) (.fork (.fork (leaf 0x19e2444788b) (leaf 0x15deb4294)) (leaf 0x5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 23 5 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(inc h 8 5 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 38 3 (by decide))⟩,(up h 115 [119, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 29 7 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(prev h 15 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(prev h 44 5 (by decide))⟩,(up h 121 [122, 105, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(prev h 26 5 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(prev h 12 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 41 4 (by decide))⟩,(up h 117 [119, 101, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(inc h 4 3 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 34 3 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 19 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨⟨(up h 71 [72, 69, 103] (by decide)),(inc h 49 5 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x620bc1682b)) (.fork (leaf 0x1722844c889) (leaf 0x1528f4))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1328b4)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0xd5da4246)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x13b66f280)) (leaf 0x1e23a473869)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0xb6565234)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1398c2)) (leaf 0x1be35c4f85f))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xeddd4254)) (leaf 0x1822fc5b8af)) (.fork (.fork (leaf 0x19224444809) (leaf 0x1546a128e)) (leaf 0x1fe3dc738d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x14227c4e89b)) (leaf 0x13e25c4781f)) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x11361f26a)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x12789e)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x146685286)) (leaf 0x3d83f0780ed1c83305606c)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xc6d8623e)) (leaf 0x15a2ac4682d)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x13065927a)) (leaf 0x3d0760e81ca38852064))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0xfc5f13e0)) (leaf 0x1ce35c678c7)) (.fork (.fork (leaf 0x16224447889) (leaf 0x164ec2582)) (leaf 0x2402803004003004))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(inc h 10 6 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(inc h 39 6 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(inc h 1 6 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 17 5 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(inc h 46 7 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 79 [75, 71, 15] (by decide))⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(inc h 42 7 (by decide))⟩,(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 6 4 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 36 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 21 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨⟨(up h 72 [71, 68, 88] (by decide)),(prev h 51 5 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0xba1340e80d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1308b0)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x121812)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x134e6227c)) (leaf 0x1ce38c63867)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1de39c678c7)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x11762726c)) (leaf 0x1f63746d8d3))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xe5dc4250)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0xfe1ec3983b) (leaf 0x14585a)) (leaf 0x2023c4768e9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0xa213c2684b)) (.fork (leaf 0x1b627c4d893) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x10c611266)) (leaf 0x1ea3646a8c5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xdb5af24a)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0xea1cc31833) (leaf 0x13f6774ec)) (leaf 0x1da3ac7186b)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xbd5732e4)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x126645274)) (leaf 0x1d6394718a3))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x12c8a8)) (leaf 0x1c634c61883)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x15b6af292)) (leaf 0x1f63ac6d8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 37 7 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 29 4 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 15 3 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 120 [118, 116, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 26 3 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 12 3 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 57 [58, 49, 25] (by decide)),(prev h 40 7 (by decide))⟩,(up h 117 [118, 113, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(prev h 3 6 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 33 6 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩,⟨⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(inc h 48 7 (by decide))⟩,(up h 125 [117, 109, 93] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x15a29416825)) (.fork (leaf 0x1b22644b889) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x106e06262)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x123896)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x13a66d280)) (leaf 0x1d239c728a9)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0xb4561234)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x11ee36270)) (leaf 0x1be36c6b85f))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x12a824)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x1478de)) (leaf 0x1f23dc738d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1ea3545a895)) (.fork (leaf 0x14227c4d897) (leaf 0x2bd))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x11161b434)) (leaf 0x3786c0d71a43184b056))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xe05b9370)) (leaf 0x17e2dc53897)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x145683286)) (leaf 0x1da3ac728ad)))) (.fork (.fork (.fork (.fork (leaf 0x105125) (leaf 0xc4d82302)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x13d84a)) (leaf 0x1da39462865))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0xfb5ef25c)) (leaf 0x1ce35c648c7)) (.fork (.fork (leaf 0x10d18f) (leaf 0x1626bd578)) (leaf 0x72064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 24 6 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 39 4 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(inc h 1 2 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 31 5 (by decide))⟩,(up h 111 [109, 107, 47] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 27 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(prev h 13 6 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 42 5 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 2 (by decide)),(prev h 5 7 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 114 [118, 98, 50] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 21 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨⟨(bitC h 6 1 0 (by decide)),(prev h 50 7 (by decide))⟩,(filled h 49 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x4207c0e81b)) (.fork (leaf 0x16e27c4b893) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x103e00260)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x122894)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x1376674cc)) (leaf 0x3d8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1f63cc758e3)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x11ae2e26e)) (leaf 0x1ba36c6a85d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xe7dc838e)) (leaf 0x1762cc5583b)) (.fork (.fork (leaf 0x1021fc3783f) (leaf 0x14d693524)) (leaf 0x1ea3cc6a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x2023e440879)) (.fork (leaf 0x1422744d81d) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x134838)) (leaf 0x1b235c69897))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0xdd5b3364)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x14267d284)) (leaf 0x1f63ac7186b)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0xc157b2f4)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x12a64d276)) (leaf 0x1da3a4728c5))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xf75e725a)) (leaf 0x388390660c818a30842044)) (.fork (.fork (leaf 0x15e27c4788b) (leaf 0x15eeb6294)) (leaf 0x4f01e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 23 7 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(prev h 38 5 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 30 4 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 15 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨⟨(up h 63 [64, 55, 31] (by decide)),(prev h 44 7 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(prev h 12 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 41 6 (by decide))⟩,(up h 117 [113, 125, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(prev h 4 7 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 34 7 (by decide))⟩,(up h 114 [116, 118, 98] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 20 3 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨⟨(up h 71 [69, 79, 87] (by decide)),(inc h 49 7 (by decide))⟩,(filled h 14 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1622bc1882f)) (.fork (leaf 0x13e2744d88b) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x109e0c264)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x124898)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x1de1bc2782f) (leaf 0x141852)) (leaf 0x1d239c64869)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0xb8569236)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x122e3e272)) (leaf 0x2023846c8a1))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x12b826)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x156ea6290)) (leaf 0x1ee35c5b877))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1ea3945a8a5)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x114621440)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xe35bf24e)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x106a0b) (leaf 0x148689288)) (leaf 0x1e23bc758af)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0xc8589310)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x13e8cc)) (leaf 0x1d239c718c7))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0xfe5f525e)) (leaf 0x1b232463889)) (.fork (.fork (leaf 0x1a224446889) (leaf 0x165ec4586)) (leaf 0x11620c05803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 25 5 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(inc h 2 3 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 32 6 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(inc h 47 5 (by decide))⟩,(up h 123 [107, 91, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 14 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(inc h 43 4 (by decide))⟩,(up h 119 [120, 117, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(prev h 6 7 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 22 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨⟨(up h 72 [70, 68, 104] (by decide)),(prev h 51 7 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x15222414809)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1005f93f0)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xcb58f240)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x13466127c)) (leaf 0x1d239c63867)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1722dc5a8b3)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1368bc)) (leaf 0x1b235c4c859))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x128820)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x149e8c288)) (leaf 0x1de39c678af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0xba15426845)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x133836)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x12581a)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13ee76282)) (leaf 0x1f63bc768eb)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xbc5712e0)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x125643484)) (leaf 0x1ce394718a3))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xf25dd256)) (leaf 0x202304588a1)) (.fork (.fork (leaf 0x15a2444688b) (leaf 0x15a6ad292)) (leaf 0x1fe3ec758db))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 22 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(inc h 7 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 37 6 (by decide))⟩,(up h 115 [116, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(inc h 43 7 (by decide))⟩,(up h 119 [115, 103, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 40 6 (by decide))⟩,(up h 117 [118, 119, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(prev h 3 4 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 33 4 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 18 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨⟨(up h 70 [69, 72, 86] (by decide)),(inc h 48 5 (by decide))⟩,(up h 125 [127, 117, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x14227c1081f)) (.fork (leaf 0x1422644b889) (leaf 0x1518f2))) (.fork (.fork (leaf 0xd613425843) (leaf 0x105e04406)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xd2d9e33a)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x1408d0)) (leaf 0x1f23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0xb355f2bc)) (leaf 0x1101a1)) (.fork (.fork (leaf 0xce19431843) (leaf 0x11de34270)) (leaf 0x1fe37c6d8d7))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xeadce252)) (leaf 0x1822f45a89d)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x150e9a28c)) (leaf 0x1ea3945a875))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x17a2d44e895)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x2b9))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x110e1a432)) (leaf 0x3d86c0d71a43184b056))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xdfdb836e)) (leaf 0x17e2dc598a7)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x144e82286)) (leaf 0x1e23b4758ad)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0xc3d802fe)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x12d653278)) (leaf 0x1d239462865))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x12e8ac)) (leaf 0x1ae33c648c7)) (.fork (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x161ebc576)) (leaf 0x6a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 24 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(prev h 9 7 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(prev h 0 7 (by decide))⟩,(bitC h 15 1 1 (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 31 3 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(inc h 16 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(inc h 45 7 (by decide))⟩,(up h 122 [114, 90, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 27 5 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(prev h 13 5 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 42 4 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(prev h 5 5 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 35 6 (by decide))⟩,(up h 114 [116, 98, 50] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(pinD h 21 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(prev h 50 6 (by decide))⟩,(filled h 41 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x13a2540e815)) (.fork (leaf 0x1ae27c4c897) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1035ff260)) (leaf 0x1d633c6584b))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xcf597242)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x136e664ca)) (leaf 0x3d8770e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1da3ac728e3)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x1378be)) (leaf 0x1fa3746d8d5))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xe75c738c)) (leaf 0x1f22e45a839)) (.fork (.fork (leaf 0x1021fc3b86f) (leaf 0x14ce92522)) (leaf 0x3d87a0f31c434859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0xf61cc35863)) (.fork (leaf 0x1422744d895) (leaf 0x15787e))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x10de14426)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0xdcdb2362)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x141e7c284)) (leaf 0x1f63ac718cb)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0xc05792f0)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x12964b276)) (leaf 0x1ce38c51863))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x12d82a)) (leaf 0x1ca35462845)) (.fork (.fork (leaf 0x19e27c4888f) (leaf 0x15e6b5294)) (leaf 0x7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 23 6 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 8 7 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 38 4 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(prev h 15 6 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨⟨(up h 63 [64, 59, 55] (by decide)),(prev h 44 6 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 26 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(prev h 12 6 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 41 5 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(prev h 4 5 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(inc h 34 5 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩,⟨⟨(up h 71 [72, 79, 103] (by decide)),(inc h 49 6 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1b22e44c889) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x10960b264)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0xd65a5348)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x13be70280)) (leaf 0x1f23a4738a9)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x11b806)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x121e3c272)) (leaf 0x2023846e8d9))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xee5d53a8)) (leaf 0x1822fc5789f)) (.fork (.fork (leaf 0x19226444809) (leaf 0x1488e0)) (leaf 0x1ee39c6b877))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x17a2d4568a5)) (leaf 0x17e27c4781f)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x113e2043e)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xe2dbe24e)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x144858)) (leaf 0x1e23bc758e7)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xc758730c)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0xe21a432849) (leaf 0x13165b27a)) (leaf 0x3d0760e81ca388620a4))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0xfcdf23e2)) (leaf 0x19231c62889)) (.fork (.fork (leaf 0x14224446889) (leaf 0x1656c3584)) (leaf 0x3f07c0f01c030040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 25 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(prev h 10 7 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 39 7 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 32 4 (by decide))⟩,(up h 112 [110, 108, 128] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 17 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 123 [115, 107, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 79 [71, 95, 15] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 14 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(prev h 6 5 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(inc h 36 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 21 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨⟨(up h 72 [70, 68, 80] (by decide)),(prev h 51 6 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0xda1341680d)) (.fork (leaf 0x1aa2744c895) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1025fd260)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xcd593242)) (leaf 0x1622bc5382f)) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x13f84e)) (leaf 0x1ee3bc73867)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1f63ac6d8cb)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x117e2826c)) (leaf 0x1f636c6989b))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xe65c5388)) (leaf 0x1822e45a839)) (.fork (.fork (leaf 0x1f61ec3983b) (leaf 0x14be9028a)) (leaf 0x3c4770ec1d034058070))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0xea1cc2a853)) (.fork (leaf 0x1b627c4d88b) (leaf 0x15687c))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x10ce12422)) (leaf 0x1ea35462855))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xdbdb035e)) (leaf 0x1ea2f45c8b5)) (.fork (.fork (leaf 0xe618c29833) (leaf 0x1428d4)) (leaf 0x1f63bc758ab)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x11d80a)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x13b846)) (leaf 0x1d639c718c3))) (.fork (.fork (.fork (leaf 0x10a13d) (leaf 0xf45e1258)) (leaf 0x1aa324628c3)) (.fork (.fork (leaf 0x13e2444788b) (leaf 0x14a8e4)) (leaf 0x10ea1b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 23 4 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(inc h 8 3 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 115 [119, 123, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 29 5 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(prev h 15 4 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨⟨(up h 61 [57, 29, 125] (by decide)),(inc h 44 4 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(prev h 26 4 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(prev h 12 4 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 117 [119, 125, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 4 (by decide)),(inc h 19 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩,⟨⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 49 1 (by decide))⟩,(conC h 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0xde19c17827)) (.fork (leaf 0x1722644a889) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x10760740c)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0xd4da2246)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x13ae6e280)) (leaf 0x1e23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0xb5563234)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xe619431843) (leaf 0x11fe38270)) (leaf 0x1be35c6789f))) (.fork (.fork (.fork (leaf 0xf60f41d82b) (leaf 0xecdd2254)) (leaf 0x1fa2f45a89d)) (.fork (.fork (leaf 0x13224444809) (leaf 0x15369f28e)) (leaf 0x1ee3cc738d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1be35c4f897)) (.fork (leaf 0x1be2844f81f) (leaf 0x63e))) (.fork (.fork (leaf 0xe615429813) (leaf 0x111e1c436)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xe0dba372)) (leaf 0x17e2dc53837)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x145e84286)) (leaf 0x1da3ac5686d)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x11f88e)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x12f65727a)) (leaf 0x3d0760e51c431052064))) (.fork (.fork (.fork (leaf 0x1021041e821) (leaf 0xfbdf025c)) (leaf 0x1ce33c638c3)) (.fork (.fork (leaf 0x12223c46889) (leaf 0x14c8e8)) (leaf 0x2102202402803004))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 24 7 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(inc h 10 4 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 39 5 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(inc h 1 4 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 31 7 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 61] (by decide)),(inc h 17 3 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(inc h 46 5 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(finish h)⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 27 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(prev h 13 7 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 42 6 (by decide))⟩,(up h 118 [117, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 36 3 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 16, 64] (by decide)),(inc h 21 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 51 1 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1508f0))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x131832)) (leaf 0x1be33c6384f))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xd159b244)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x137e684ce)) (leaf 0x3d8770e81ce38853066)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0xb155b2b4)) (leaf 0x14227448821)) (.fork (.fork (leaf 0x1021842f859) (leaf 0x11be3026e)) (leaf 0x1ba3544e85d))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1298a2)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x2022043f879) (leaf 0x1468dc)) (leaf 0x1f23d4728b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x2023fc4087f)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x10fe18268)) (leaf 0x1ee37c6c8d7))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xdedb624c)) (leaf 0x17e2e45b8a7)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x142e7e284)) (leaf 0x1f63ac658ab)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x11e88c)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x13c8c8)) (leaf 0x1da3a472865))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xf85e925a)) (leaf 0x10f1c5)) (.fork (.fork (leaf 0x19e2bc4788b) (leaf 0x14b866)) (leaf 0x5a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 9 4 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(prev h 38 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(prev h 0 3 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 30 6 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 27 3 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(inc h 13 3 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 41 7 (by decide))⟩,(up h 117 [125, 101, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 114 [116, 118, 50] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 20 5 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩,⟨⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 50 0 (by decide))⟩,(filled h 25 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0xee1cc1b833)) (.fork (leaf 0x1b627c4e89b) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x10a60d264)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0xd85a9248)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0x108a0f) (leaf 0x13d673282)) (leaf 0x1e23a4728a9)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0xb956b236)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0x1ca1a432863) (leaf 0x13a844)) (leaf 0x3846f0dc1b034050060))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xf05d9256)) (leaf 0x17e2dc5789f)) (.fork (.fork (leaf 0x15623445883) (leaf 0x157ea8290)) (leaf 0x2023e4748d9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1de39c578a7)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x114e22442)) (leaf 0x1f23646b8c9))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xe3dc024e)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x10a177) (leaf 0x148e8a288)) (leaf 0x1de3ac738cf)))) (.fork (.fork (.fork (.fork (leaf 0x101127) (leaf 0x120890)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x13365f27c)) (leaf 0x1ee3bc748e7))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xfedf63ea)) (leaf 0x1a232462889)) (.fork (.fork (leaf 0x1a228448889) (leaf 0x1686c929a)) (leaf 0x14620c11803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 25 6 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(inc h 11 4 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 40 3 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(inc h 2 5 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 50 [49, 52, 114] (by decide)),(pinD h 33 0 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 18 3 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨⟨(up h 69 [70, 65, 85] (by decide)),(inc h 47 7 (by decide))⟩,(up h 124 [128, 116, 108] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 14 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(bitC h 58 0 4 (by decide)),(inc h 43 5 (by decide))⟩,(up h 119 [117, 115, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 0 (by decide)),(pinD h 7 1 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 37 4 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 22 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨⟨(up h 72 [68, 80, 104] (by decide)),(inc h 52 5 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x376c55e4e2b9bb62aea714cddb1571389e6ed8ab69c4b376c55a4db79b6e2752711cdb713a538866db89d09c3f36dc4e74e1d9b6e27326dacdb5138d386e6da89c49c3336d44e14e179b6a270270acdb5137d369e6d389a89c27369c4d34e119b4e2692707cda7134538366d389a09c17372c4cc4e099b66250a703cdb3128138166d9893e9c0736cc49e4e019b7e24826dccdb9122137fe6dc890e9b7736ec4814daf9b7624026e2c8f31b8a36bc4724dfd9b8a23826fdc7d50bb537e63ea85d89bef1f641f44df58fb20f9a6f9c7d301d137c63eb80769bdf1f4c0354ded8fa600ea6f5c69b0fd137a610785d70fd5379e3cd84110ab937962f987169bc7147425885069bc3124424987f8997332e46c04ddf817e1f6a6eecacf0bea2b426edcab11b1e2aca6ecc9ab097226b26ebc7d71b6203f26eac77f00921f926e9c06900c937460a28508992b1f8c1188c950471373e3ee850710c214126e6c77f0e4136ae48c891b1b4b104c3ef4da7933a36344cf4db5937626f46d8c0fb09961f826d6c9ab105626b26d4c9d7025227626dbc9c91b2a272a6e4c989130e20944ae4dc392e202d44b94dcb9b96260c4b889731b7a372c6e08db31306370c499894312aa372c6d98dbf1306370c4c2896912d625744a889411b9224c26dec947104625226e1c97312e224a440c892a9b97372c6e18db3128a370449b8dbd124e36e448b8db71b5236b46d88db51b4e36946368c6b114d36966d288b49b4f369c4614db59b6a23326d8cdb111b536b66d688ea9b5336a447d4db79b6e24226e1cdb31b8236fc6dc8dbb12b2256c4a38949128624cc49a89291256248c48889031b8636bc6d588e311ca237c4698d1511a1370e47988ed11de02dc6e14dcb9b6637046df896d12de25746e38955128624d46e4c9211232205c48d4dc792ba251c40f89489b8b37144678d8911a137166d588d29b8711c43ed4db39272364c49d4dc19b7e36f44924dbf9b7e37046d98daf1b5623d447b88ef11c6239446f88d31a2623426e0cdbb120936fe6dc89129b7b36f46dd8db7120d36f66dc89149b7723f46c888fe9b73242c6c5890c9b6f36a46d988f89b5336b46d488e89b5b36c46d688d89b6336d46d888ca9b6b36d46db8c6b18d222926dbcda5116536d66d388c09b6736a46d788e69b5336b46d488d69b5b36c46d688c89b6336c46d98c6918ce228a6d9cda5116136c66d388be9b5f36a46d588d49b5336b46d488c69b5b36b46d78c6718ca22826d7cda5115d36b66d388bc9b5736a44628dab1b5a318c630889c9b5b36944554dab9b4e22e26d4cda91b563194631889e9b5736944564da99176369e3eb88b69b4b1f4c4544da38012217c0054da1801221740054d9f8012216c0054d9d801221640054d9b801221440054d99801221140054d97800a20240034d95800a201c0034d93800a20140034d91800a200c0034d8f800220040014d8d80021ffc0014d8b80021ff40014d8980021fec0014d878fb21f543fa4d858fae1f4c3f94d838faa1f643f84d818fa61f5c3f74d7f8f7e002a6bec7bd001535ee3c6800a9af31e2c0054d778d7a002a6bac6bb001535ce35c800a9ae31adc0054d6f8c12001a6b6c607000d35ae30280069ad3180c0034d678c02001a6b2c5ff000d358e2fe80069ac317ec0034d5f8bf2001a6aec5f7000d356e2e580029ab3171c0054d5789be001a6aac4dd000d354e26d80069aa313640034d4f89ae001a6a6c4d5000d352e26980069a9313440034d47899e001a6a2c4cd000d350e25480029a8310dc0034d3f886a001a69ec433000d34ee21880069a7310bc0034d37885a001a69ac42b000d34ce21480069a63109c0034d2f880a000a696c401000d34ae1ff80069a530ff40034d2787f6001a692c3f9000d348e1fb80069a430fd40034d1f87e6001a68ec3f1000d346e1f780069a330f040014d17877e000a68ac3bd0005344e1dd80029a23001c1dc80049a1f001c1db80049a1b001c1da80049a17001c1d980049a13001c1d880049a0f001c1d780049a0b000c1d680009a07000c1d580009a03000c1d4800099ff000c1d3800099fb000c1d2800099f7000c1d1800099f300241d0800a99ef00241cf800a99eb0e6c0044cf387320022678c397001133be1c3800899db0e140044ceb87060022674c3450011339e1a1800899cb0a840044ce3853e0022670c21d0009337e10d800499bb08640024cdb83ee000266cc1f50001335e0f9800099ab07c40044cd383de0022668c1ed0011333e0f58008999b07a40044ccb82260012664c1110009331e0878004998b04340024cc382160012660c109000932fe0838004997b04140024cbb8206001265cc0dd000132de06d8000996b03640004cb3811a0012658c08b000932be0448004995b021c0024cab810a0012654c0830009329e0408004994b01fc0024ca380fa0012650c0630001327e0308000993b017c0004c9b80ba000264cc05b0001325e02b8004992b01540024c9380a60012648c0510009323e0278004991b00a40004c8b804e0002644c0250001321e0028023000d32160028021000d320e002801f000d3206002801d000d31fe002801b000d31f60028019000d31ee0008017000531e60008015000531de0008013000531d60008011000531ce000800f000531c6000800d0005) (q (ReplayFast.packedGroup 6 0x36e44be4dab9b5624727a8cf5112593e3e3ef85850aad3e36609878318293e2e5928267164d3e2652d858914b93e1e5bb867916f13e1629781811b0e3e0e6cb8d849f032a5c6e28a949eff29a45358a5b14ba29444218a489efb15cc3f04f7b846a1f8a7bcc3330f121f927bbc7e30472202c11a4cb7996e32d40ae4f75841609e27b9c04b07c61f6a7b8c6750ce21fe27b7c7eb04160d9c1634f6d8662046418a4f6b89d213b46c14dc583b6077c3f085c30fb5382e0e181b49b87070c0da8dc78322063c6c04db3884211e26e0c2890cf21f9a6dfc25b0fc9372e3f582ab062e0b1a703cd890785382627884ef1b05369e3ef855b10f6155a6dac4af0aa536de3f084c10b0615da6d6c63d0c76360a7b2cf651b5a36dc6da8e131372369c7048e071b9636fc6e08db31332261c4cd89471b8e370c4a4898908ae246a6e1c921126a370c4a489471312261c494892b016211ac3ed4dc3928624c44a0895712d2370c4bf4e079c0e25447058dc912c938267058dc91c1225a44c08dcb133536b66d489e29ecb27dc4fa8f6513ca36b44f34f659c2626d470d8e231b7736a44f04e139c2636ec6dc89811eca38244b54dbb932e36e44bd897112e626544c48827130d36e67b2896712ca371c7b4ce0512993d967028e0712a538167028f651ed236e46dd8f671b893da66d5891e9ecb3d444974f679ece3d943ed88ed07c623ba7b3c7e511de01344764f6591da012c4774f63954636645524f6195ba365c56f4f5f8fd22bac30e8aec9e431fa45d586ab17513d763f18f5d1e421fac604877118153d763ee8c09064e302a790cc091de2302a743ce8718663c4c6184e878fd63a1c6198f2118613a1e74387ec9c03313c6d08c509eb7315c6d18c589c13381c4ab8e091ea237044994e079c0e3d6c6d58e009eb73d444984f5983321f827abc4b70aa53d56078816b02c93d4e0b7803f02c13d464948e6912553d3e4c38989093e12646c34f4d963e2ccc59a8b25164e2c644268b0e997b057465e81609e97361c7a4cd931b093d1e1e585089e8b3c843c8835a9e8718a479a4f418ef21d9c3b14f3f881a157279ec5590fbd3cee25b85589e731cec3904f3797da0be45f74f358c5e361a799c76b0ec53cc621d83c907853cbe6d88e690ae20662796c6110fd13cae3f586f111121bca794c5510fbd3c9e13582691b093c9652d8a5d0b2e1f7a791c19f0fc13c861b48f130fd53c7e1ab87ec9e3b16f423c4f1b8fba047c18c814a9e331b243658d829e2f140c3ee4f158c7e1fa2789c7a70fbd3c0e3ed847d1e063c462448d8699bf1f8c11c8c950fd60b3c1638cdf198a3612787c5f30cd93c3630786151b053c2e17582ed1b093c2604b80991b013c1e15d82b91b013c163f386551112195a781c7db08fa34c423c4f018ca21f9a77fc6ef0fd539be3368e6f0cc53bf63b5876f0fd6082c1184efb893612743fc4ef98e561c9c39287291b0e125477bc4970ff13bd65f6872d17dd3bce3f488750d2135d66ac8d750ff13bc619187e29ddf1fac17680e505993bb63f187e71c6619446f48dfa9dd7077408b8e549dd313d427b845e9dcf0d341a481b29dcb296c0d38a5c9dc7128425187f89dc314ec29b87f89dbf14e429f87f89d0f30c46198e870f3a1f9a76ec6870d02361a76dc82d02c53b6639787350ff13b5e36886cf1b053b5612c87e49da7283c5124ed18cda21bc3334ecf81861f6a766c6590fcd3a6e1528e9a9d9719b4438866a9d930bec3fb4ec782ce20bc0b04ec58e36222c38f4ec38fb607740624ec1898a1c5a75fcc1d1b3a307a75ec7db03ae0312737cd351cdd3aee0ea8e7c9d732fb45f78eb78e761cf46c34eb58fb607840624eb3818a1f6a758c6a91ca53abe15287ea9d5b139c3b14e699cd2108c3ed4eab96922d7a754cbb51b362eda750cc3d1d413a9e3ed81dd017d3a9642783589d4715f43f04e8185560d4a74ace951d021c72741ce83188d3a867418c449d3f1c9c39287f89d3b10fc2314e9b86ce0d6a74cc47f10c6120274bc7e103261f7c2c1857c9a9b1f742818d4d0a013a5674a87dc9d033a043ee4e959aaa354427f4e938966361a748c7e50662096a747c33f020134ee69d8e709d1b0cc40b04e8b8a3e148c3fc4e8997da0bbc5f74e8798620dac6194e858d061fe2741cc411b3e310a740cd451a8e13fa73fc6a50cd539f60c381b29cf716ac3ef4e799a7a353c6c34e7788c221cc22f4e759a7e361a739c7dd0a02220c27f4e719ace361a737cd6f1b0d39b652d81a114b9390e72187e69cd709743f24e6980ea10943f04e6786aa1fb26f8c7e1084a37c2732c22504423602731c7eb058e0b3c66282eb1b09398607c832d02b938fe1148e3e9cbf198c6b086689cbb14c429b8e409cb7363425684e9095539666c6818703261f8426384aa9caf17c43314e55837a21040db4e538cd622343344e518b1a14e42e44e4f871a063c09681b29c9b1f9430b877f0c41356e6ad8d830dae1b5436387ed0fd60d9c1a94e4b8cd622343344e498d421a9c3fc4e4786ee1eec3f04e418ce63902722c6970d261fe2721ce330caa390633b8d869c7f089c6c04e3d8fc20dd403981989c77031c0648d849c731ea43cd83589c6f1f840cf8831033538d631187e49c671f9c3288d670ca938c6137826d1b0138be12f82651b0938b662f8c6e9bb7) (ReplayFast.packedGroup 6 0x2c527b0caff16353d8e7b18f60a13f298453a4dd394c229ea825d0491499414e51b8a4c9c4b28dc5294e0d9c1a28926d4cda9140538864f58a029c4f36a44fe505793d627f282dd05920b62df282cd05520b22da282ad05520ae2d5282acf8120aa2d0a7c0cddd1f022cb26eecf5f1bba2c5a7afcf5f1c4e38847128ac69ebf3d7c5804e27a0a2389c8298a8ca0a3413c8288a76a09f41348278a62a09b41248268a4ea09341248258a38a09338348248a269c1b38547068a109c2b36a470a89fe9b17362c63b8e311ba536a670e8da913d939466398c711b120114732802a9b3316946cc8e509e9709ac316863304d23d2a7c2c52b02fe3e1284ec6b50bc1426e3e88744a1331f4425350978fa20fb284ac7cf0bb9424e3e78542a123079c03d508f853a01e2743c29d00d9380614e803c9ebb0dec0754e0587260c0a711ce231c093d4671189771ea23d744c74e1d9c46387470089789d7f3afc74350619d7e418282ed05d20c142365f58bfaa1172fa45fd508997d62fe2843cbe917f142165e58bdca1072f2c5ed5081973236ba83fcb75171141f65b98b88a0f72dd45c3507996e62e1a83bcb4916c141d65a58b5ea0e72c8459b507196462cda837cb23167141b67078b0a9bb72a046ed506b9506376a834ca5914d9419e52c8a6e9c2728b45214e11945e29127b2cf651439386e7b28a1a9c0b25dc70e4e239c4638144a74e239296258a716cc491c5936ee6248c4ca0cb41945024f65a0ca3d945034e1f9c3e27ba832d0651b76388c70d8e111c2626da832ce1f13e5418e70f89f09c5b312c7164e83987e3a0a743cc2f1d0d41866168e869f2730ac7c9505f98523e4a75fcc071d7d41766028ebe9ecf300c7b34f2198023d9a6fecbff1bf936be5d38dae9bff2e946ff4ea997463aa47908bae9d533aa45dd505b96ca41665a89057967e41565948f81962637767af8afc9c1f2b347074e179596385a70ccac91c313d865628e209ebf38947af8f61158637745694f619ec22b827afcf5f15dd376e5498dda9c572a447154e29951e38a27b1ca8b1c4d38968298e251ec62a247c08a989ec73d8c553505394e6414652f904f9496413651a904b944641265068e0d93f638566d489e89c3b26347a84da99eba36a470e8e15135e262c7064da99b52276a7aec9751c03252c4af4e0391be380a7adc8dd1c0538b67168f5b1c0231527adcf5b18b938b67168f5d1c02314a7aecf5b18b53afe75f8c1b1eba304275fcebf18493d9e7b38c191eba303a7b3cebf184537f66fe8c171eba30326fecebf184136be6d78f21176536be7548bbe9bff37fc7908bb09bff3aa45de4dab9b563c845d64dab9d522ee2707ce0f1b56377456d4dab9ec22ba2707cf5f15ed385e70b8e0f1bba2b62707cf6115cd385e7af8af49c33386470b8ddd15ad385e7b08ae49c333d7c5794e219c4238646ee8ad49c333d845714e219ebe2bc26edcddb1c423e045504e219ec62aba715ce2b1c423e0454f4e219ec62ab2714ce291c423e0454e4e219ec62aaa713ce271c423e0454d4e219ec62aa270fce1f1c4238444d98e189c3f36a44ef4f519ea2387c70b8e0f13613d466d489dc9c07380c7a88dab1bfe36bc6fe8f66a08f12ec3ef50458d661f6c14d86b10fc9410e1bb8f0e9e7317a479c4d8d9b1a0aa407180de9e8f1f742908f469df3362c047807300c93cc66c48f309df71c943938efb1df141066c78201054e07e281fcd8d024603d406f4e97830e3a5a81ec7670eee1d8a6f1cde30fb940ee231886908d140e60da8837037140de3ef855b10d6156281ac7ed06b621041aa503386b21fb2818c3510fd940be1ad87eca05b15ec3f0502b8aee1f82814c5570fbd409e2aa87dea04b156c3ef50238af21f82810c5750fc1407e6cc85c8a03b14243ee501b84f21f9a80ccd8f0b99405e6ce878ea02b367c3e050139b2e182a808c6210fc936866d08394a01f364c21c500d8cae1f9a805c6530fcd40266c781f8a00f19543f350059b22100a6cdcd9b0d7d400e31287e4a0030b1c3f54fff9b1a037a7fec2770fcd3fee13d87e69ff309f43f34ff784fe1f9a7facd9509c13fce6c580649fe308c43f14fef9b1200aa7f6c22f0fc53fae34887e89fd3365c10f4fe7859e1faa7f2c2c50fd53f8e16587ea9fc30b243f54fdf859a1faa7eecd9d068d3f6e0a887dc9fb3052c3ee4fd79b2201627eac14d0fb93f4e0a787dc9fa336342554fcf83361f827e6c19d0fc13f2e12b87e49f9308e43f14fc7846e1f8a7e2c2330fc53f0e37887ea9f831bcc3f54fbf8a0a1f727dec4ff0fb93eee28387dc9f7314043ee4fb78dea1faa7dac2550fc93ece3cb87ec9f63154c3ef4faf817a1f6a7d6c0bb0fb53eae1a987ec9f5311fc3ed4fa79b16101a7d2c4830fb53e8e23c87da9f4312043ed4f9f88f61f6a6dec47d0fb5368e6d1839c9ed30bc417987f69f2300dc3f14e119c223e444c88dc9130e26244c9848f0fb625cc4bb89611ed2251c05089489b73251c4a484510fd13e467c88db912e625c46de8db912e23e447cf8f6912c6252c7018f511b5637fc6d78f671bfa237440688de9b7b25744b08dbd1ed13e7e4a3809512913e765bb8edd16f13e6e115822d1b013e66077816b02cd3e5e504852514153e5606087da9ecf3d9c4784db99b7225ea743ce87186d3e4e7438c349f23))) (q (q (ReplayFast.packedGroup 6 0x42348d690fc9c3f380c4fc87dd13ce44e470f8a01142542067c690fca33346648404f5b9eb646646d54dfd9f1a37f2754d1991d51418e70190629ec744647b14f5f9c0644648cd8f5f1635386688c8e18a09f380c8cd904f14f5385e88c8e16a0db446483651d79c06387a6d4d19b1c0636a2832ce0320c93776701911923363772851d19b1c064464851504b9c06466c825504d9c06466c8265059a336446470190589f03466c70191191f022d02713d19b1c06389a828ce03233641428ead19b1c06413c53a4e0d9c06466c7064e159c06466c70a4e1d9c06466c70e4e239c06466c71150499c06466c8248a529c27386c7094e119c36384282ace032232466c82a505d9f1a417275fcf8d1d7d41867c690609ecf3e347b34f219f1a3c82842cf5b2109420e7ad90829bff46646ff4dafa3322e6c6d751d39eb62f1a8e8cf5b1791473e09181251b01473607c8fcca3973dfc5188a3aa3931d943b487f89e071f6c68583d51e0546fe3ee8f47079614848df51c78b2a164c6c351c58fbe15148e1c5851b4d47066c390c50bd21c728dfc8791e2d46f60af883902cd46ee5928f4b164d432634c90c8a3731f8c13280311f8d46de20c8666a36b26242478986a3671b0c8628fc0a363049c8d7c1d5037534c633b8d310cd146b677a8bf4a3571f741e485ab1f7146a60eb80930371469e8cd8e031c2a3b4c7068f9713f146968578feaa347098413187f6a3430f3c1e38e06a33f2c443f28b33166a46767c58b1915f22c0a7b2ca09227214e43ee4f7da042221c7be51978a9a1f7a70dce031c3637648cb8f649bb344e44f24f5b97821b4c5e14e039356380c4d589ad1eb637643ef4f5b81ce1f72701c7eb208e26b28cdd19b1c060f347ad519b8fba1f8c7ad80391c05446688c87e2a3332e7c8ac8b9ca32f387c83251958896106c7d35193812607748965191823e463e19583149ad7357c6b5866aa31b359c6ae866a9d2f024c74b518b8e921d1c39051899b06382422783db1c0d454e8a9871ea30f1f6c8c2c44b089e360a8c1cd6b1abe19928c0cd670ccd45fe6c18ed7098e396a8bec0a9014a406a8bdcd671aba19b28bccd6b1abe19b27cfc785202134a668f8d291f3d345668a8d131f4545de7d48d1d1f453ece3f687b11f6545d64338462a2e7122c24687f89bd31f9c6f490c988223c02766c8691d9945ae8b58867219145c63ed8d8707ae3c0a8b7c7db090e10547d4516d865a0c52864c7df0b0643228b5c7df0b0612d479e51698be61c8a8b3cef10fd5459624585a708d1458e3bb8d7b0e4145863f2878507c240428afc047066e03e4092815ca2bb16c42d581b7022e1f726a7cfb11a9e40a28adc215201145668ac82950fc5456634f87e6a2af00bc7f751559a56349c22f51539ac61c5a8a8c1dd0fb5453e1ba835ca22b075488a4d358a3a361a888c663222219b469a8d86a29b1084331514b97ce423487e914997ea2fdc7448bdf17c5451e2e79018a28b28240bd8a0aa2873e5c4fc90569ea305548664dc98fbe16942c090369c47388c6e48f50a28335ec3fc5125838644943ef513f965e44f65818b18a277282429a8a0a9bcf16ac6f35139941205cc5055101a2021f9289bc7dd096214d47dd513597a62f8a899ca090a5e282a898ca33147537362f98dcca25f060c0c28d80a25b070c08b81b6a1f70ba487d512b8cda34d43315129838e07043fb4fb391363eca890c5812241449e1f087daa19f1f842c190cea24b12dc3ee4f3b83861f740e48f3b0fbd448e3ed81dd1f5944862c387f8a23f2d6c88ecb6f1705446e5c18b94a2332afc86a8ac0a22f077488ac1270365444e10b9008a1db348c68d8f9ea20f1f7488390eca2231f942f3866d1ad6400a886d10d1c8219a2887c1d71cf94436438841921d5442e7dc8d251f7544263b3876d0ff1441e43b8f16a20b2f5c881cbe517e944062f9877f200543fe6e08d84a1fb41747908e8320be36ec7508e2ca1f70b9c3fb4e9783863baa872c1870fc243944388e96a1f316146c350f78b0a403a87ac1d70fb543ce2d280cf203d43c651d8a50a1df14f47de50ed9f7a3efc0e481291ca9397e3ed84210cd2397c73a8fa8a1d739046c385e70cd943a62048fa6a1cf06cc41a81b8a1cb1f8425e85832059438e3ed8487082e3ea274bc1871d2e1f82870c4110b56118286fc1c103a6395286ec1c103a206e274bc4bd1d2d3c4e3d48f130fcd436e6958d2708c534e67d88d391e794366243840d08c9435e3f583190fba12dc3b88fc09d473a8c3f050d59bd208343f350d38d2a1a7474f4f359e6a164c2ca90d29e6b163c2ca85970b263cd43fc50d38c62361a7bccf7906624042868c7e3063200d47f850cf898240b2866c7dd1fb220a47ed503b9df643141e5903aa1973f144248fc69dff3f046b48efea19312d481350c78d8a1b1c6c14ea3882a161475188812045431639490c38e56361a76dcedb02c1427684e87749d373a6c3f650c18fc600bc85b50bf8406402285ec0f31ffd42ee15b82b51b0142e60b5816f1b0942de3f1820b06423fc2789cf1306d61faa85ac7dd006605bc7ea50b3805a04ac7f750b18bda4062857c7e30d360a543f34de99bd21f8a856cbd117c136ae5e28ba11b5542ae5bd8b8ea0ab41545b650a996a62db2853cb5316cd42965958b40a1473d7c58a50a195fe) (ReplayFast.packedGroup 6 0x42045e78ef517e94b760ea81b2a5b7391c6f24da186ca36828d8c38d2361327e64e8c9f1eb1441607c82e4a0eb2c0c58f8f4d20de2d1c83a8b5b20f22dbc9218b83210e498c88290809e9b2c7c7a652d98fb6012489152d78d964952898ca691efe3e2489852d5a38e1f7a969c7b5083e4a528d8d1b1103a4452968ca090a7a282a967cb250c662c9a966ca671462414a917d10b245e3eea965c61307be4042964c31b0fc54b1e38b88950e314a765f68bef0e7a4a72962d001208f411c3ef51f9a3f21f9a961cd971b0d4b0669a84b71b9d32fe3f081d71f9e32fc7ac52bf814e02a47f852bda3ae28045098a29146228ea95dce41250a106472952b98fd6372c18b8cc5998a3f9a8fcd1f91c854ade8c38fb09d9b1f9c3398ecca56b43142f587209d7b1f6c3f0807103ae3af4657ccaf1f9d3a463f28e2f1d214ace7598e6920554ac60948ebaa55f01c491e52ad8962160c28e8ff4a5571f9419b80491f694aa62638fd0a1eb43d48734ef19de20c9c3f5876b0fb94a9e0ea81271cc14a963e487eca547125424d8eb8a5431f843d68587205541965439187150942168429065253e2802832d065142d4a7e5048a0b107627e294ecbed23d62fba94dc33b0efe1f9294cc42122ed3bce4478ef2a52f05c40b687f6a52b198c4488664a527371c9238ffea523279c71087dd2272284a6f5c7e71bd6401a6a7cd4f1b0d4a3e6e281d520453a1633d8e84a51b3694234528b89921e0438b527fa4fe381a944c7db08424a2477d8e9f0d4636f2944c7db0b6a122c7d252879baa0572766c5d51d994a167208d870bd619b2798ccff1e614a0e69f845e9e633dac7985281965e3e2c8ee527f80721f8a93ec1b5104206ea833c79f202941a6834906714b6297452a8a491086291a93dd24706ce40d269bc4631a6e11828d4c187235138663ed89711b72388a8e8cd2b1a423e82927d24f0fd9493692687eaa33346648e84daf9b5e4742841cdaf210538a67148e18a10b419450c51d1a3a24212707d1d117b1385e70b91191c1e2c3293cce171611474e70b8b069d533aa48e94dff972e37fa6e8c3cd1ba149de05084410fb549d605084510fb5461e2d887dea3ef47dc04d81b703ba461a92ecf1924b9456e63c915aa18f179486350e5a32e4392914cd03245144960e181c9224a3eea781cd091e0549ce0e181c9224a3ee28b5d16b0fbd45762d0915ca1af0c5c86b50b3845242ca6c5cc711b1534066828d00a4270ad49094ec987b63b22805c62d1e4e18cc80551eb85fe47aa865d0cb0fc549c68cb81290b3606ca6fcd0d51bf137be6d28dee9bf743546fd4f659eca282a710d0631c4149be6e285bb1ca93e563ed80711f2948562a49214a4db3a7c77d85a708c93df67be87e0a4d7186c30c8d82a4d3491c3e487ec9d9f1f6c76788211f5d499e18f831d0fed499667387f69de71fa47f58ef3089206da931cb951bfd498636986cd1f55497e0928fef808e3fba92ecd831c12130c2a39254a2b742ec8ad4fb39f661fb292dd0bf1b013ece31c879b0a963eca92cc3cd1fe1495e3ee83c9229549562578fd0a4a71f840ea80f31e45494639485eb0e3548a667f86370be248a2927cfab1fe6491a926cfe11fce411c7788fb8a497061c8a752499a02360a923c2af0562360290fc7df243e3ec290ac40b242945fe024833b02c205f40bc87f69a03340467e854722fd491604e809f1b01490e8cc9082a4830a3c3fb523f9c2a44e4769522da45a3e1c3f3523d8fb63e544088eb2a4772dfc91cd1d317223aa291bca091dbe282a91ac0d1091e1f6a919c7db00923a9a918c46510c2119a69ac5211a6948be6aa8d86a45b2ddc1468b78a45726244c380d1236a1f6a88dcb6f223637fa863d0c70ba24062914cf190ba64062913cd1f1b0d3d6e592884d164d42ae8558f5aa3f7049c8fd4fd38fb61ab47d14e4d8fca17cc7264fdb8fba3f6c4078fd2a44b408c43e902a9e273c4c3ef50e98a92107c8744de58efe3792911c4430812152490a5221823604746c0521f910e3ca266eccdd1b0948763f08a471f12486e5288a64a4333c84882d1d1220939b65fa8f209e9b3d348cf50c9a1921f9a772cee51cda1fda90bc6410c8a360a90ac645083e3e9a909c26d03fe08848ad51b38fd61e648d94f7f94d63dfc5238a50a42306ec40e81b2a41f431438f4e999d321f6a906c09f1fdd482e0ff823aa4130f7c903c4e5240b0f247034ec989ca3cc279bcbed17de3cdc764520394b6471c52e52018fc63dec4238fc49eeb42bc34c87e31eea1f9a823d04709721f728f5c2fd1b0a1cec8f551ff972a2f946ff91fda3a22f5a8fdc33102b93fe64238ff8a3f3103c6c351f788aa114c6c151f59f5a206c7d751f39cd2198a8f8c6a50cc5435686a87e2a3df1f9c7fb88151ff547b6390887f0e3547ae6c88d86a3d31f8c3f5820b19bd479e2f89018a3cb01243ed4f0f8d4a3c3a8f1c1e102b9478607282ed05a1477e0ff8d80994b377c6528faca08f039c82387eaa3bb2c3c5988afb2141465e8cb81890fc1476e5048a0b02fe06046c24f11890e3c426dec7db1b7a21b47d051d987c236f26d5c0cb019a1fda87ecce11b09452e3ee84b70ed63ee2740c7ed06ce3a027b9c04d1ee61f927c6c0f102d6058a805cd951b0d3b363f38ecd201546b68d68f8d229546b63f58f8d17ce)) (q (ReplayFast.packedGroup 6 0x366a9b8c419218942c62e986c921614dbe2e990b0a6db4c8c6c251719a16343c9b5516fa2de45c298cc7eb0baa4c627afcecd23f1358e6b18f5e9f4b3c4478183d510de3e9271ac5ef1c694dae86287211d8a17a42608d86a6d3296c53253678f6a37929b2c4c11d89333666687c90fd14d8e6c98d86a6734ce423253618b5e169c3fc535f87ba36f29aec1bf03a206ea851d0a321494d6e93b8e76a57b347422f5029a2da40a2673c7330e721fe29a7d34f1b0543a622190e89ebf1f9471a886520053bce0df81d3037541d63508661224240aa73cc5d32191333666687ed267e39e483a832d1de53ec639d8d8699cb18b46c34e778fd218d43528fea9de7061c3f090298fd24c9c3ed87b50fbe1044184830525360cc477587e5230e1a942f99029252a1d6c9ac4cf58be633d28a0cd7722813336185830f1cf206c40d687e90d32333477987e49f0316142c191210c56361a9acc5650ac21c5a666c30d06120c141858f6c99eb1abc21087b525293bce3f486350d4a3bca73cc7e3267e0c24182830d061e0c2c73c8e0b21ce06d467a8ccd0fbe461c0e2841126b23e043f4869924ca00e473b91170fb539e63f4927720ea4cfc1848305061e0c2c34c8e7919ca06fc93e93270fb539e63f68cf519e248440dd92f520661f7c8c38f151e260d9c208846508c240a47198e791f6133961848305061a0c2c67290470fbe10447af933f061e0c2c93e93270fb5339634c92770fc60c24182830d06163e046729187038a070c3ef841108c24c4c9324ce586164cfc187927d264e1f6a82fd05f1d414c9e447923ea0eb1fa43ef9197267e0c3c1859075037e49f40dd87db03a21f842a3854924d648fa83ad0750fbe1044823919706120c14186830b264e461c09f81c51fe23dec6728ce7257a0cbc3fb5327a67e0c3c8cb830b24fa1f6c34c8635111e4c9a9acd04721ce06d467a8ccd1ebf461c09f81c5257a49967f88f7b19ca499291fc6990c6a4c9a95ec7df0fda0d7c6f590330fc233ac90f87a51fcd41d618283090fbe463c83a87e89f031fb41af82d119d640ca6f5c7ed06be0dbc819534986be0d8c3fb518f9e261e9480050758c6a1a64185830506124cfc3ef8411232e0c34187929b111e1d6c83a86350d32465c3f192771fd61aa435287db0fca4bb4049918f08c2119469193131fe24d246f58e3323f219747c05075a64e445c3ed5327887e1aa47f55325a64a4c9c83a531fa63e4af28d6d327235936e698f8db9247d3aa6992931f1b723aa28d3d31f1b72469a840d3272101429699290a4a0cb4c7c6dc90651ebd413e6dc931f209d41de99290769d574c947554da99b7236a2851cdb9263e428a825cdb9263e412a826cdb9263e413282cd325263e36e483290589c4f36e471350519b724c7c82851d59b724c7c8ea4e0d9b724c7c7064e159b723852711cdb91c453b4e98f8ed2a0934c7c6dc90489c274c7c7094e1ba63e386c5168a44a0ab4c9498f8db920ca4152741d3271d053a869938ea0a6af4c945a25355a63e28aa9a9d31f14514d469928b46a69f3b5c2638716a69b1f94357934b87ba4042814cda720514d261388e809acb45547208d871aca40329a3c7b50d8217cc39053458fda40bc41f8faaa68712fc39592eaa68340a487cc58321f14cfe3e587e8a67b00bc728533ba08e0d348004faf80e23eba99cd1591fe14cde0718ffe9aa31ed49455029a05240dc78992c49f033e047948d511a8a4baa99ad0471f61458635791609f0335246ab871c99df40046778fe29bbb4c7c9928db91bba42949948f80a667299c51990529ba7374c71453319ee60572997c84b1fd94cb63b592f099971f6c35691d899c333846658d84a6571f8c1908feca6532c3c7ad8b10a64f30e43db8c3aa64b2cec3f486471679384698f8a2b1c213dfe52b8f7ea64716240d287e09cf3348c73c50bd81c642f2990c7e70c6a1a64803531f943e465c51051cb8fc2292452a91caa5eb1fb497a9030a5c72f8c5bf92e29913082c9238c891fe14c768fe8be4a63718343098d82a61b343c68590c50e761fac18b930ca6331fac3948fb69b971fac1058dcaa62f139c9785315a13e3d8a987c7eb04164c3a989c3cd00721f72988c1d7248a439a987c3671fcd47b61058fc8a413111430992089abf357c6b691eca61b0d9c10582ab1fcd4c2e52d81a314b94c260d28a3114ba28ec90d4d619ac235bc8f65307a17203947ea53058cce224c33253039b06485c80c53019b721f6c4b891b51c29387670e8db9928e25246dc80a10fb54bfe51e8a5125994bf66ae8d6923d94bee1f086af0c4d4be687387dca5ef474c58e52f590a63c7a70ece1d1c4646d44b952f3884219ba978c88f0ec54bbe3c086c10ec54bb68c3859924f940fe85d903ea5d71c74446871e992f324464b8f7aa5d3411c90f52e7964a3c9c59352e59c52299453c500b964a402c5934cc7998e3612971d23917a54b863f582a51edd416e296901ea33709241228f7aa5033d849404d4f89921c8a7c7cf8f1a9d44660719000995b406c6568ff69c0703dc6c64ea9a0ca3aa470191192336416c5c94e29a0ca38a27b1d0651ec538ae8328e2aa0d741948354ddba0ca376a6eed0651bb9428e83290a29f0341947c052df8fd60d9c1528fe69de33bc43f1508d85261f9a8d6cbdf1c1e2f948d6908d17a6) (ReplayFast.packedGroup 6 0x49d473b8ce516b22dc45c192631b5e46b491c8b7f16c62daa866c38f0fd943a63f687e10fd21f8c3ee81172536056c0ab90e9038600d474b8e55219a3f643ed92750fd63bc435485bf08421b0497885171f4543a63f09413099205640ad8c270fda1ed45238b8b0fd22bec3f187dd022e29c45ef8f8713ce475c84293551c224a6c5fe895d264e1a6470e87db12e64a449a98a4120d229546ed913120da29f471591d321d20e3c3f650e98fbe28c4874928b14762d8c76b86d30d821b44a0f921d1b121fac5e7941106720ca43e387c314f20c84a0d8e291b7226244c380d501ae127c2509349284e4e649ff9001264a3d3c87c904701c62d3439e90e528494a2e3ee93270fb61f8c3f084c926ce1f9499e92eb0f6a4a2c3f4869928261fb48748e0925e23bc46bc87c70f8649549758d7908221f7499387db0fc61f849b387e5267a1fa434c87ed0f6a49dc04e940f0d4241d432e926d232e4d043f5836727de49a4a1452558366465c0c781911b8e41d47329411274e49543f550e59fea1444872542984da3eaa92ad26924aa0d34889538b94b62974792938aa84f2fbc75c86fb236d509636087eb06ce38c49304d559aaa1c6283ad0750fc1508e5ef87eb179a3bd48815421a48e4d12a0ac7ed06ce4d14a0a90009da73b4c712541f8fca17cc35292cb25a63b5aa0ec6a52595506e5c58afb17fa1f84523921d1f1243a48298a79213e50447148f630d4a2c0c89f8ce51e9a2c7c9ab8b5926a241bc5ae8b7116d641dc83d8b8316fe37fc91c9243235950660eb818721cd505e51891d4a82b038c718509d8fd21aa48c2940ea2c31f943089160a81f503c3f45341a5d635e43ee87e30fd60c8434c8411264240343d19341213a1dcaa09c7b50be21b3c94554118fd249ac6c184451fd5503e4478feaa81b107474c51618fca17cc8b0540b8fc21ed421085bf09923df2993d3270fd1447e9a8911f24c550268c390cca80f4a449a9540596624d5a8edd3f714c9464e4fc91391bb9386670c8e1d23262572984ced31b2e4c248ed54039312034c4c354018c36186492e53ff8fd63f9c4148fe0a67b027c99e53fd930e4ec606a93b0a7f73a8c8678d869ea31f7408b81a91ea14fe60c3931101e64fba9fbcf8914914fd636092f0a7e72fb45f78eb905fe0bf47a453f1a422395404c8dc6a7df027404f924501c64a4a6b1c5e91ac61c829f6cdb10e3d3cd652d8f3514b94db652d8a5d03464db29f5c7290bd21c829f4c11521794f9e0f08faca7cb00bc7bd51c19a22342c68791c0a267292453292cd2266480a9f1ca5b14ba480c0d281a31f054f8652d8a5d034a068c71752c59c1e2f926fbcf731bed49562638fd124aa4b127f2c11703ba49f487391870142118295bd2750886111495b53a78a8e4e9a7f1cfe310a63f92672cafb0fc61f945888f8b21494b3e5928b27259e3392899d1331da54a0657d92810fc537ee1eb8dbca6834d046fd53df9f1e348e6918460a3bb386470e8e9712b94f2e4f387dd13f244e49e54f5ba6ae3d6c8ee53dd96324f3a6b1cd6d1ac54f6e6ca8d84a7b329f471553d794264d4a9e6d3cd1fe14f5608d8e02a7a73e1450553d1881646529e7cb2f26ad4f3611e8fec9bc3378486253c594ca4f129e5d0571da54f2630e87e8a32b15248ca53c784be3fa29e2cb1914f238a458153c3a7562fba9e0c4c10e5612d42c18ff4a77f3b4c51e4f018dd61ba47804ea19da6414a762c4c10e7a3b127c9cf931d414ef65828b18a7772dac9dccb2f26ae2d5a9dbd0c50e394cce51e8a47243a294499953b594f238a29d9ced3147a2942825c95d0fb625c48da904aa763035c3fb53ada75a1f8a9d7d13f26ad4eb67e4880f1f8d42063b491c91d3e1eb438f5051a0a23d8a881d08723fa440c84053ab85fa0bfc6c253a997da1cb45f753a7898e4952859c043012242ca85ec18b21794e96260873d0e314e8e2589036a7431eac390539fa14a429a9cec7a30f421fe29cdcf8b15f1429685090a4a73317ac3508ed90e314d066b48d5d0e39451e2a385491b0539ee2ea86f6a3eb47d43ed4ccd9e1a4d327abc7df0f4a3d5a9bed37d199a111c3f4539594b64c8c52e4ccd8fbe33343ee93950fda0c2c187937d24ee3aec3f08d01082239ec81483310fca0c2418285f30fd210fc221844524d618d435287db1b063b5c7bc9101222e451c690919726814e5e823910aa71b17ac9c653958f921fa29c9c7c90fd14e462f29146a71f130c7e853359fce3f8c7899334a71b1cec38c537da6fa1fa29c5c58f0ff14e263ee851d096240728dbc677236d4e1e39e92eaa70b371490850298fbe1e949bdc4b7243d4df69be8699066239dc3f2537d8c220cc43f253818fba14841e58f16a70709c41399344a0271cec8094ccd8fd21f243f48635199a1fac3f493830886111478c93810fca18449be87df267e4dec3f68309060a0c34187830b26de360c2a39028a56f1f7c6c18547095e4adc77553838fd24e043f286110d3239da9c0c309060a0c341858f6ca6ff111c21f910f0fb54df6187830b0fc24dec3f687e9264e1f6c3e5910ea2e322048b8537ba4ee1fa434c937b06120c14186830b1ed94dee3f286111ced4de66d88f589a47348c2324db58f4a36d289fcb110fca1f8c57d8f8b227d4b5e27784c325ad4dde34c8460a6eb17cc6a853739e86)))) (q (q (q (ReplayFast.packedGroup 6 0x431e5328e2aa3f32dac8fc4fb38e42220438e511f963a447a8aec6c122e14e1e2609386a19b3874866523f8fd21f2c3f087df247e1fa431a87e322ba1f843ef8fb3218e1fac15287dd05a64ffc3e483370fca184408b92a5232e485434c932726b61f6c0ee8ee6a2bb1fa431a915ca13f2ccc9a8504ba0964cd698a8f890fbd45769be8e10a47f0e3c7d94fdb82d63f6a952c7dd0fc20cdc3f287df254a1fac1908fb3054a1a9430884110d3248fca0787db24ea07748ae82d326693fd62608ff4a19b38849eb4f4d883240aa722c191013a439a7c0c6291f014f963f1822527c9487651d921ca02f108433453dd8fca2c447c593dc9fa70bbc96f52a5a18e4a92893d1271fa53de67b98f78a75b1fa434c937f1ced4ff69fe8988a7ef374c9fb904e9f4b34247d2541b96fe37fa8e8d2791639447e599911ea18f4df48634ef9831a3be28d2c9891dc6261a874ce2523b538b62e991e69ceb12d473a51538992454a741ce831c5948a626492cca2e345c48e04f51897e1c629b4c7db26861aa49758fa521c64312899d13326d144b690e93b49c9b149c29487f8a42b0b7416c9030a13b21547d553d1a67a484c6e3536f8d924dba9abce2320ad41de59993549c3f2d8c85350b180e63fca7afc7a51ebd46be08b91aea18f1fa43e5888f071e1f7499386990fb6431c3f290b11cee49d4a0c8e1f0fc147e65bf8be52472383a966c7b50be64b1a984cb71170538f60c687e103c238f2899ca490fc244cc98492cc9a0f343468391f8a7a74f4c50452e3a5c62fc270bc4b51fe9431e19b8e10a52731ec63b9292a07f063c63b903e9a0733fc68190c6a0d741ac70b4ddb9bb6385a836d06b20d936ee6ed906c9d073a0c6dd5351a6a241da76ad35116b94d569a88b5aa10b42149aa4e2b94fe38aa9a9ca1526a55056a0a87eaa7f34fe48874c8999121f8a6b2cd650fcd49369ff924ca4cb49943f64d639ac61f9293dd27b0fd946269359188a6df18dc9b7537fa4ea4dfa96dc37525b5479635287e5208a1aa48f28ed4a5974b2c3f24f3199f63cc28adcc7522b53d8e8c381caa7d30ac49f453a78d8e4e9a96bc54725ad48fe91f87e8a5db465c9764dd1a08e37426f9d0471be533867b987d907c937d67b98df4996732cc67052e9a5d23f8a99ec11d2679505ea0b8f62a27f491c9324fe39fc61faa673cce717dd366e77d8d9b1d3d508e10890089c2338443e587e89b6b36d43ef4faf898e4d9a791d2eb0e421edc79751d5a3aa3d8a7e7cfcf1e4636c496d53c3a7862fb291ac7db246a3eba7e6cf59194e3f3297fca651ba53bde5f68bef0e722fbc75c92a30e663bda8edd1db25fd38a65b18b6a9f4b1f6c6858fa4a09f413c7144ee58d52503a932c3671c624d12934d0c50e413f963f084c70a8e40aa85ed2471f55387e3ef84110f4a4ada948c6a5220133363f285f3199938463f48e110fba4a4470f81d5022e061c1c792109c231f243f652918fd24a443f487c91c3e061c99387db0fd21a643f187dd022e384436986c10fd61f7c85e8411071e1d5c75d927d1de63f9493a809f013a071401c8e770fca0ce473292689c2338443ef52918f921fb2708cc271c3e061c99389730fb61fa434c8b8b0fc61f7408b8a711f0e4a6c5fe8411071e1f1c3e1888f1d7649f47798fe524ea027c04e9187038a00e4a078e770d421f9419c83291c224fe411092689c232bec4f391d7210a38449aa895d1c3a4a449a98a4120d2376c8368b110fc61f947c59073146228ec7bf8a7d1c56474c58e8b3326a241dc3f58bcd24da4bac9328a4914a22d8c772907914f2490c7149423227e498c9ab8b8316ba2dba932c5690ac6369a934c7e3064249a46f59264a797110c2228d829dcb3874948935313ce1f7497f8a651b723b944c480d7130d39ae3f28e2f1b0a08447354e1f8fd21f243f087e90fc61f7408b87ed1c3e070c01a8e970fb61aa49e593d10d821b4436787eb23ee42743ef8321242a42bc9e68ff11dae1f941ee8e4ca7a31f7c3f4888f27961f843ee87ed1c3e3a5c3ed84210fc600d40e187b5022e4f4493a912d24de06d47a88f7d0fd6131c9149184a7a31f743f68e1f1d2e1f6c3f487e127a2223c3e187c72796108435490e90f6a503c8d291d10d261f8474b87db08421aa43f1803503861ed408b929b10264f34778832125e21fac3d29229283637142da93f11d3e08849758fb7275a36c42af864904ce059c80a8173202e39128e8c7e5220217cc6f291d10cde1304720541b8fc23df47d184c7266734646c153cb871e1fb270fcafb14e243a470f93530fc2291c4f391d7210a4d545208a55226229f471591d31c2241a46ed906d184e1fb43f48f8712ba1a6470e93cb147a4ccc36086d10d9e2f3c3ef8a31071e2d8ca0d533395f629c44f391d7210a38449aa90e91c3e4d4c52090691bb641b43f08a4714aa44c453e8e2b23a6257470e93cb266629e47148b03163e41bc7a6935120ee4c9c3ed81dd184e1fb45c587e90fc61f7408b8f8725362ff486687df14623e242089053213e3d8c940935716ba41ec4478fd9036645740c7819125164cf47328dc716c62dbc5c192631b5e46b4a11923924d22dfc5b58b5716b22d346728e31049e42fa945c6990f6a1f942f98de50d4a1c848018d4b22aa35b47208d87083219ba7ecc7e90d32309c5c58f8717fa) (ReplayFast.packedGroup 6 0xd485b4cbb862e0cc418a4cc3998632eca5551599f92456498953399e8a4ce2664ccc9198252aa989c7e31ef64c4c7bb8462a8df05bca374dd39dae4aa29bec31726fa0c52874c1fd2845450e8d38a3120a638748a190e90fbe374c82793952406365c8a24e5f8982397aa5cc3671ede082c39682d0a96f186c70354b584d21f8a6a4ccfb19fa4c6c35290109a8b35146a44f859416282452d8a5d272a16547c24d499a923cf2a59c595253952c60af812f02b936469ca8d90a95f08147e35157824208a48ab53858f6e1ebc97a4d919f12480c3f08d91261636127a8c73d1ea1510ea2193851ef940ce3f687b70f6a40cc0c387e0a95b106433b866ea3bb42148eb906323ba279263ac099005a31d2a55c1651026059aa54c77f287e0a643f24e5788421ed472b54a79ed63b5c97854a5862e1e0475654a3a2764d8c8a254a189d604a496e549f8efe3c343b1521d830e1f7c518921c9d5b0c847788ead0fb952766c185ed2605526e3bf93eaa9333e746c890fe998f331c0788d84a92f39042f3863528914cde0c79336a92b1fb46e38e809fe7019c0378ff2a05f3c4c3c9902ea9271fb46e3909ca38b1f7c20691c49ffb1c145ef4dc1841237047fe4eff8fd612dc3b58efea85f1fb41b382a5285d44963b59124a923473c75d548f878e52361e98e069f47320c8dd4e938fb637140ea8e931f45522e16d815ca90b094ca4254899b6213248fd548788323a14337548584a23eb270fd2391c3e2e02a41c4211a294dbe307936ea13b1fb484e8f1ea903139c655547fa546339aa3ec1e1009205a27a2c4691b734c4c3f151a7a34e36e43ee541da83a1f927ecc7db087e1aa474c4ffb9a8243128edd1870b4206d297cd11525f13f3e3f087b906f137b63ee83cd1bd9420644b90809d6f37547b9861b00921f943528eb6a7ef4fdc3ef504f9c1a413a71bce371f9d383670691da98eb31d47fd544b9c1a512a6a9cd530fb9333667d8ccca8b7516c3f55389a7121f7298bc785262d50fe3bf943e9dcb3b943f44c7398e63f627b6c2231ed9341e6878d06a52731cc9495407a5360cf2752c7ed1d4a40c2912d2250fc13be61378ef8a083088482054379b8a50da6bcd0451af140fe639903ea1ff43fc5bb5143a286501a9aec18726b932e66408c7d2289320e6438c8322894be695881d50ec61f2c3b592f8991b336c6468cb89c8f391c7a24c95862e32526ffcdff16fe2e047c38b4f214d51c6a3887e6a8f745ec6c3514d8f6a4532a3ccd951f39331e0b28c8f198d4c663b59318a6674ccc9e48f6d0fc54cce30887e4a88f429ca234d439a864ccaa3bc53d1e2d51d686a901aa1ff2de491690fea56b343c6858781256951ce3ed8f111b0e105c7d04f1d8fb60f6c2268f1ca8e307fc80d546f808205827a9c1dd1ea551b63ee85ab229551ae0b681791b9d51a66c290b902f6373aa19c16f286533363f2877f1999519e18c9200a7333b6c0b280412731323e0b28c8f02b95196419815ea8c7103486254618ed61f7401a87e29f971f9419b80491f964aaaa2fc7dd0b46138c8df545d9b8e491488b4ef980d23be2a2dc4b70f323f02a2ccd81239e011c0b451ed8fc60c5c8f65041842a41027abcf570fbd459e3b89166a8af3c4c3cc9344a8ab2de45bb85a50b5a5142a29c38f0f923eaa760c6d10f023b02a28c67d0d0a1fe2655c6c119554e262d59388a5f71e1c97d544fa15e3f22a26c787258d398e3f58d85040e398aa25d1db276951263528ecaa3e747cc7595447970248e295cc7eb04164ae272bc6a91cad51167b99010a23344643f54cdf995a337aa21c7e10b763df2a20c119066250c2a17d42f0fd950fe3f2929b1baa3ed47e5c84b1f9532a68c381c308c132ae3c092f0996336047328ffaa71f151c9c74ffba39e3fba7fcc7e71ff23fea898ca3b2396295c8984ecf9b6213247ac52298f0e48a2651cca31d9e32c46558ffa9947328c6548ffaa6f71f7c2d5937aa87b104434c8464a8771f9435286111d6f17cc8084cf98fd21f9c34c863526421974a07532d82524cb2772c43f1dc933de67b8cf9199236141808d931d6d50e61058280a3b738748318a0127ae28f482491db0fbd4a2e7348668a7ef41349fb51d594924752673cce717d94f9e3ed807327cd40a63ef840b2051405e3549016a28b28245059145251550de73484751f5950d67179200a86705ec78b543182de010476d519186324642a17c3751ccd50b66d8871ca8574b449f953418a7a4012662ccc5200141d66f1913702c1495673493049af317d430f8fb4a8231fac3b586c1282143967559078a64b1eac8b94e5fa2ee397a9ccc0ef1b093d5e2058f56a84f44ec9688d86a8231fac259872b1e55507e3e587e89c5b1b1471651ad9a664c128dbc7b5236d3a4e21087e09aa71f7c2588fbb1aa640da98cc7eb218a3f0498c8e92a51705dc6c253bba4724eec5bf4fd981c203b49494fbf9bb24f5a694c36d01e20bd4172503ba0763bec2079230a1db43b46948fbe9e933d2491751a1a342360a940c41d0cc5378639287271bc13b9e7b980491f45447e8e9911e9b7f17d42f98dbea6b71f841ba80f91eb144161ba9104a39b1f841ba91cca54b28ec90dd21b27693db618c8f6ca28738849eb914326a54abe3ed80c7255d43a65188a3b21d21f7a90ad21517bd3e563ed80c71f29)) (q (ReplayFast.packedGroup 6 0x53e26e9c61b1ba649aa6e5d047096e1fac1b38dca9f631c647a88fb09c3b38749eb9353253e415a777ceef1cc53cce51887df25ca4ed47c48a491d4140c697a90310fd61b4c7994f1f9e261e6478f4ffb8f6e54dc7fd86649a6734cca9b553da38e163c2cb86290ff154eea509512aa731a9488855378f6e0dd4390553586de0dcc8d14e7b9aa634e46c390c51cf554ce02481dd197954c63ed8971236a389aa97cea11bb2414a8fdc1dd23f54d2e67d87e526364d2a8e5ce252395405680a86830cfe361aa96d0571d413e067c090f8aa5719148f84f599cd2107420f87db0fc2075c0c38f58aa531f7c20887a526f5549e10393c69fc33f7c4248fe0a1fb4c3c66290fca4372bec3f1907726aa46ec58c8c8326162c0c9df921a9f3f18447cf4e239c464f5c9a9929f26ad43363ee89e51f2e4332a7ece21277e44e44f24e139c2653f2a91ce1b1c4a41a48ea9522aa4b386c71290692396548a6d4d5211b514d5659a93549dab2cd476a5351966a4d42837cb331da949e693c906e9bb749e458f51d3a3a641baa5dd1d3163d38ae5338e2aa76b299c9da5085a10a28fa712d0851481386e8428e1aa34f469c7125053a34e414a710d1a71479387670e8e20a0c738748314e239c463882a72d4e51b05383670694ba9c07488470150b198e242c265dc22319754c4e15193129b8337043f3549da63652729fbce0d27ed3f463c08fd0994f329c3f451dd8f861fa29fac77f27e9538ea7187e8a9cf1904a734d499a921f92943c781250d4cde1589336a92f3444a4b50338f5e40ca749c1dd1d2531d61128c749d5b0c5c7564e679cce1fb26d0c2911b414a063549280999b33f46664e2d8c6e38b2639c12318e54b5668492d4a9fb41a4a7e4e199c3229c48ee8a411bb64f645189130aa474f646ed54fda9fa376aa8fc6152a3d54867119062aa3f0f7479851d58fc2291c7c494de99834e5465c92d11981477670d8a4120d15476a8e91dd0f961fa28eed1dd14e247546dd551d8fd21f243f651d59c3641a45188a3ea66b04540798166a09b413499a54b19fe6361295ecd1b25793f466ea929b02be20cc9435111a9b244428f9cddf208a47caa61c1e50532530a954d04725523f443f08db103c252c299ad33523a94f9e3ed804927cd3e0e91594031f063d3a699cd332189546e3ed809303ae4aba7adc5a9203d519619b80f923c6078402494649f733e4401a8fb8a9ff53fc3f654d9a9b240429eed3dd1eb64f3a850d275088e06caa02d3cf280a4ca48504da385320cd46d154719f3a467a846cda508164234a3851e380920cdc8f15519a2ea346c7d04def995a37bc80d55178fb61aa46d955159b0200bc6584ca78d42329aa89c6c11e654bce3da92f2aa231e6484e550f850e0a0c94b4e19a10a475c8318e1913c93de60b38f7902c9543611181271975542e0248e8ca91b0f14a46540da81a1f6a701d12f1c0636028bad17508cd54268c3859f0371541e3db87af1d4954161c88e82aa0726244c3922b0932402a96acd1125a947ee02491faa16344bc8584dcf8fba1dac6e75501a8ca0572a7fc2b329994e6e58887e520de41cc9cd91d2a9fb44c49ec54fb822e4d6aa7cc7c90fd93f6e8e792dc9ccf3c7c42b8e669cff39a473f4cc38fba330c7ed54f78be24c0aa3cd47921fd4b2e3f285f30f0e4b2aa28d45116ed41c63f28d131a9147c62f991f09b4307141c483251b4141be837907126522c728ecd1d90fb5456e8ad91130d823542a7aca3122614bee2f992faa0af387482b54f3a01a43548c751e381f2478a899d13327694876538921d276953c6915940327b63d3aa77ca0127ad53b690e8e2a9f6f3edc3f551af830e46ba925c2a524953a767888e9ca9d707440ec87f6992b32543f154e98e36226438c54e78d4a17b433154838fd612d46ab85910b1647247e0518999fe1f6c2df91890d52520aa72c5e30ba24c0aa71c6991ced53860998168a9bf295453454dd8e7e1d043fc54db8b6e17143fc52ad897a4ab2650c7ed030e53326d9c7db0b7e36ca91cc6c10f021c7a6fecf071ed9528e96894a29e371f740b780331e353e4e3f180971e1238fc0ff90d0a9170b64a45507f8da636c416d871a9a9f1e046a74cc7a18a3eca653c695281d4d6e077816b295545be394872b22dd47363ed84171f5234fc33254c18f961fa2a30d4611de253043f14c8f8fc203e464791cd26b6329c663519f962249e458e906f233e3aac9aa8b6f20fe490c8438b8324c647f45f28bf51e423afc7418f931bfa2fc45f18bd324722dfc6508b6aa5571f9410a92aaa9130124a4454d99a42400aa6bc6a9229947162d091c4a9ab361c87c84190afd534e260872b0d821c6aa68c04901ea533e19b815ca8531fb47e08f2b1e2650a43f354c1a65e5302940c645250153363f683751d49508e0fd9422a99705cc29a87dca9932ddc1428b78a98f3dcc6d8851b23f553161b994c38672368aa35d46b252e1fdc0be8dcea95f097ca5754c19de251847f854bf8ef61d949784fc38fb612343518fa89f6f3edc43d8fc299432c0c65054bd896e142aa5dca3127ed435e86b87e2a50f4a6c9434ca1a7ba2d5a644c7e70fc6082c4298c891942413e64d901aa8a351445bc53438f024d0a66dccdb19163602660d30b1f06480aa26cf51097e51347f35313862e45b285bc7e30526) (ReplayFast.packedGroup 6 0x9b413791cf1caa37043e6924a9b570a941b387db012640d43db837506e20b541b68dab09ce04a4abe4dab8fc20a943bf861106ce1f6ca89930f1de20c7418f92f10f861f1ca298dab0e1a3e048cb92b29b831f942f986a50fb61ed476591f327ae54e406380a51b2a37046c2524b86ce1f8471e924b04da52428cccb57223a2dac931923b23324b1484391489d7f2f3c75f553daa7a18ac8e3543986ce50e2777c7eb06423bba8f4c7eb06ce47a2ae2c7cb0fd1561663a87e71c625612ae1c12318ea1f9c9098e312b06473aae0ce6925b156fe38a914caa9317ccaa455bda74a4442736cdd929dd4d2e5e787eb16d63e54931934b263a2f4c845923b20ba2de4741868720be4a7473655bba0be3a0a80dc7e70526406a6d4ce231bb236a2adcc68725a156de7b3905e9d7f2f4c9a55149a0ba2fd48a48e82a433417493192191d054526790905ea433486482f534b979e1fac9a591491e42417c7418ebf288b422c8fe8e8917bd42265e9934a9d532bec8e95059a0b22e0475450ada15a2fca707ce0f211146267078be6a3fb47f4844534ba3fa2f9a7cacb71170941f65b7907ca0d32dbc5c24e1b9c3641a282ecc2720b941866139060a0bf309c82f4fa79b4a3e9aa58c09d29614abe9578f94a8eb3caca3a53b78da64edaa7bd4f71b0556be76d95aea4ff111493f4d5baa9e356aad9c60d2b655626ac487e6a98b078ca625565aaca1f7a65fccbf0fc133f667e934a9f3f3e7c3f250b1813a42c267dccfb19fa4622824ce2120913f867f087eaa34f38848d3533782364cdaa4bcd0b292d31d66388c749c4338747104f959f2a555c8229444a5a74b44a254d63a9b2358c6c353d78fb6032401f91f29b5336a49eb4d538be63c346a992d2ab6b3aac83d4ffb9f3a14c47fd4d538d4a1fa269cd10b1a72354c6c3543ba8761f92ad9c6a50bda189aad8c37103ca368aad7c16302c236c46e28f7c9c7b1f8407c8e3ca3bf3be48ef5475a8ea3f027d1d13b1f4556b6a839280ab5734b47de5307807e059a9a9c7e30fba0c849a99306aac7558c3f553a19312469477d93a0a5470dcca61547fa8fe125c95153399e224ce2aadd5a72ab5455e02191569cf7442c73d558d8c221f8ca8687e4a60f4c1c6c255979a22398e73193149cc33dcc1f08e60a54b28c495255a9ab524f3a7dfd06314023efc71395972b1956a6a819416a587569c9f152d1a2764b4496155a79312127c4c34c85807e3b1a706ce2f1fae36129eecb0516324f728a1d1431c194b5652e92d514b5321e6438c8525cd34466878d11259d569663e8c7f25cd450e9689142ab472becab54fbf9f7e3872961d2c3228953b671294f529d9440e6139102a657484c94f53c1a782361a948d2910fc942de3f180350526082c85b884b2655532ea6593c0ab43565c52853478efe4d1aacfc7b5083e54aaa9fc7dd13ca44eca9f559d9da63ccaa58d53329613556a028b56a19f1f843da90cea37b3dcc6d8851b2379351e6a38d54ab3736c4a8055998f961fa2aa9ca492aa5394e72990431e5d352e2f9877f0e42352c6f255979c4237649df559585564df2ab4c9711c461f6c8da93012acf54848e5956722721f744f28e212ad13cfe87c8f3ea6331fac36093189a8b351469c8d86ab27553ca9c55919e3e3f02ac7c7cb0fd1559e9df9566a3db1f9c1b391ecab1b294499455879b2a561a715cd9502ee150279fcf3f1b0d3b569e78ed49eeb3b7498254759f6e3c4ca3a54218fda0d9ca104ded85ae4b7a700ce011bd94a369468f74aacf292452895671c553fee7fd8f9cab1753a46d88fd0ab13082c1b38cacab0f0a246c25585a53e560e3f3829300d2406aac0cda51ee955fe5bb828b16f14ca69728cc11e6550ae65c942aaacb2924ab287e0aad72c0cab5521b94921f8457d92f724364ca489d8f33160555f616e82e102b9346e68f8d1b1e2d33769358c95a9ca361a8f6c7e70fc6082c7fb91ed192a32b466e5553a77e554aabdd3bf1da555e61449144aaef15ac2b686629ff714cca285269a25649a2699cd331ff5558668e9560aaeb471466355739a3e346c7de557192e611dc4b8556f806a3d129cfd39f215555b63cf8fc0aad7376c9945565946243c4ab25569949229443f090c71c563304ab3ca311d4155967998cc125c948be206922eaac70ac488c55619a3611a27fbc7e704160d9c7fb4da78812369a80dc7e704160d9c80d555f85be0b8ca80555da98229c2aadc9731c4628c451d8a510fbe1f6c8a192ff2ab3500c9f14cbf830e32faaabc7db00e2031c75955558fd6491c7f35467a8ce1f8a7d1d053262a2bec3f190a51f4637729dbc2ab05664edc3f55355a14a4c2c9ca92e699cf390473f52a3a5463ae424e8ce6a33b41dc8ce9354aaa729447994caf8fb61f840388caeaaa31f942f794d8aa9f191c3f4543b8efe50eaaa6d22b22893f5e0b780411fad552e8ea8a33226152ee58194baa38b47143ef4cbb855632ea657ccaf24795526357914caa8f4c5466094169ec32c147b055459b8a16ec0d94f5d8f921fa26f9cdf31ec63d740e65539aa721f92aa1d0af1fd552bea5787e2aa830cdca9955119e265442967d2cf0fc63e2c3f252e7a5ce1f8aa9fd3571d41398ea518ea0a65341dc9aa932916314a7e63a8d80a4ff186c93f53538fc6097c1038f7a99df411c67754f9830e))) (q (q (ReplayFast.packedGroup 6 0x544c5e78b8b16c63e1c4b989e51c46386453895211c4a28c489893d91d5238c45a68eab20f2490c2f98f1517fa4abc3f285f30f6a02ac8f952af8fc229249578ec313ca388c51d8a512a42389489893d9161e1f9468692d520164b94ad1911d24c63afc91d8b6b16ae4f3c58c8afb16053b0eae287db012607740dc87e50efe18449e385f30d4a5364a1d8f7319ce02ac761510d8fd61b0499687e89aa7395473e9211230e1f848cb87b51a02354c9d18d6b0fd14e8e2c193a299af1f942f986a529b23c543ed8093030e371c1a7834d0fc2336466b9033289244348f986791b2a38eca5a8fe905d656f295cd2b92b8a1f6c74b93c7030e1f843da87e5232e1f743bf8f2d0be61fa4a1d9291292e18d4690953921f212c42d59036a5731f8c97a93c7257257143ed809303ba06e40e093850fca3cb43bf85f3278e0d7c3f4943b252218d4a9c8f7323e236548f98e691c76033405380a92246081ca5a8cf324ce3fb295cd3850fca3cb43bf85f3213a49846a587e91ad718d4a9c4d398fba3dac3b58d38a78f4f1cae287db01260774727838d222e06446b592b89e9b3d346c350b38eba1d5438b4f9b8fb6024c14b80cd246535ae9e395c5071a049c6b587db1d2e1f743b584b70126445c0c881dd1c9e3e6c73e87e129120cc472a91870fce1ed43f190b305264a7c99581ff1c623c1ca1191b92226456c36087170e3654cc92887551e9135aeae293c70fb6024c1c69117032207747278d6b25731fac15587e706ce1f8c85982931c7e4ae471891ec9a4f349cad54d6ba78e1f6c6b587e6a0e340446a192c69ad71f942f995c501260774727838d222e06443f481271cfa1f84acf91971caa3a5c3ee877f0ed61f8c8598dc71c623c1c6c78d6b249241c493955b797ea2fc483095b69ad71f943528611071a13b427487551ed6485c80194d9083e35ac33190f91c8e3ceaadbd5b72a094f1e3f487c92b8a4f1c3ed87e9012641a475387eb0d821f6c9e395c51d2e1f745e687e912e607740498129024604949968dd52aae37044f287dd0ed632ac4fc935727ea1f945b18ef50fce3be425b8bfd169e54847118e2514e2461c0d79273221628c470c8f91226228ec5c593d929962f7c3f18afb052639948ef94af23724514a3c959d233d37063e691a8a0d31f3475d5219a23a4862a65d0bb19414f1e3f487cd169e571453889732a421f6c74b89e51c4638948ea93d92a46077404993c71caa28c451d912d24f23aac8c38b6329963a9c3f58ef50fc21f743b584b7179a1fa45fe87e72422063c0c88b8b0fc62bec1498e65253e55ac6c7921303fe41f45ef91b92486421c82e8e8320be3c845fa931d24c64474834947916d6442c5ab8f6b2b3e4eba9e3c7e90f9a2d3cae28a7112e654843ed8e9713ca388ca918e2523aa4f643f48ea70fd61f743b5812927ea4e6c75586c1265a1df43bb87e7024604947188b6329963bd425b8bcd17fa024c5188a3b225a568c83e93c716c61fac3608ef50fba1dac25b8bcd169e06ac9d78b5717162dac9218f9524c647f482e8e8320be3c845fa8ffd26394f1e81c81911b8e2e2c3f18afb0526399490981ff17be46e4a2ad19f28f251548854ffd97be3ff4a888fc0a9973a9c3f586c12b8a1f6c74b87e10fba1dac3f481dd01261f943bf93f5262e4cb42768e55230e1f943bf86110fba3404360876b096e1ed4a1d85f30d4a485c7b99573222249a4a658ec69b5736ac9e34ea78fd21f2475387e29b570a0c14387f6ab8319b498290452b813a9e3f495c50fb6024c7538dab0f9a3aea6d5d5c50fb607740498ea71caa36ac6e08c7500921f9c3f4917d04da371c3e69210a2fb1f9c105829306ce1f6c0498ff72b06562493d917d19da377c75982991be23f3c84883809d4f1f9c1b38dab18ea048c7189585055e1fa43e693451b5657140919585055e1f9c63a8e3116c62d3c4b995210fb63a5c4f28e231c4a29c45188e1322624f643ee87e9041604a480d82931fee5624ac1927b1b1e088485f91131d4e4e6c7558b11147644b48e8919d20fa1f847c48a4721d245145c58dc117be2ff43e691b9275e4f0c5ab8b6b1f2a498c6d7934b210e1dac655905d13f23a0c9ab905f1d423c8498a8bf519ca511c9624cdf8ed6459c66f4ea78f6e1f6c024829301261a94308877f049a4b6475391f51cd2028c8f8952b1dfa529c347948e9b8301243f3820b05263a5c3ee81dd01260cdcae192131caa56148c394d101ea40fc2738169208e14947dd8dd122ce4cbc77e4dab8fce0a4c1b387e92b8a1f6c0ee80930fca50ec308877f1ee636ac323826d04de473c72a8dc10fc21f3475d4dab9b561fa4a1d8f730fce082c14983672b8a1f6c74b87dd03ba024c7fb95832b12561c3f286a50efe18442f994d928763dcc1b38129024a544c93d924723ea33cc847818728a5561e72a917d1d6639a4ac391870fd21f94352877f0c2217cca6c943b1ee61f9c105829306ce57143ed8e970fba07740498d010f6a3704a95930529ce485c76e8f6b1b1241c4a6993a5248e4932ac3c7e10f9a3aea8fac7b70fb607740498ea723ea032473486652b0e3b72847cced04160d9c3ed80931f9e0dfc8478df122463b0c67180c90196499c87e4dab8fd21f94352877f0c2217cca6c929128763dcc3f3829306ce57143ed8e970fba07740498dab0c8e) (ReplayFast.packedGroup 6 0x2f7c6a987e90c6a3e6c79787b729863cdc843905d1d06417c7908bf5263a498c88e956b25ca4f8405580af015a3f1412392329e5f17cc0e381870fb601240ee809323e237948f98e691e5e02a405392d92a6a091c8654ebf96224bdc83b911d24c63afc98e923b21162dac82e8b571d064ebc82f92e51e42296c52e94b317e938ee3ed95c51aa631d43f487c9024644343f591030fc23be45a691a9038e3a5c049818712e627947118a3121ba4a7c5ef8bcf1716049c5fe8129111e3e2c53895211c4a44c49ec93c71c323e1c5b18f9b1c7657143ed8e970126440c3f0818712e627947118a311476292452890dd23524a7c5ef910d179e1fac6a98c7502462e2c0938bfd02521fa444787c70f861f2453895211c4a44c49ec93c70c6a38647c38b631f361a943bf87630da650945a691990f6e40cc37c94c31c724d245f78d9d15f6474c75590792486421c82e8e8320be3c845fa931d24c64474ab592e525aa4e2c34c94e31a0e116c9b94e3b96224e6c7559079248638ec3db94c31e6e421c82e8e8320be3c845fa931d24c6447483b8afb25ed38ee6a987db2b8a31d45c593c71f0e2d8c77c8b4d1d5641e49218f8b14e225cc74b89e51c465484712809303ba28c489893d90fd218d40248e3b15f6447a9b9c67126e546662f986350fb601240ee809323e247cc73492d9048e090c8cc5103a53e2f7c8868bcf0fd6354c3ed95c518ea048c5c5812717fa1fa43e48f8b14e225cc74b89e51c465484712809303ba28c489893d9147638649e38f8716c601243ee87b52206459c3b387470e922bec8e9906f0f6a1f1c3e186350fb61a942f991f11e1e52b49b38d4b21d647cc9ac86750ce23dc42b58ee121e541be58892f7213e41e4921906f1aa61f6cae28c7517164f1c7c38b631f1625cc74b89e51c46386453895211c4a024c0ee8a3122624f6457d91d316224bdc84f9079248628ec3f486351f36071c0e080ab246648f494582990cf23cdca1c506fa35240e489681911b8e4ebc7329247040241bc7bb911d24c63afc91d8b6b16ae2d341498e3123d2402411f8ca4a2071ed494f8bdf221a2f3c3f58d530fb657140918b8b024e2ff409487e9111e1f247c58a7112e63a5c4f28e232a42389404981dd146244c49ec8a3b278e18d470c8f8716c6012488187b52b8a1f6c74b87dd1a024a7c5ef910d179e1fac6a98c7502462e2c0938bfd02521fa43e48a7112e6279471195211c4a024c0ee8a3122624f6451d93c70c6a38647c38b630092567c2f991f1295a527c8f98e690da6031c96c929d048e09341219199235240e48968dc724f208048048e31169a3aac83c9243210e4174741905f1e422fd498e9263223a2becab5510396224e6c64c91a9225a474484f9079248638ec931911d275e41ba71dcbfd0fb64c74845905d1d06417c7908bf517da2fbc17e82ff1c7647cc88187010ec532664b995c50fb63a5c4f28e231c3229c4a908e2501260774518913127b24e6c58887b51aa631d45c58f8b14764f1c3f486351f0e2d8c7cd81c7038202ac919923d25160a6433c8f3715f64bdc84f9079248650e6843905d1d06417c7908bf5263a498c88e907720de2d349d782931c6250e48968c9928413be677c913ea5171f6c0ee9233247a411494551998152029c865529fa21a1facae281231aa63e6c3ed8093066e56c4152929f221a1fa43e487b523321ed4ae287db1d2e1f74680910d0fd60a946a995b1066e04a409387e90f8e1f0c63a93c70c6a3e6c02481dd01261a94acf85f323e23c3ca5693d723e639a433a86710cf2031c06780cb25b23c2c123824d0486549c6c28d9501e234a494292671dc2441c3b391091eee44842d28201203e371c2d981b92252057a883c7dd293e441c1e38ed6a33325ccae287db1d2e27947118e1914e254847128093146244c49ec939b16222f3c6a981231716049c5fe8f8b14764f1c7c38b6323324f1cae287db1d2e25cc4f28e231c3229c4a908e2501260774518913127b24e6c58887eb054a354cad88337179e31d40918b8b024e2ff47c58a3b0fd218d47c38b631f3601240e381c1035643ec69c8b4d1d5641e49218afb25ee41dc88e92631d7e48ec5b58b57275e44b488285f5257146668d49039225a06448e8932b213e2d3483c95a3248644749318ebf24762dac9d78b56a53f1f8471e81872352437494f81c7042a43ec88252b9815647ca894c175225144366a987db2b8a31d40918b8b024e2ff409487e9111e1f1c3e187c91f1629c44b98e9713ca388ca908e25012628c489893d9278e18d470c8f8716c61f7425b876b25de544c77a86c127ea27e43bb8b1127364d5c88692b917be54a43f0956523a2427c83c91991df244fc79586ff0e0257028cccb4d20ee4ebc8cc52b98e1e1c4cae0510d8fba3dc42d28e5d1f7534e61b38e312139354e1c78d529eaf4dbc3ee84b70f4a3d5c69c4e7b8fba12dc3d286c10ed639eaa56c5f30d4a52b2881c70b0df62f7c5f791029aa757143ed809303ba4f1c74b87dd1aa6049c88b8e551cfa465c8c387e127461ed43f285f30fd218d43bf86112a71354e3f285f3278e57143ed8e97012607743ee877f1aa61f943bf95c50fb63a5c3ee910d0f921fa2886d10d0fc657143ed8e970fba024c0ee93c70fca1dfc09292b902461fa4308943b1ee64a4466b81b90252)) (q (ReplayFast.packedGroup 6 0x397c80b8f6b228e35c42da8fa71d3e51d29f8ce192b8a1f9c3f487c70d821f7425b876b0fc60a4cae18d53071e56fc04c809720362f3457d8a7113ca475c04989711c4638948ea93d90fc234043da84212a462e2c40e9275111e1f243548b4f16c64fc470c87e70fba1f8cae18d53071e56fc04c809720361f843da8421232e36dc2d58edca7e34fc490981ff04422f7c8dc8a31147644b4a2a81271e0e06eca219429222637142608729239a43b29f8d5c51aa61f8421087e90d52473c9f88dc51cbe46ac90b54558fba12dc77a8bfd27ea40f4a2a501b8fc234043da84210fce1fa44478367248e406ca298da5232e371c8ca8db71b1e3dac81855bf9aa61f8421095c5012e207404987e924ea1aa4aa7826d1cbe473c6e293f0ab8727948eb87dd1c3257143f387e9111e1f1c3e187c9071e354c5a78b6314e2570c5ef95bf03aa061c8d894a11d7643749e390392a122ff40928a311c62071ca129085207a362c52487e315f6560ca8e87eb179a3bd4a9d84b70ed6460c89292ef22163ee44fc8ffb191a1ca437f8701218a480c20b94df260a4f645c58e85233e3d94972931f14a1362e0c3838f0fba52843f4888f284a40f40e38e310f8e1f0c3e486a908421ed46808d8b0fd654ec25b876b24e644948858f91191a1c0439390c5229a4c146ba8e85242e1a3c2da8d13090932363f182930fd63f047db947528ae3c7c86a8069191a54d47e34d8ba8424bd40cb8d8aab7f1f743f48d530fc23404adf8d89242e395c9118d82ab7f1f743f08d010f6a354c2108e192b8a1f9c3f4888f071e1f8cadf87e70fc60a4c3ee87e11a021ed4ae18bdf1c3257143f4888f1aa6049c0948123106e38c4ac281ff044246e4ac487e304421f9c14981ff23722d3c57d951d14e227948eb838f146242148ea93d923a63aac5fe8f8b0fba1f8468087e9111e1f0c3e48b631dea1b0425b876b265a4fd481e8b1125ee41dc83e93db0fc608843f381ff0fd23ac48d592169d63465c3f087b50842535c75891130e220d2c7be92a123de19f486f53dbaa12442ca3c911d20522f34841908720ba3a0c82f8f2117ea4c745c59262ab131facac482af21d24f6c81855858fce57140918e31106e04a409387e305261f843da8d5308421f7470c87e9111e1f1c3e1838f1b8e56148e79039284a54243f58069224a40f48a584b70ed64cb4a3a8d250e02431438193051caa3df2adfd5bf0fd61b049089197031e06446e38db71c6239946c781ff211a3dac8d08edd230e06dc937928f27f6153c77f5545a1be1212846d195250242341a591129dbb1f8c0c781911cca1f9c6e381ff1c621f743f5876b096e34043f4910b1dba46ac90b4edd8842535c75891131dba0d2c8f752118ed61f8468084210d52571481c92112a8a07748c286450c82485c7b58d1524e540a61b382af28a540c611087e703fe363c14984211fee406c1578da52226465481893049cab16d474251858fc210843549184ab7f1f9c1b387e11a021ed46a984211c321fa44478293041656fc6c7826d055e08847fb94532226465c94093051b6e3dac81855bf8fce0d9c6a987e108420e3c70c95c50fd21aa46e395852422551415881dd28a6553c8c25031a3423b728c2ce57230a397e3f087b51cbe3df2ae1c7dd2b8a1f9c3f4888f0f920e3cae181d5030e46c41ba94a119423aec9e386d3054a049471887eb2a2240c425b876b0e0a3f02ae1c7dd1c321f9c3f487c9071e354c35487e108421ed43f18c750526484cae18dc70fd61b0425b876b2b7e510c38a8709229a3f043239510ab7f1fac25b81270246473c9968e3100d21c14a3a55c38fce0d9c3f087b51aa6108470c87e90d52484cae18dc72926510caa795bea1bf16d42e087f89fcb190c323942ea5c73d9cadd554d9d425534a9753a9a75251e49715219a10e526490c50eda1da361a70cce190fc556ee83095ba9c3338649938d529c33571470c87e103aa061c7f287dd022e0e3c9084fe5ab8a38643f08187236207543f287e90f92460c3f5838f2b07061c0ea87e724224f1c0928e312b0650828c1c77f0d824cb41c792109c331f943f486111aa61abcae28421199a17cc3bf91012a921ed470c921729b2460c3ee90f903863f941c791ae9d271abc22783dd1d253866aa48d01242d46563229194a34346148d053c78246063c9084d53871e1f8cae28d5318ea4f1c3f486350fb6024c0ee8e970fba1f0c3e38e1921be395473e9211230e071c3f09197031e06446e387b51cca363c81487eb248e08047cd91670ece3ddc95f923325160a647b891a319de37227cdcd531c3257143ed8e97278e024c0ee8e55230e39f43f09211232e31d46e38d8f20521fac65d8bfd0322491c5e7818f1cca1f749d187b5038e437c3f487c90c6a3e6c64c87b5230e525c7ab91990fd5326664c8d8f0fc2488c7b54c9999322f7cad890fb20824aac1a690451fc24e5c95d50298fba40a47b58e7a9c3357146a987e90f923e2c63a8a7112e61f6c74b89e51c4654847128a3122624f6451d8e19278e3e1c5b187dd024e048c5fe8b8b221a1fac5e7929f17be440c3f08a492a36294477c8b4d1c76459c3a48afb23a63aac83c92431d7e4f1c7c38b6312e657143ed8e9713ca388c70c8a712a4238940498a3122624f6457d91d31d5641e492191a9038e28ec528818721ba) (ReplayFast.packedGroup 6 0x501624d9004ab5348ec5b58b572b52501282ccb6320b151de3ee83cb28ed3e8e5878fa30fc9325693590e31d923252a51d4a3282d3c964ae92e5276a3c946af5355961e505c9aa8ddc9f473e8c6ee54bd8b5652f26f1c7e70822378c9c08e429bcf162c6f34dab840a36aa897d12f1fb53e3619b8f8d1dce3d52701d33d1c05495e3ee85ab24ad3bbe9158eee9bfb430470152c3a5864c528acc3c921c146461119190a2af027c8ab536d8fc64f849b693e3040a12248ac54bd8a420f2ca5e5515822e53449229514a4af13b492b50a38fc2291c7c490a2aa9b13043da872b0efe1b048b4535f8fb61abc243935ea38710348e1552d93f254b2a9fd53f1b2e553289dcc8322763e0a8e6c5b50b823a1287bc41521ed461669191750b4e12749ce559da4ee111c775512f907a457c897555992ba1f6c4b891b520a554be4fc87db236a54baa96d1392a59562eac58fb29b7b12246de5133949225744f38e1d147629443f087dd25ca44cc7118e151a165562aadc9731492257482b8a311d421f84aad93f6a3c7473c8f154a3990e3444a51537788224ddaa77c9730fb632e4a774f8592ba3e129e9c40d09321192a04d1751b723ae49f9840d02de50242324f859f0a4f4cace54719c422942a4fc32928f936361708d8ca34304f44f34d579aae3ca287ad277087e43d2768c43f22a242826fdcdfb0fb543de206848721ed55764ae906313f239b4a9887db236a25c4a7e8a512aba4b929cec7e71ee24e726aecd671aba3b42846d2251b0d3e4e08b81dd214239da995cd3f0cd1354e0ee91cf03653e16ace8f971f0a279c6a952258fc210642c292249b6f1b346a554d58f6a13242dc94d4990b045c64255bfa48a0774873539da73a401a9e9c989130e48ac24c93d2a8870d9c13a924e9d2f49dc21e91149f2b42eca664e1fa152387a714ce291f294d963959364a1c71f6c35490e2a2df491488750df8e4a1c9c86f916e9ddf500c777552f92ba25c4a98952ea6fb0804156937c9e1b352c7d78f0d1ac5397672e8f70aa7f27944ae953f1d2d4e7e1eb86269bf712246fd530782de4c1a83fd07f02b9357e8d290529f9b1f8407c81d506ea3f327ebc0331fad54361c6950c9c47388c51d895d14a24b949da92d51d2d5436155950ca5fb421470d4ed99312261c7a784a11db135866b092fd1abd42b620b8e989f5b092c1238faca02746947134d5f8bd6357c809553192ba54c2971c7e90c6a1a64993940f0fb649d4a0c5521a47654845e992e317c64ea485695a5273d434658787e527b24bdcad1907725ca4b548dd53579d9a361a63ad47f13114f769ee8b56a16f3d3c6ee5503aa064132a77d403209946265ea9188a817500cad39478aa433bd45fa4ddd95f6377274bcf4f20a5501e3e487e89db3128c76c4e199c321fb43e487e8990b05bc0ee8c8499d3059c0ae8ce9280d398e6c88e62a7bb4f743f154d183ba53428ebc885203957163e487eca95b18d4a565149a63a2ff48a44ee79b8a3b9a94cc6a9253152b63da94aca9031daca404d53a34e4b92736ce6d1c393c865fe8f209c3338649938d52ab2f321cacb4f6797ea3d9a72bc6411cad42f61b390bc9c33354c70c95c50fce1fa43548b4f16c629c41c787c923ae44e474b8117038625c48d795210fc2502c21087b513f253bc712952323aa4f643f18afb216e31d48e987eb179a3aac77a935723ae38643f390b70fd61b04ae287e318ea44e474b89712a42354c1c781c3235e502c4fc94ef0fc21ed421081170fd2223c3548d010ed6434493a8097288657146a98e1923ae3a5c08b838f038646bc89c89712a42502c4fc94ef0fc631d48688b8b0fce56fc04b90b70fd61dac3f08d010d823bd45e6829315f629c471291d527b2548c3da84210fd2223c5a78b63232e063c90e8dc71b6e39949958f931b1e07fc8468bdf17fa3dac8d0949f28e1510e0dd94431b8a13048c286450c823dac8e68dfd2a254d5e4f39357277e44b4ab5907d1c1649d404b8b8b2486330c0dd94431b8a13042638e5f22ee485c7ce8e93223a4ebc9318b5723fa2dac91d8bd323122fd4add8f211bfa2ff2661d5c51716025c70c90b70fd63bd45e687e30526070c8d787e10f6a354c210940b022e2d8c8cb818f036236dc7c98bfd1985382e3f586c10526571470c8c75038646bc3f087b51aa6108408b8e970fd21aa4705926f1b86465c7be8d8f03fe131c8fb946122ee3a8a8e6d1770e221c0c98291cd1ce23eda751c7eb0fc21ed42108ea327f643142f58fb71ace4c12868c7e7216e1fac3b587e11a021b0477a8bcd0fc60a4c57d8a7112e2548471291d527b2548c3da842103861fa4447838f169e2d8c705926f1b86465c90e91851b1e07fc11092131b6e19148688bdf1ed64684a4f8b8b17fa51c2661d32b19862f7c90c51d79c3257143f387e9111e1f1c3e4838f169e2d8c53887dd13ca475cae180930132207404b8b8b12e2388c712901b03aa061c8d894cb278e50940dd8bdf1e1244fc0948d8f0fd62f3425b876b25de27e49ab87e315f60a4c73281ff2a3a28c48dc913127b25154ab292232356492280dd5c3012e02643ee838f0fce38646a995bf0fc6406c3f58d531c321f74ae18099012e1f9c1c795bf0fc6406c14987e11a021ed421080930fd249d43e387c30d521b0425b876b27e213b490b8e57281e))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf148c25041a80e1fb43ee87e31f421f6ca6e933d1952371c6c787e9030e1f849118e090f6a3a7c3f58201031e0644732924706421e0482090e9088a4f2c76b934f271e4cec88950e9a0823e843ed94070fda1f9ca6e94830fd218d465487dd0fc64cf46e381870fc2488c3da84111c662d347c38b6312ba418c53889e71c3a548c90e8e252a964f6493c90e51d3e1fac100923f1f1228c40c781911cca491c5238bcf1f1625cc87487b51b1e1f9c31a878119b2503c67c90450d4a4d3c75b8fb4a1d343a488994f11d82414c93593151bb641dc88e90831e013e1636893ca9e032e2c73b93bba4c62c4479093bd277541063f38fa10fb6501c3f694dd169a3e1c5b1895d20c629c44f38e1d1952061ca91921d1c4a552c9ec927921ca1f743f1933d1b8e1f847c48e9f0fd628c40c89247148e2f3c7c5897320822e2c1a692431dde414c98a8ddb20ee44749318f2124762dac9dc8afb1ec132a63f487e70c6a1f743f18e9f0fd60c847d087db280e1fb4a6e9483267a32a478090e71c8a49dc8979245248e3994a078201208a3e147898fd51f56384466c80491f693e1674f8bcf1f421f6c3ee8f0121ce2e2c5a687e71f0e2d8c8978b110fc653747c58a7112ba418c4f38e1d1c4a501c3f68ca9248a28c4709907321ca490c89893d929061fa431a9277281e41147228e6512e61044719922b1c2a3e14ad1911d24c63c8491d8b6b27722bec89e4f019f4207743ed4fd59e261fac75782a505aa3f9a8ffcafb23fe2daa654c7e90fce1f743f18e9f0fd60c847d087db280e1fb4a41841102364cdc071927d03ba42846548db902a63f5270bd2631c2d3a7e3f487e72906104436087a51cf23a7c26492d7279618d491187c7264219c433a90c91c123c0465594bf0f861b6c9b08e4d1a46390a74fd4070fda0e3c3ee8fa10fb6501c3f687e10fce3bd4a6e8b4d1d3e2d8c7c392e3208a28c4538895d13ce3874831952523964f649cd90e50fc63e2c5888afb25ee41dc88e87dd0fb61fb43f08b8b24c636bc0eb8e4512e644cc89e93b916d648ec707905d1d06417c7bf9089258a2f345ef8e0304424aaa74fc7ed0fc2506489787e6a9bb501c3f6838f0fd21f9c31a94dd232e3a7c3f287e91d121f1c26486110fce1a643c084112b3e1ed42f9941d25223b5c7878d6b0f8645a433890cf1af616cc9ce54dd8fca1fa430887e70d321f747d08f930fb53a7e3f287e7280e1fb43ee8fa10fb644bca0c4e89a80e1fb41c78fa10fb61f84a0387ed0fca1f743f3912f2831385e91d8f20a7bb2c3c9ee4f218fd62f3c79054838d321fa2726c7eb1c9a520c70b4f019e0232aa790d089288a4174741905f1efe3c847448bdf22693e8699387e6a2931fac5e68ef5229147662f983e10d5e47647d08dc50b8a16dc74f8f229d5f1e947578e389ef736e47bd51ff9ec24ee2960c7dd0ed6139c96050b1a5ee44f476a909f29ce490c5a790871f0e42c2952d3e32549539e9dc92d31c52539a967cc95210e4c5482e8a5b14ba4b547418595259e47fa64acddb2b464b4c921908720ba3a0c82f8f7f263a498c7148afb1aa93cfe2d584b71e7d56866d495a09e3343e46c384bd0afd3f0e3ed84211fb2122c21f85bf1f861f1c67d922325ae3c6464a87c329ba4ab2969cb6326a147fe9dc905f1c5247faa88c7df081a470c8cb9510a9cf490ca735149a10e4522a73d08729cd4f1697b9077223a420c843905d1d06417c7bf931d24c6506c5c68b6b0f964ee453893c4a9fb376c83b911d24c636bc9de93b916d648ec962908b20ba53f4741506da0c636a47128e1b1c4241b49ec91d321ca3aac5bb8b79245a55ac34392d2a8df1f6ca4c90ff1a1251bc7eb8dc5091e3ea27ebd22d28f238bc7eb54fda0be3bd47bf51ffa3fe3dfa79fceff1e7d42c688e94e7a0ba498c741931d20cb3dfc82f4c959f4a32543ed53f7a7ee41345829064a9a3048ca684e6da0c639b2790cbf71e4141865fa90609eff2fd4790507d97aa2f8a6edcb051bb541765fe905ca13f427c83e5351a6a241f2755ceab20f941e684f9078a0f7427c83d4e219c423dfa9dfd3bf1efd4f3e9e78b58a6374c6ca735409a8121f7286fd0df0fb553562a294d49f2b3e543f6513fa27e1fb285ed0bd0fd934e669c87ecaacf36a4ab35191871a46428e1d1c30fbd43d622390f4a7474e8c3ef5299a5321f6a9eac18327a931e663c90b09c4f36a44fc8e2729fa3b4a754d06b1d51543e9ec8e131d513b4e7698dd9234d33763f5933d0642558c6c04e5b9e321f7425b85ab248a1dac3f181dd066e473c658816102ba36e46d88fbd1cb614f429a8cdcaa23544490f55b18fca4f446d095b12a1d539ea728d831b0e1064a73522f8fba12dc3b585ab03ba31c463b826f013a34e4a8881b326f63bfc917536fa6de1e943f4861129c6104495b5515a4265452917cfc1025248ba7f4c7eb04160d9c1909563267a38c2a87c7e524263214a8a81dd022e0cdc024826f013a3fccaa094b102c238bc10282132a1e05b47f48fcb052e3da2902c445240948ae3f189872456500c7a780b31b2a39aaa5bc3c507a252da8c8c2b3232139e63f387a50c7639e27c2ca3112ba279c70e8a3b0fba3e143ef4e758d321f7c208921f287a348c73a4d5f8b563d1c1ec91551a4612b4ad993caa25f49dc3f4861129c538f63f08e3d225d) (ReplayFast.packedGroup 6 0x498c6d7863524fa06cc8c3912f16224ef49dc8b6b24763c8473c8e32aa0753e43f08f890fba4e4c3f68e9f1cea1f6c5188973171644e44f387e712ba27e47368b4d14e21f945b18f8726de2beca8154f9a73e3a7c73a87db03ba1f749c987ed1c8a045c3f387e90d321f8ca7c92dd26fe46bc9f493f9230e0804a1e8635281e411489787e526b60124a328e65246a3844a188e6aa73f3a7c4fc895d13ce415c73690631c4a1f7489c93bf1c3629c49ec906b27261fb473a87db03ba28c4abd8f3324f239145c587e70fd21a642088b4d0fc61fac3d28e79273e3e2495b942b030e063c523952d262a376c9428f8b267a399483b8dc716c63e1c31a936f1d56503c588904529fa4aac5ef52858fba4e4c3f68e750fb64e7c3f587e726de1f92a15d3930fda1fac3f387e91cf21f7408b8e750fb64e7c93e91870c6a38ca9cfc7e70fd61e9474f89f912ba279c82b8e6d20c638943ee9139277e386c53893d920d64e4c3f681171cea1f6c518957b1e6649e45c587e90d3210445a687e30fc22924a7c92dd26fe46bca9691871a464e7c7c5946517be2d8c7c386351d9a44bc872920328554e7e3f087ed0fca18449d6542b96224c54a7e4e75a64e1f9a719c7e70d3210443d28f051c664adc73a511ba23651164ae8bcf1e424c7491d944516d641749dc8e831ec2417ca0b942b1efd3cd69018f35273d3a7e3f495c5071e3a7a698cd3125093a7e3f387e90c6a571474f85ab09ce3e5c8cb81870fc234043da92232746489493594050d9e4e4481e92bd1b0d3e5e3f387e90c6a3a7ca4095c50b563e5c680922324d650143678eac9f2f2e2c74f87e929022f3c3f386350d3257147c385ab1f2e3e844b987db08222d34538895d20c61f8c3f08a491abe1b4c36886cd0d9e4f2c691940f15f61a943f28b1116c63e2c9909403281e1f9c2d584111a46438491887eb0d9a1b4c6f587db03ae1e043f1832109f64014a798de91e2638e48c78fdf06ea43547a8865d201937a63f384110da6348c3f587e3064253cc6868ca70d9e1f6c3c08de919f23bb48008fe30bbe3ca41b18f5105ce42642c583751b464ec4252540393ca43348e5952527b241cc97b90e520ee490c88e92631e4248ec5b593b9227a554c70a94032549357e7d087e117161f9c3f486351d3e1f0ca4086992b8a3e1c2738f970f0210445a68a710fc6257497887671abe1f947c58d5713ca401c3f38e9f0fd21f84273878125e2355c4f287e31abe1f947c58b1115f61d9c7d08b8b29022f3c3e18f871f2e25cc5a68a7112ba418c3d987af0f5646946d491cb2a4a4f6483992f720ee56d49218e152aa644f49dc930924c63c8491d8b6316d5401e8669007257a45544c489870946128424c939d0d4e503c22c938925093ab63f594130be21ed43c084110fc63ab48f38d4f21aa0bbc7ea92e8a80b340434c93cb22b24922a79d4f30fcd4016098814324f94c863f384110f6e197c71c9320a2ab2f3c58890632a4a41cc57d91cb27b24bdc83b95b5248625cc70a9553227a4ee498492631e4248ec5b18b6aa57b1f9c31a87c30d3216ac208852107964af48aa9005093a50143e3939c9aaf1a6487a84fd21c1357e7d087db0fc2075c74f87e90fce18d434c95c50b56139c3c08411225e1a942f994191abe355c538895d20c61f843f495c51f421f6c3f3912f28324334a928e9f09ce1e049788afb23964f648e985f308221a646af8d9513ca1f1c0eb86a5280e1d9c7788a49171652045e787c31f0e16ac7cb8973169a1f8c3db87ab234a3854aa9956b2b6a490c7cf8f8b195e38bc67392d51c824ee47b093151462414a720c7e71f0e4c249318f2124762d8c5b54ce78be61f9c31a869919ce390491e8fad201a3b8c86a8f7b08bd3e7e5878f9f227a3dcc75e92e727724c249318f2124762d8c5b54d579aae339c7218e4120863b3c7578de49aaf1e0425884bf1a964b6c8b48eaf1aad365635287e10c6a36546738e41208632faa79ce431c8253caa81cbcf12ba418c7128e1b20ae4efc9ec8ea921ca490c58787e50fc655ec97295a3227a44749318f2124762dac9ee9503277156a657d8bcf12ba418c7128e1b23964f6475490e524862c3c3f28a490fc6415caa993b3243644f488e92632b523c82803c7e70f3616ac2738411200e38cc6838de31a6a1db43b387c50f2a3dc4a0287e708221e6c71990071c864a0c6f3540587964af48aa9404a9bb12dc6e74c75979e25748318e251c3636ec83990e5248644c49ec8bcf0fd6257497b9077223a498c790931d247651145b5905d27723a0c89e905f25ca3dfc63a91a6a50716ac25884f92506361a74fd4070fda0e3c3f38f8716c61f743f18e9f0fd60c843f48fa10fb6501c3f694dd29064cf44ae906313ce387471289730f022d345388ca9232e061c0c78191243a371c3f095232a96491c7328d8f040213247c487b524464f6491f92251c1249e487290411e261e8c8c78fe7208e374c8c287ed0fd61f8c99e8191248e371c10083211fce29c44ae8e1d20c638940c3954b27b21f843da8d8f1462291c90e87e71f0e2f3c7c58b4d1dde0bbc5c5905324864c546ed9077223a498c790923b16d64ee49de8b1129c63e148b45185a30a11149e58ed71cb146163e392231b1e1f9c31a8049230a35e4a0751858f6a13243c087e7082253a49a78fb10e66)) (q (ReplayFast.packedGroup 6 0x2f3477a91fd1f474c74660d05d1efe417c741c7cd1d054d569aa8cc11f4546de15294cc9fcb553c7f29217270a3b0274fc5f31942541c6fecd4b222140a61369028a7ab2f7c5c58b6321614c967b08c94aaf33aac872956b16ee2de491695792aa547660eb81871c8a3e527a1c6c126864bec7a1878123b23c44a4d862b264950be0c387e3285e3f9490993d504de3b9473290af1bf9456652d8a5d1b22342ca9e50ad8fb6121c85653938fd21f9c9c9915908863a7ca0284451a0218d421f87b5236e17c473a81dd24ee01248f9926b1dae4e44a7b87c30b561a6420887c70d1a3b2c33a864b1c861ed4771849f1a6214cc39890f909623fd2721c45f0796390c258921e9aab3d846aa51b78fce1fa48ac844508864e4c74f8d010c6a49ac76b94050be246dca7b85ab0d3210443f292912892359432584b1243d3a7e3f487cd1d3e39d497c80490fc63e2c538895d13f239b483191cb27b21fa4ae287e1030e54948ac844508863b5c21f897324ee1f9c31a8f8716c64e4c3e185ab0d3210445a690f52562279482b8afb23a6439489d956b223a1f2444787c7207a2e2c9318daf1e0a3c8491d8b6b277238f489e8f611b1e2c449e5877f0be612b49788ee908b240746ac939d1ee2128c73f8eb49dd329244ae89891dd2397271ec7e70fd21a649c987c30c6a4564ae287e1030e43d493b8e9f25621f1c22284431dae223c81e8f05169a3e1c5b18a7112ba27e473690632a4a472c9ec8afb23a6439473a843f12e6279482b913b2ad644745c592631b5e1f243f192f91f1629240ee84111c7a52445ef8073229248f4a2289890942128c9ce4e5d9416505a782c7e708223c1472e94dca27729243f0895d1cda554c89d8fbea5f31fa4ae287e1030e456422284431dae10fc4b992770fce18d47c38b631cea4e4c3e1869912ba3a7c4fc8e6d08222d3453887e50efe1f24308838f25f23e4c94892b113ca1f1c7a092f1171656a45058f651dd235dc9ce51598fd21f9c31a8f8716c63a7c73a81dd27261f0c2d5869912ba418c4fc8e6d1c4a386c2088b4d14e245649188d2315f636ec993897324663e243e48d010f6a488c76b940524d6363c73c93910be22f3c8db8eb9284e361c26087cd2a961f9c3f495c50d324e4c8ac92331a02488c93587cd082216ac69186351dae50149c885f1236e361c2608d8f0f6a3a7c73a93271cee1f948f18ef72921552e523954b27b2474c8728f0f009245043f18f8b1f0e25744fc8e6d225e491458894d10f8e2f7ca7493c50e621cdc80993b2a28347cc25084a30f8e4e743bb87310e453c3e93586350fca50ec948877f225e3c3c8b48f7323e619d43e384a122813bde9f39045281d478e0ee809d248a473c8f180f3250e1c5a919c7e70fd21a649c98635082216ac69194111cea4c9c91895c503ba1f0c3f187e1030e39dc3f280490f921f3444787c7254648cc3f487e727261f0c2088699246216ac69187c71dee1f343e48f8716c62d3457d8a7112ba3a7c4fc8e6d20c6472c9ec87e11cee2c4497b87e30fca3e2c83b911d1c4a386c6dd91d321ca292431a94111cea4c9c4b995c51716503c93190451b5e47e411092ab17be421c82e8e8320be3dfc98e92c5179e48ec3d28ecd16d648ac7af5233a21e048c092940f194e411491a923327ce035406984a101ae3f6c73292471cd64e741008deb1b3a1ddc93393492a7633127afd3b91f7e44f28fccb8b013a27e47368a7123c6473c9fc8bdf1462279484390f120ae41749948e83227a417c9dc91f91efd39de3f487e70d32184473b54118fce1faca088f5e9ceb1f9c99387daa7271fa43e693930fda3a7c4fc895d13ce415c73690631c4a1f7489c93bf1c3629c49ec906b0fd21f9c5a687e31cea1b4c36886c10d9e4f2c3f58bcf273e3e24a628f8b16c63e1c911926b146255ec7998cf524f2061c8728a472a5a4c546ed9077223a420c5c594e3277533d63ee93931d3e33d40ee8a31298a01243f48e750da21f9c36986cf27961b043f5939f244649ac31a8f8716c61f8c7c58f8913ce1a644ae89f91cda2d345388f9317164c9ca0791dd162225cc82286a715f631d45ef955f1f9533d673a87e90fce3a7c9c986d30d9e1b449e586c10fd64e7c31a8f8716c61f8ca628f8b1f122f3c4fc895d13ce415c73690631c4a1f7489c93bf1c3629c49ec906b169a1f6c4b891b519ea535c8248b1127361c2c37d90e517be2fbc57d93c4a98b1f9c3f48e750d9e1b449e586990fca184473b539f8fba1f8c3f681170d321f840ea8187235e4d749f486351bd607149cf940f264e41143ed94c51c8a4fe4a3291a31cca080470891e4a73f1fb43f28611275939d69c987ed1d3e27e44ae89e720ae39b48318e250fba44e49df8e1b14e24f6483587e90fce2d343f18b8b1cea1f6c0ee8a312af63ccc93c939f29f21f845238f892a5a4c546ed95031f16012499e907716c63e1c755911d24c636bc96e8dc71b1e080491f95011b624d6c3da87e70c6a1a6420887a51c663c1495b8cf9219216bc2d38675281e1b9c72487770e454d6e790923b16d64ee457d8f60a5bb2d345388e9f13f225744f390571cda418c71287dd22724efc9ec93930fda045c73a87db03ba28c4abd8f3329f2291ca9687e11f124c546ed87e32a063e2c83b8e1b20d649e43f387e916c63aac7c3911d1716) (ReplayFast.packedGroup 6 0x44e43f193a11f164e4c3f58bcd1dea43d458894ef1f9a2f7c9da8b8b2ab64ed44b987db0fc64e4c3f495c527421f743f091af03aa061c87390f529de3f3458887eb1dea2f34538895d20c6279c70e952515f6472c9ec91d314623e2c89993d4aab727e4aad8b6321614ed63f193930fd257149d087dd0fc246bc0ea818721ce43d4a778fcd17be29c44ae906313ce38748e593d915f62c4497b87eb1dea2f34a9291d3149228c4878811726ba36847c586a9276a4a8c5c592e31e862d3c89e907725ca4b54a6495b5248639d49318b6322394ed63f486a90fc64e4cae293a10fba1f848d781d5030e439c87a94ef1f9a2f7c538895d20c6279c70e91cb27b22bec58892f70fd63bd45e6952523a644e47c593012aa644f47a1ced517164b8c961cb4f29cd53be3e487e8a1eb1fac77a8bcd14e2257483189e71c3a549457d91cb27b2474c3f081d50fd257143ee8a31030e439c8d79139274229249c987e3280e3f345ef90f512e644bc5c58b4f29de1f840ea87e92b8a061c3ee90e721ea1f6c8978b4f0fc64e849c98b8b254625cc8d787eb280e3f345ef86c1179a29c44ae906313ce3874a928afb23964f648e98a31022e4d746d0934322665324ab595b5248639d49318b63223953be4fc952d2ab64c9482694ef258543d63f193930fd257149d087dd0fc246bc0ea818721ce1faca038fcd17be17cc35286110efe1f0c77a8bcd14e2257483189e71c3a549457d91cb27b2474c5248a3121e243d489c8b8b25c62d3c3e38f43016a4ed43f081d50fd257140c387dd21ce29c49c98afb13ce44e487a87eb179a46bc3e186110d4a501c3f193a11f9a2e2c9718b4f0f8e3d0c9518bdf0be61dfc360895d20c63874a9291cb27b2474c5248a3121e2045c9ae8da126864bec5b194c921ca490c73a9263223a55ac8ac92e4a76b53eca9693b5264a4c549ca8f351a16365c9f180331c19456679a8d9722b15326a64957f29324a5c3fb80ef293d3d0e8da8bdf1dea25748318e1d2a4a472c9ec91d314921f844b893012aa64c94a0b89f9215a3d0a7e6c7e1030e075419b837501f23f3490994cd193e0adc7ca8cdb28b200bc0b5813b28694e863f487cd0fd21f949d087c90b5617cc308877f0fc257140c393932aa20d9c8db93f9223655449c987e92b8a1f840c387e50c224e8481487c9236e16ac352877f0be65364a1d87e3087e4c9c6668d5b2b5a54ec9c987e90fc257140c3843f274216acaa887e50f9246dc6ad8ccd264e1a94308877f1dc645844b8809f013a491c90d553baa7652448b0826f12e24e147fb84731a963dd288dd11b0da61d243ac92612a0e553ca9c84b11a8e3eea88dc7db2b8a061c81491b70fca1a943bf85f30c225364948943b1ee656940918125239e49147188073270a3ad46a587211bfa35b4347868b27a6361aad2c1870fca1dfc75d916f013e0274158921aab5b1b4cad68ed6a4375084aa78e9ea2c329c49c9895d0fc21fa49d087e50f9255449fc89e51c3a418c8e593d92b8a061c5b1952515f6474c8db9327169e45844fc90572af22e2c5e79243236a2f7c352877f0be61844a6c8b0f14923efcab5921b17da2fbc9f9873d2b4a3e7488d4ee3830e1f943e491b70be61a94308877f2a2613a490b8dfd1d3e4e1415882c104de336c64453f9ab8a061c8db87e3041616ac3f2861103aa045c87a91af21ce05249f493f8aaa31fa43f293a10f921a943bf85f30c225364948943b1ee62c3c3f095c5030e2bec0ea939314e2257483187eb179a3bd4a4086c1265a54eca8987c313f24dfc0dd87c71cda472ca9293d923a655444f290571dc62f7c5c593ad169e54f471b95970fc21fa4ae2818703aa1f943f586c114e24e4c57d8b0f0c224a44352877f0be653649d087c9179a3bd43e1932d03761f1c4ae948113f239b483191cb27b254948e9943b1ee6544c9bf955113ca415c7718bdf17164eb45a7953d1c6e54ec8da80b912e2486aacbc7db12e602c44c3921aaa7b4bdc524953d1462559452e913d2ad64c94acb94e6a437415c57d90631cda472c9ec92f72a4a474c52487e12b423efc90d913d264a528ca7355518d821f943bf84f3027a5544763942d02cd4e863f487cd0fba045c3f487e50c221f84ae2818727261f8c87a91af1d76461c9d0820b06424fa4a0391b727f14e864ae89e71c3a29243f081d50fba1fa4ae28a3121e22c3c57d8a7120c6472c9ec92f72a4a474c08b943b1ee61f94308818727261f8c3f58bcd1dea501c9d08f992a5a4ed489e8b8b275a2d3c86892d3248634c496753f9a75a3fd46ad87db20524fe27fac3671fea322c718904f227d3fd664490c124c9356e66687e50be61a94308877f215e550c86c954f0c8a356c9c28d4b1ac534c65ef8ee3a91653329d0c7dd0fd6501c3f495c50fc21f0c3608ef5179a075451881171d762c3c57d8a7112ba418c4f38e1d23964f6497b952523a61f942f9877f2876061c524939322c2145c3ed8973297e3914897809f22661f1c5c58f95169e55ac89e8bdf27424b4c8299243259d432e3f190cb1f92380418f8f63839e3d8aadccb7716f248b4adc94169c870f5c693910b0ebe189aac8c7eb2a6e564294ad2950cca1a1c7fb5391a5ca42c27f8d1af028e05247f855518f861f1c77d87e50c221dfc2d5917508d21a242068409218a55447b54e758fd6))) (q (q (ReplayFast.packedGroup 6 0x25743f087e92b8a457c9c993e524c2027404f913f27d2279470e8a49248e28c487890f514e252044fc9057265203cc9d0812303aa52ac0248fcd25260b0c3b586c11dea418ca928afb23964f648e99047250e061ca8394212a9e31cc63d8b8b16c646dc3f1820b0b563e2c35493271dca2d3c85795792ad64f346dc8c931f7a43fc29e911d24d2498c2f98daf162247e2a05c9731dea31ec5c591b717be4ee4adc8e292816498c6d791f89bd72f3c538895d20c61f843f495c522be4e4c9f29261013a027c89f93e913ca3874a928afb23964f648e98a49248e28c487881871bd65084aa78c7327424a8c0248b8b24ee2d8c8db8bdf0fc6082c87a85ab1f16075496a8b4f0d324c9c3e19377287a4e0ca0789731b724114353923528fe38bc8588fed2aca0c7418f93fca087410c6a595371cde35fc1e58ee123ae3ef29fed3fd1c294b5697b8bcf20ee427c9218e1725ca296c52e92d5272a1654a4c929d223a421c9318fa2a4c34e4c9f2915f0fc21fa4ae2818717162d8c8db8bdf21ea1f8c9d08f8b15f62924538895d20c61f6c4b891b5264e36a45a791cb2a4a4f648e9926113ca4c04a38957926524c5c3608bcf2486385c58885f32a3e56b298bcafb14e2257483187db236a25c46d491cb27b24e4c9f2915f0fc21fa4ae28187264e2d3c524926113ca51c487a9301265255aca9291d316c655e43e387c3111e2e2c93b91b717be1f8c9d08f8b262e2bec538895d20c61f6c8da89711b52472c9ec939327ca457c3f087e92b8a061c9938b4f149249844f2947121ea4c04994956b2a4a474c5b19579111e1aa45c59277236e2f7c2d587e327423e2c77a94810ed612dc92b89f92b722c443bf85f327ea390c27492172a8649a4a83938505620b0464482251c614c5e5e792431c2e2c442f9951f245a2fb45f7947f0e7a1ce417f9499223a498ca2289f91fca4c5c6658ca70b6e4422916d56b0fb646d44b8895d210e4c9482e8e8320be3dfc98e9263223a2ddc5bc922d0d0e1a1433e92d1282e27e4273903d22e6536c6654e17979e55ac858913d17da2fbc9dc873d05fe38a45b594991c2d56e689e93b91c522dac9318daf210e4174741905f1efe4b1470f923b2b724292930c7e9111e29c44ae90630fb646d44b88da92a4a2bec8e593d923a61aa49c993e522be1f84ae28187171649dc1b38b63236e2f7c3f1820b21ea4e847c58a49022e36849ae91af027a05240a38ff114620a3caa190f12a9e4e1497a9261268a0dbc1b995351e6e1fdc1948fdd05ee0be415f8bcf1b9a3efc97289f91ac236426e6d0b11b9a2c428afd3e521ea1f8c9d08f8b0fc21fa4ae2818715f607549c98a7112ba418c3f58bcd1dea5204360876b096e27e473691cb2a4a4f648e9915f1d764ac48738123024a4cb49fa89e51c622c4482b8ffd266a2e2caa98973227655b299ac7e10fd257140c387eb0d8243d43b584b722be3aec99681252726048c7188ffd14e22574a4089f915f64ac49fa8b1103aa439c4f2905727ca1f8c9d08f8b2aa61f6aab6cb6321613ff67fe87eaa2bf29c44ae906321ea1fa43f5948113f239b4a928afb23964f648e985ab0f8612dc3b586c11dea2f349f287e327423e2c3f095c5030e0754524939324ee457c5ef956d17161f1c99a89e524ae415c81d90f50fd21faca4089f912ba4e4cae293a127ca2f34ab6933513ca415c92b87c70fc62e2c8af8bdf24ee29c48318e6d2a4a2bec8e593d923a616ac3e184b70ed61b0477a8f8b0fc2061c0ea8a490d5202e49938b4f2aa62c443bf85f327ea390c2749217194e3b945189565246e3a84992931514ba480c6999379238140ee4b9913b297640ec5a7956b29ce44f47b08b110efe1a942f993f509d2485c653940f246e505c4c489872b4e117477d84991d2a3edc9758d871ace394a81dc7eb0d3240ec7955553a64e2d3c5c5895d20c61faca4089f91cda54948e593d923a63bd45e692f7258641dcaa9913ca66b0274024915f0fc207543f18117235e04f40a4814702c24cd49228e6503fe4f848cd8b10a7c329c44ae906313f239b4a928afb23964f648e98ef50fc63e2c3f08a49235e05240a38a31240243c49f092e527a9554e5e695531972320c87f95b516c6490c88e92631ce955b69c987e92b8a4e849f290f50fd652048af8bdf24ee29c44ae906313f239b4a928afb23964f648e987c30ed61b0477a8bcd0fc63e2c3f0818703aa29243ed8971236a1aa47df94bb111e1f1c961913d1ec22c443bf93f52a3e4cb427481bb242e550c6538ee5246e505c4f2813d0292051c51894ab1fe254bc6d88205262a47046c84ff1a65e3fc291bc7eb096e3d9491b90d32ad94b0e76a8b8b264e4b0a8afc7e1030e07541ba80f922be327c7ca53e58f921fa27e6c1d5024603cc65b9292a52b105c94a50f5a7421f843f495c5030e07549c98a710fc61f7408b8da126ba46bc87390f527d23f343e487e89f9b3f345ef93e5267a391489f53e58fc20d9c5b18b8b0fba4fa43f183210416257483189e71c3a549457d91cb27b2474c89c8f8b0fb64c0499395531fea0a3c8578ee52a9e4bd4930934506de0dcca9a82af252e1fdc79b93e51b020ca464e8c9b1fba3fe415f82bd179e42d48588cb31c6e2c4287aca7112ba418c4f38e1d2a4a2bec8e593d923a61fa4ae287e10fba46bc0ea818721ce) (ReplayFast.packedGroup 6 0x2d8c70d906b24f23aac9218bdf0f8e10fc7b08e1729ce2c44a3f95491bf61a2ca0455438d5210fc3f1826f2a9e38c473295432181458e3f1820b2b8a1f6c3f291012a92553c786c367054a4b7c16a9034a2031f6c35492230f6a10fc3f28ccd22023c342f98ed722c6438c8e690f69e071f6c21086a924461ed421f878119f616fc8568f0328263b5c8a391531e3136ce3ee87e325861f6c8da897112ba418c6d48e2513ce388470d8a7127b241ac9d087e92b8a488c9c98ef50f921f3444787c31b6627e489c944b24f22d8c84e87e516223e2c8e88fd9285e1f927eccbdf17164c9c7ec8b4f1daa4d449dc8e2924c636bc843905d1d06417c7bf92c51c3e28c48268ce4a13b1f6c72b86c10d521ed421f877f0be655246fd93052a9e42749b5935f269d427608b83670fc6484c19b8e9b292642741708225005e011c7f781b102b950be3ed91b512e225748318da91c4a38849ec89f92272512c9938b4f15f655ac3f18f8b162244f49dc8e291c3641ac93c8eab1716498c6d78b6b022e0c841b3820b08421aa421f82a5285e0cdc8f08a4728de412c91d8ce51c1e429c82e90ab1d06462483252c38fb646d44b8895d20c636a471289e71c42386c53893d920d61f749d084210fd21aa421f87e30fd62f3477a87c90f9a1f0c6d989f9022e44e4a25927916c62e2c9938b4f25861f6c9938b4f17162d8c53891b512e225748318da91c4a279c71093d91c3641ac9d087e90fd61f0c6d989f90fba44e4a259279111e1f2477a8bcd0d52488c21f87e31bf655347ce90e524864c147c58cc11bb641dc88e926323fa47fc91d52c38fca2c447c591d12b463aac9218fd925864ee47c64fd98fb646d44b8895d14e2279ca2593bd1983279c3ed91b512e229c44ae8a3120994c163da87db084217cc982954d087e1aa46fd877f0d823334880931b1ae633026d9c6c10fb6108435492230f6a1f1c21f8db31fb242b42f88de11a9d3e367148b6b17be498c19b8f8d23fa51bc91d4cc1898e437c8b4528da51a45d26ecd0631b5238949df8dd91c4147f68fe908919814f9667582d09e1b1f942f9877f199a1ed476b8f0d0fc936ce3ed8db307b6497287ad0c525595066a0c8e45013e44fa9d0c7e90f9a4e843f087e92b8a061c57d81d5272629c44ae90630fc643d49f2915f041646dc5ef8b6324ee3aec95890e72072048c09289e5284a44fc7188e1d270a472ca9293d923a65684588877f0c221a942f98d4b1e824cb497887c30f8e2f3c77892f5009201cc7f98c79171638dc6d28ccf1d6a10fc993951f22ca422c4ae8e1d149228c487887e12aca4b9482b938b13f23f94653508b969e4394ab592430f8e1f0c5b1843f22ca4474931931d21164174741905f1efe51fc94e92310d1644aa75ac7e31d6a4f9c7d682432402325c7e48e0105223d8a97ac7e92b8a1f8493b9393030e3aec0928123284a568458887c727ca457c8db8e31270a352c3e1877f25ea17cca9b8ed921ea4cb45e792db0c2229c44ae906303aa439c4f28e1d2a4a2bec8e593d923a62d8c5ef87e327423e2c52487db12e24c0421f9471265252ec5c59327169e41dcabc9243245a2fb4a3f82ff29324474931944513f2146466551659f3a51441e59164ab4329c44ae90630fc207543f495c5030e49dc87389e51c3a549457d91cb27b2474c9f2915f1d76048c9c981251c624bd41b9836f227e509481c92b116c646dc5ef87e3041643d49d08f8b1492568402480731fe62e2c51890f118fe25743f081d50fd257140c3927721ce279470e8a4927264f9475d812322be049489f8e312b4228c487887e327422e2c0398a7120c6472c9ec8afb25ee54948e99265284a4ac45b191b717be082c87a85ab1f163bd4a40876b096e1f0c996914b29ba0b044fc910b0efa36e482b8ffb265241e489e8ed5223a498c6d7908720ba3a0c82f8f7f258a48ec5b593b9169e510c997925898ff2f3c63f92d51c5e2d3c99387c3288625cc75a93e719a60a5c9338fed1f9232449e493c3207a42c43e38f2498ff31fc98593c327215686538895d20c61f840ea87e92b8a061c93b90e713ca38748e593d915f64bdca9291d327264f948af8b63236e2f7c87a87e327423e2c52487db12e24c048da95a1265244f476a909f2b722f3c5c5932724862d3c70b55b98fc24e4c3f495c5030e4f948af8b630fc64e847c58a7112ba418c0ea927721ce279470e91cb27b22bec97b952523a625c452487db236a4c04ad090f5265244f476a909f236e2f7c77a948113f22e2c9938b4f2b7149de3f093930fd257140c393e522be46dc87a85ab2742075493b9261013e027489f9421248e4fa40918c7301e64a4caa78ea52a0e4a1c8238ca71bd62c4435285f323e2477489587c71cd2494c82186cf0e921d648d594a71f76442c2048d2f1a8e39bc6c3902529d2365c991850f28d252aa6f5cdeb0fc21fa4ae2818703aa4e4c9f29261013a457c04f913f024606eca10954f248e03cc94993e92742012493b87e3041643d42d5948105863f34a558cd128164ddc9c18db92799502e5a7940b16221844352919b048a0924aa18c932195502e3f093930fd257140c393e522be2d8c3f193a11f1629c44ae906324c2027404f913f27d2279470e91cb27b22bec5248a3121e243d4a4089f920ae4ca4a5d952523a644f476a909f2816)) (q (ReplayFast.packedGroup 6 0x3dcca45957d27421f243e68ea5243a47446508a470fc61f94aa68ec702d646ec7c1877f0c2217cc35294d91f3a543c89c8ef524463e249d395131b062bec4f38ccd227a25cc76a90a320f62e2c9b793cf24862d3c714905520b247f29b5d3471f5e45749b590f9081a446468c94f70dc21b941c79026a2334bc436e86d90f9a409a8fed26323f937669d087e90f8e57149118f89272629c44ae87e314622d8c6ec86d30da21b0436686cf1dae49ac3f58e092796362467d820b06ce3e2c5c591dd296e44643ee89e5219a16aca0292091d920f245a78b1112e64e249268f9d1e1a2f7c57d87cd18e937665b18a3127421fa43e387812b8a488c7c4939314e21f8c4ae8dd90fd257149d0922325864e4c3f187c929021f7498187cd267a3df483393d11b193df63f493a115f625748318a3125fa29c46dd90852902279c70e913127b2474c3f195c527264b0c3ee930317163e2c3e687c91dea2d8c5e68f7d27a248745ef937524d93df696187e30fd252043ee93a126064cf491194010f9a4e4cae28da10f921ed47be826f2a9e09b4718922124fa06fca5f94130be2479c85d8d4f21aa3a94396836d05c20b741b891a31ffe050409f81331fda3f7492054bfa30e1fa4ae292c3274252043ee930324464b5c3e187c709921e0470493cb297e32ac653912103ba0124a7092eb21023beca314f7d979a1f8c3f495c527264b0c9d094810fba4c0c99e8f7d169e488c57d895d20c628c497e8a711b7642144f38e1d22624f648e98b8b1f1650043e187cd0f923bd45b187c70f6a3e246b994130c82395c2f891e71a0647644b98d4f0dca291c392872b1df63b647119053022e52ecab5931524fa427c7b0918724864ee4a888e2916d6361c93191fd247651442d9858120b535ce3f187e92b8a4e4c96193a129021f74981933d1efa2d3c538895d20c628c484289e71c3a44c49ec8f8b0f9a2bec3e48b631f1235cc58892f720ee077408b8ef324fa3914a4087dd022e01240ee8bcd0fc62e2c7c5895d20c642144f38e1d22624f6497b92fd1b76474c84f9243267a368477a8e75022e2f7c90a9213207e360273ad0b11cea4b9493190f1223a291c7ca92a3268653226ecc7eb041637646a887dd13ca433468084e724d64bc4a52876d1fa61f3457d87e516223e2c5c592e117be504c924940527963b241e49207169e25cc9c483d11f3a31d2786c7e324260b546e3838f1d4944663f493a124463b5c3678e090da24f2ca5b87e32b8a4e4c9618cfb0d821fac1b3820b1b121b3436984c90f021ed419091191fd24ffc78687cd28a650548cb81911b8e489473291131f614b863ee84e70b561f8c3f5820b0f6a0a9497092df1942411c16a82ef1e8e3a946a792ad232e17ac8464d518fd257149c987eb06ce1f8c10593a125860c84ab18fd30fca3fa499e8f0d1aa240a40c88dc7248e399488950298f9a1fac10583670642558c81495be9fa71fac26487810f6a4dd47e991689bb31f243f4506789921e04a0992eb1c121b7c6554d8d854a34e4752811b1b1949b658890b0a9c30cdc81fd03f01ea53826b9d2d72796488c704925d0f8650043e384c90f021ed435285f32a9a45a41ef948d0c4e1ca47378efb218a43e4345840d0832403c6b9926c9efb1fa49d0922325ae50043e187cd29021f743e487c7099257143da92c32726104434c86351c5a38249e594bf1956329ca07912124da353c91c86610cba47647be90670b66472267dc7e50d4a4b2aa31c6dd0db216cc80f8f290a5a518a981d22328024b5c36084c90f0257143da87e5287617cc1c7916907b20f7c9818729218a1b8437290f9081a045c813d21f25da409a7e1c7cd205242f404f8d52aa7f27e44ae89e520ae54fa71ac7eb096e1dac3f2877f0b564dec7e0840d081243147b58d272ae638d26d6c43f0d3250f46d6846f1fd53cc62d5843f1e620f24236928c99bb391466e51638bea562a6d3c5491b4d4b0e3f493a1272629c44ae90630fc61f6c4b891b51b52389470d92232b8a4b0c2d5916304160d9c7e18b631cae50147b59249169e362467d8ccd0792547c4fc8f8b162254c46ec93d920d64e6c6d987cd2a8609bc1368e311716491c6e38c73249a3a9457d82d517be4b545188e26aa874b0c3f493a124461f6c72b9405169e2d8c4ae8971236a492467d89f92a6237648318da91c4a386c53893d920d6547c9cd8b1127263e24ae291631b1236cc3e6954313ca3c0cad18eab0fc60d9c666949317be3e2c7e18bcf1716490c57d8e169e07257453892e51462469aaa1c7e327261fa4ae2916306ce4b0c9d092230fb6395c9248d89199a36cc3e6949317be25744b891b519f627e4a988dd920c636a47128e1b14e24f64835951f27362c447c59405169e2d8c7e18bcf1f122e2caa192e52b463aac9218afb1c2d550e89c8a312af5524e90994929b671f243f44fc38fd24e8491192c31a0249ac2d587db08421ed47e1876b096e36ca8b1c7e92742488c9618d0124d616ac3ed84210f6a1fac7e1876b096e36ce72b8f6b2492544c92b8f3107924a6c08b8f730a1605ccad752c395f64e4c9d087e92b8a1f6c35487dd25861f243f183211b66223c3e191630f9a082c1b395632a863c347818b8b179e29c48da897112ba418c6d48e2513ce38849ec913913f2512c08b8cc11bb63e2c9938b4f20ee) (ReplayFast.packedGroup 6 0xce43e68e4519ba5554923925b1cca49ec6758f6f04824a5c09a828f24154eae3f5930702ce4eac0998fe2a40b045c3f581dd0f6a1f9430886a50be6352c9b3929129b24d3cac58db11b1235b49838d870f9a364c72293ab2aa94cc69b587eb258637640ee87e92b8a4e8491187b527264cc43ee8d0124d6481467f8d8f0c821b3c2f891e70f921f3472b91790092534492291f3299e04946e38d38a2f31ed43f2943b25221a94a248d2122f2193484a52058fd24e849119393258657146ec936b26621f74680926b0b561fac15283670fc6082c0ee8f6b249236241e49205249a3dcc16a82d705a605740918e310f9240d2a67d4d1248a0cdc02487eb054a0d9c3f1820b03ba32f4a678ec7036e37b416b8cd5063e37cc7f050959bee37e484a83eaa6631fac15283670fc6082c0ee811706424f449ff8ded28760b4c998536ba58637640ee87e92b8a4e8491187b527261b043e4936b0fba495c2d58d010ed612dc92487c324d6485c2f891e71a06544c94d87770efa3754a6e87e30efe1f943ee92572492363c2d586c129a249143a7914b1b7232c40c887cd245d5376a69874f29ba442c6c3840d265a1b849bd532da65a1bb49bd532d896e1daca748fc11b621e7c0af8edf0a721a84a4355138fd24e84911936b0fba34049359257242e492468186c123ce17c42d587c3096e1dac9618dd903ba1ed49c99513265a1f343e390710fba488c92b92491b1e16ac3e481dd2b8a4d0402494d12afa522c9228ea524e206448e18e5aa683488c3ee8d0124d6495c90b92490be21ed43f286a52a9a4442838d4d30e424b1c39286e71df61b846d8907129564d046c390f91e7e103420c8567201e366474250718fba488c92b92490be21ed4680921724d6534ca9c53418fba349cab983cb26814dae3f493a11bb24b0cae2939326d641c436081dd0f6a190430c85f123ce1b9cac593d10fca1dfcaa69538a0e328c43f490710f9a4e4c96187e92b8a37643bf87e527a21f8c99e8117253607746ea81612742488c9b5832106ce082c6d087c90d821ed472292470e9e4e9c6c193e50fc61fa4ae2939325861dfc3f293a10f6a3764360936b03ba045c6ea929b02c24f44722959d23ba3d4c65e90ff14e2257483189f91cda389489893d91c264e6c7c58b111f1244e48d091d10f924cf45b19079248e2f7c5c5877d064252e477d80e3026e506492d8d8113ce291c108952d1b0a4c546c994fd218a2d3c1e284110d32119a9f2d58b0bea50fca54925b052e063c071929727ca3a92838c7e90f9a41c2acec7e3267a491c190811703ba3b44ace818f0266496ca5c9162a0e34e4c3f1936b04161fa49d087c90d824b0c6ec81dd2b8a488c3da8e4520e2045c0ee87b50fc65454ad8943b0c2217ccaa68f732a7255f4aa78e9aa0e341c499e924727da39947188d8122264d3c22291dd0f8e1fa4ae2936b25861f8c99e92471bb20124190939304161b040ee93a10f6a562c96386df29723bec6d892f101c6540468b8e651c6236048ba90bf0482513a9f6c7e30642038c99b94b927d9496e9238e651c62496a838c6c10f6a1f9430886a50be64d1c83886df25e14dae5e687e927421b046ec92c303ba57143da93930fc64dac99e93d126de363c32086190be2479c6e38afb2b161b8437287cd14e225748318dd913f239b47128a3122624f6470991d327264b0c3f495c526d64f445ef87e3171601247c5811722724e843e48ef503ba3e24768927d23ba329c8c38f3d25361dfc0b08b1116c646848584f3d8d824b0c6ec81dd27424e4c3f495c527a21ed4ac587270e4a045c96387c71b623bec3fc912129563cf40b98567203d4dbe3f487cd27264b0c3f495c51bb22f349b593d117be1f8c5c580491f1629c44ae906313f239b47128a3122624f64709811722724e843e48ef503ba3e249b7929b0efe0584588939b16c6468457d90b0a6df4e4c3f48ef527421f245e687e326d63e2cae292c3171637649e88bdf26de2c44538895d20c627e47368e25146244c49ec8e1327363e2489c922324263ebc7b589e720ae55ec9728b6315f642c28d0ce6d14e24b9490e957b24fa468482b54e78d322d3c57d9077227a539a7d7cbdf171629c44ae90631bb227e47368e2522624f643f493a10f923bd47c4951315f6279c82b957b25ca2d8c858536f9bb244e4518936b25861f8c9c987e92b8a4f440ee921317be2e2c0248a7112ba418c4fc8e6d1c4a44c49ec8e13022e36849d087c90d823bd491187b51f121a942f9954d26de4b349a38faf22ba4d3c5a78db10e5a1c9439393cb1e9e52aca8091dd02da05c419c824f1b5642e46c990c5291a0f4c7b5862713ce18bc695905715f655ec8e992e5264a41344b984212a89484e44787e8a7a301243f1933d022e36840ee93d124265344a8a9541190a557ca678ec72b7e49147188ff31b0a0b5c0b68171071636aa9b5c1170d821fa4ae293a124461ed496187e528761dfc30886a50be653649b587e50efe1fa430885f30d4a53649d0954d0d82488c3da91bb1a0a33fc98d51bb9bb2045c3f4943b1ee64b0c0ee957d29161f943bf86110be61a94a6c929127421f2436092230f6a4e4c3e687c30f8e3a946508f81232e46ec6a1916926e240aa8ddcb0f14e225748318dd913f239b47128a3122624f643f495c527264b0c0ee81172876)))) (q (q (q (ReplayFast.packedGroup 6 0x4f2430d926b0ea6451c9548f6f055e491c6e392451fe63bac09c9352a40b2bec9c993a10fd24b0c3da8dd903ba48146828cff0c8218642f886cf23ce4cc43908d69266e1f742d587e32b8a4dac38b84c127de012481e809f024a1f347288db91b1e31c46a991971b5a2d3c4ae89f91cda418ca768a71221e548c90e92791b6205745c58f8b0f922f7cab594bb0c822f3c3f587b516c6395c84f92431c2e2c448f88e69290936b620886990c9e36b422f8f8f093e47ca81ec7e30fd257149c992c3274237649b592050c8218642f886cf23ce1ed499887210e2e130499b87dd0b564fbc5c580491f161f1c3e187cd0f9227946d88d8f17be1fac1b3820b12ba27e473681dd1f1229c46e3903d04de38c45b18e57239e491c6398fff12e605740b38ed12932411c5188ca7243e2d3c978874d15f631d458886a51b0255cc73752f18fc63e2c4f287dd25e23bc457d955518ea1ce45888edf1ba2466a81ec7e92b8a48146c78dc727264b0c9d08dd926d633fc32086190be21b3c8f387b526621c846b4871709824cdc3ee85ab27de1f343e48d050fd60d9c0ee8c77217a49147f98cdf025240f4ae08df90bbe425c84d8dbb0fd61a348958ecb23d635fc3a14dbb9b76395c6708df70d4a5584ac08fea9b774e4c3f492c327421ed46ec92051a0a33fc6c786410c3217c436791e7266e1f742d587cd26d64cc43908d690e2e13049f787e32b8a371c3f587c918ee4914ae08b4f12ba418c4fc8e6d1c4a386c53881dd217a337c0948afb1b7640f45c58f8b0f8e1f0c4f28f4f17be2f3c7c48ca722422d8c72b89731c423c0c83693d924f2490c70b8b110d4a56cca248e6f2aee34ac6968d7f1eb61fe26c0c6410d4a56cc6938e6ea43f1044327921eab8336b432695c0a7df1ed4a9c5337a7421ed490286cf266217c438b84c11b621c843f486410c32479c6b48d8f2b8a4e4c9b587eb06ce1f8c10592c31bb2077408b8321266e4fbc77587cd1c8a33746c0943b2522010c69093632755481699887e92b8a4e4c9b587eb06ce1f8c10593a124461ed490287dd0b5634047b5940524920f2493593cb169e36247038d6d0da61b349268ccd23ba1f1c3a491ab1e2e353468d90471ff6514c137954f04da38c48e78dc71ffe36c49c68d87081a106469b84690d124caaa29c7e90f9a4e8491187dd1a0249ac3f195c527264b0c5c58f8b26d61fac1b38bcf12ba37644fc8e6d1f1229c48318f3128a64d144b994ed243a28c4523952324f22d8ca9f90e5262a490c6ed9077223a498c790923b16d64ee457d8f60999b1fa4ae2939326d61fac1b393a1244648143ee8f6b0b5649241e487e3041635b4369924d1a0249ac9e58e07280a2d3c9988bcf1bb21ed47c487e5199a4a442f983d312e64e943e187c71f02564c3e687b50fca17cc9d28b0f0d9a1b4c5ef836712ba418c4fc8e6d1c4a386c5389453268a465ca76921d29ea28c45238f4d1d5254fc37e931517de4ef45c58c949adb1fa49d09223240a1f74680926b24924f2c7b583c91c0e3624a028b4f1bb227e44ae89e520ae16ac9988bdf2b8a4e4c9b587eb06ce418c7368e251c364b0c7c48a710fc64bc481e87c90f9a1f0c3e38afb1b7635b47c58b8b270e048c7188f3124b625cc0c8809d1fe62d8c76c85f3162241cc97b8f6525a2106469b8e850d121a2c7254ed996c625748318e6d1c4a386c5388dbb0f8e1f0c3e68d89169e0f245ef87eb06ce2f3c3da87210e2e130476c8e211e0641b49ec92792486385c58886a507a639bc3458d3708c2361c6d28d6f24aa493a9c3c7e30fd257149c992c327424cc490287dd0b56488c92483c91a0249ac9e58f6b1c0e40f46b68b8b1f164bc457d8ef10f8e1f0c3e687c91b1250145a789e517be4dac3f58367041625746ec89f91cda07743da8f8914e2337caaa9247270e33247b79499208e40745188d1f244e553c7188b63194e32d489094ab1dbe1ce480a918b1afa17cc80b8b1112e631d2913c7eb18ee496a97bcbcf0fd64efc9ec92f720ee427c9218e1725ca28c4abd4cdf832202740d9525b9de21f743f583670fc6082c3da9555248e496c73293871ede17d466f90470e4242bc80e873b1a6e489a63bcc77031e42f26b6c7c70f861ed43f292910d4a17cc6a583d30e4235b46c3840d1a6e11a43458495290d481699887e92b8a4e4c9b587eb06ce1f8c10592c31bb207749d092231b42045c1909563240a1b4c36886cd1dae4ffc7b78cc524d64f2c6c490471c6240d46758cf100921f343ac87491c8a33749328e6528463a3c6eb8167026e01243f1930702ba059c6c28339247e51ac1478cac99e34e4c3f1936b0fd6082c3f495c506ce481436993ff0d9a0c84ab193a124463b5c6c48e31206a33ac7b790470da249ac6ec81171b424cc496181dd0f6a1f94a1d92910be60f4c7b98d19274a1f343e187c70e92514c72292651f02465c7a68db102ce04dc3f1815d02ce33c491f946b19d20a3c1a08e871bdd3a3e0248ceb022e077407f8e8f1c0a0df47e7829906723d4c0b08d8519ee0f147038d1d079e45d434c8ca29e9b4e347a65205a7261f8c9b587eb04161fa4ae283670642558c6ec9331258607749d09223240a4cf494b87c90fd14a5e94b85f524b61f34722529780921f8c7f4933d0fd6082c1b383212ac6045c6d081dd0f6a1c5c6d8815d02ce) (ReplayFast.packedGroup 6 0x3a7c69986471e9535263f285f31a9234648d552698d4a17cc3ef93eb0e421cac9348d331b0e191c2068f4ba8ae3ca2acdd3c92a8e1f7c3f193931d82372c0c395070fd21fac7ccc7e527261b04a1d84e70f92373ca7f850d1bc94f260c387e90fd64f247cc4ec1830e1fa43f587dd1f324f263f286a527261dfc2f993c920223dccaa395070d820c3476092a703aa566c6f24f99830e1fa49c9811f2a8e541c3f287eb0fc61b04a1d86111ee64a4476092a703aa563c6f28d4b1f3206ec8de8f4b0272519a760c7e50c221b049c9877f2a8e541c35285f319f6501ca7f8e9f1d82485a6dec7db2ae636f2993d393264e0e34ae287e8a64f4c9cae287e8a64f4e4c0939393264e551c3f187e92b2a4f241118229044e1f946e38ed129c54c9e9c981270fbe1fac3d293270fd21a64208954727261f8c716912f0b56372ca948f290fc24dfc691943d1a7a4c62716c7e90fbe10449c987e32792088c11482271c5a1f946e393ad29c61f8422292752796451c8ed8db4a25f1f7489793270fc64e4c18c933f06624e4a99fc315267e3762897c7eb0fca1dfc3f487e50d4a17cc9938635225e18443e594d9221e1f843da954d2575348e0c3937f1a463cce8c385a124f94c9e99387daab2b4e4c3f1820b2b29551eaa395c50fd1551eaa387df0fce10449c987e3071a049c0ee8f330fc21ed47228cbb290652243f587a52a521f747b691910d82376492885a10b3a15149ef4e459e661f84aa381dd2726049c1c687df0fce10443f285f31c8a16aca9487eb05561dfc3f486990c6a1a94a56958d200635949d1919721423faa722cf330fc2551c3ef87dd0fd21f943f394ad0d4a18d49c987e322ae17cc0ee8127071a44bc308877f0f96536488b8e451c9e4d5c6e38e3f26fa1faa799d5472726049c1c687df0fce10443f181871e6632eca41941f27261f8c1c68f6d29823762a0fc7dd283e16ac88b87e924ea18d469194109e67061caa381dd2726049c1c687e70fca1fa485086a51e6534468c385a1235d551e3ed93270fcd4df69c9937d0fc555664ae89712ab2551a643d3dd2772321c6888e62a6ab2bec9aa4f398fbe3ce476293649bf71f6c356843f1bf61b048b84e358fca1f7c3f584b70b561dac360937b0c2238d4885537b8fd61b043ef84b726f63bfc7e0840d218545c63ef85ab0efe45c4a8f90f91b4d547e3ed843f0d5a37ec2d587c32a3e17bc7d98cc721be1a5486c4dd9a7260aec15c838d0fc6455ca2e5365a1f2361c812c40d20494b0e1e592c29c8f0ae415d831322dd45ae8b58e4726c9547ea8f9248ab6f422489a95b6a7274e4c3ef52c3891211a2799c6990c6a503aabdd57b1e654e867178dbea79f4f3c7148b6b1bfd4e4e9c987cb0fd14d5e3f387a52a9a4d5a9c9d39327421fa496195c51bb207749b59205253622646ea93d11b1e190430c85f123ce337482b826f239e05849438db10fba16ac6ea929b0f6a1f8c3a7874720ea51dca3d90450d1a1a24a1f82e329d235a46c3840d0832119469f8666a0af1fa43e68dd913f225749c987e925864e843da95c526d648149e88d8f0c82186466e89e520ae1f742d5889923ce17c467f8d050fc61dfc3f28b8b1f162c443f5836720c639b47128e1b1f1229c43e48fc3024604948e792451b8e524c7f995c117be2d3c8f9868d22562d8c96893bf27b241ac9cd8afb25ed47ce9c987e925864e843da8dd927a2341467f8d8f0c8218642f892051132479cae2936b19ba1f742d5877f0fca1f8c7e1812502464914ae08b4f0fd60d9c3e4949317be1d1c3a78b8b1baa07747c48a7116c6395c8f98f1728ee44dca3d90450d124b649e98e692302361a78bc9f912ba279482b87e30fca3e2c58890631cda389470d8a09277e4f64835939b15f64bdaa3dd12b28f53f0e3a3874f0f861f243ee85ab0fc657143bf87e51baa1df43bb929b0fd607743da928702c2337c83a8db128ee3f0c8cb8187031e49146588db91e2e14e4890843f0d1a47cca4394cf1b0e35a4a7451219baa1df43bb87b5194e4484816902b083250dc6c3904522f533763f1877f0fca1fac1b3820b03ba1f3466e53d18fc61fa4ae29393258648143bf87e51baa1df494d936b0fd60d9c1058dd903ba4e8491187b527a216ac6808f6b24920f249e58d8923ba3bac946826f2a9e09b47189247194e473ca688cb7249a4a1c0b08f6f1b623bc418f8f171dbe367c39c94e90bea50fca54917ea51b1fa43e6928ca2ff0a5c8bf528d8fc61fa4ae29393258648143bf87e52742488c9e88d0124d64f2c8ee877d26d61fac1b385ab24920f24946947f1e6225cc6ec929b1baa362477589e51ed6381ca028b4f17163e2c5888777179e257483189f91cda389470d8f8914e21f243a3949318ee353468d8f1717be3e746fa945307d60abc92390931b8e49147f98d590a8238aca198f831b0a38847818d9727b241ac93c91d11b0e539c69b4eeb8fd6077408b832102c204dc09e8f6f1dd6027492353d18fd24e4c961920526d637649d087cd0fba57143bf87e527a24a6c08b81dd1baa05849118f530f921f8c3f5820b06ce0c84ab18cbd1fd24cf47e888990f6a3914a0c8cdd2b3a39949239555217a49ec6eb94231ede465c3a792a91d1e360a7a9c7e30fd6082c3ee83670642558c0ee929b1baa045c0b0877f0fca3fa499e8f531132)) (q (ReplayFast.packedGroup 6 0x1f7c322940d1eb2123424591c9231a3edaa72d26b29ca362427883db24fe3c1c71894671cce098c130836129d63c8c64f8f1d1cf952f6a5e87cb1c8d52f63f193930fba372c3f584e71b9e1daca5e87810f861f6c35490ad1a4e431444687b30f5656447458647194d3e969c9910505661fac36993430f021fa4189937f0f86061c6858fa50fd244149c987cb1c8d3e963ed8fa50d523c446e285bd0b8a16dca068e990376461ca5b90d321b6503c32d8d9aa96f4bac79184c50a2a17c4a5b8d82a20b1f8caa3959b220a1fa43ef950724461ed49c982230fd61b048fd87eb0d8253fc3f487df2a0e488c3da87e32726566ca0092d7282646443ee92570ed616ac273925d29ee46fc2f8937b0dc2353a8fdd1fb024e0cc47b681dd1b620c54a8587dd24ae4b242d58dcb1a02492490b90ef24d617c480c937b0dc21d443915413a5ae1e043e384c90f861b0491187b5282648e492893cb24ba38243928efb296e483c87c840d0832408480785b31d0953fe9c995072b3644140eb9489030e1fa43ef92230f6a1f8c11187eb2a8e1b043e487c329fe3a940ca91fb0f961f1c3c092d7282648e49e5925d1c123bec92b94b7023e36849ae920f1e6654d4206956ea20b1fa4a83959b0fd61f6c3ef922327261f8c72b8f6d0fba495c92455078fc64e4cacd82230fd6551c3ef87e1030e541c882812706623db40ea83150d821f7496485ab1b9646cc024953300924e4c3f18f6d0fba0cc411187812582139c6c98dcf0a4a143ca3e92c701de4e82a99d50b23f654cc6d8925121de41d46c98e2f1b7e1d4496351b3aa8e1f7c3f193932b363db43ee8dcb0b56049c1118331062a4b243f587e1030e1fa476881d523664414a8387db0d52349c88591d11a1a364c687840d090e436420b94731e8a42bc7b994c7295e56bc65e8e9128d217d485951d1a3662c444ae87df27261f8cacd8f6d13ca55a43ee87e112e21f6c8da8a490fd6551c0c39507220a088c3f481271da21aa469389f9228647448318a31210a387489892fd20d64e6c7c59327169e568c19883152592372c88587c916c6427c3608bdf1dea2f3486290d71f6e515c3238d5d1716480ca13924320a2421c57d93bd1aaa429470f93cf2b6d41d69078d870eaa41d2877c7dd079643ba885c7dd0b564e4c3b0910a9a4f42b4960c6c1256a4b02ab7d56f28cd46ce88295470fc2061ca8387e32726566c3f487eb0fbe17cc35291b30b56372c7b6876b03aa1dfc36086111bca531c3138d270f9249a475251b38fc64e4cacd8f6d0fb94416aa387e1030e541c3f193932b361fa43f587df1942464419586c10fba1daca2d872d220a1fac36087df0fc64e4c8c887dd28b61c1caa38dcb0b561e6473983cb236610347948d412359441609381d5220a084c64751c3a7260aec15c82b30da61ed4a2e91170086465c8e18cc7218a4a6c83f559b8fd2566c3f08ec12a8e1f7c3f193931b964c149c982b30da61f7c91187e50fd61dac3bf8d011bb24d1c6a48e350dc25272982d393024e1fac3f4959b0fc21f7c76085ab27263404982876b0fca1a942f986110efe53649bd87cb0d82488c91487eb0fd2566c3f087df1d823404982876b0fca1a942f986110efe53649bd943b1ee6553436092230f6a444498d8647205e4b2c0ee957ca45348a49a39367198e1b846d891c303ba53dc7bc9197037604f492b53058fca18443ef87c324464c12760c7df2b361f843f487dd1d8237663f29393056618443e1958f1bb24402760c7e90fca1a949c987dd023e1f8c3bf85f31d824c0c99990111ee6455c0ee959b0fc21facaa387c92006089c1868dc72a023a946d8957d2599400e3f285f30fd21a949c987dd023e1f8c18c877f1d824ccc80194d90fd6566c3f086c122da331c6c981dd20224b348de816b1e4e55d4aa3927d0fd63bd49c987e30fba0c647609303023e45b45ef9327169e1f7cacd87e11f1225748318a31210a475452389e71c3a43c4863952d25fe568c97e8ea90fd21f9435285f30efe4ccca6c954d1f3a56d45e686c12aea29c498a93dd1c52420c8438cc7202210643da93eb21f23d3c3e4913913f22c3c9769023171655c49318ddd16c64c748548afb2a4149f68e19467232e04e493e53038fd21f7cacd87e126061faa760d3930fba1f7cacd87e10fd21fac99992230fca1f0c982559ba726566c1888ec09db73dccac78edb027a46ba760d3932b360c4c9c9959b05760ae43f48ec10f9645ba760c7e50efe563c3f58bcd0fd2566c9c982b31d824a444f2937f0fca061c0ea87df2622449c4fc85f30fb63d745388b8b28763dcc9938b4f12ba418c51890851c3a44c49ec8971236a469c98093292b462f7c5878ef5061237ec0ae8afb14922d8c6d8913d2ab24d546438b6b20da4edc70f8e291bfe490c68690891c1e3e74a905127a7260acc36986a50be642b49db90c50a323c8c89353118fca1a942f9861129b13b069c9959b06221f74948d3930fca047c3f1877f030e1fa4acd86a50be6551ca1d861125220c247b994d91d82061c3f4939328761f94acd82bb05720f843ed87cb26213b0676d81d52b1e05ac0dd815d027236c4a3393b71b263c9aacdc7e52726566c3bf8ec10fd61dac9e495470fbe1f8c6e585ab030e541c3f486a50be61b04a1d86111ee655cc9538d4b2936361c2068f5d1d4a) (ReplayFast.packedGroup 6 0x17cc9a68e57269d3a063f286a50be64e4c74086470eb637f267dc7e519f6488c2f987e304164e4c18b8ed71a9e3f4c37392d7293932ee9c981272b361f8c65d87e50fbe551c3f093e90fd21a94155877f0be656348088f73030e3b443ee8dcb0b560d9c8198fe5254e563c6ad9393030e445409387e31976075466f809f280e44fc63d875b2b49356e3ed87e50d4a17cc3f18d5b25024d3476b8d4b1bfa358c32392949fcb1f749c9818705560d9c81987e3062e3f947cc930ea7d3551cacd9393030e0aac1b390330fc64c9c3ef811f27d232ec0ea87e50be61dfc3f4958d24ca1f8c9c98cbb0fca1dfc2f986af202239849c987e319761f9435783170efe17ccac7911519fa3a5c68893e9041656b46ad8dfd0c863fd2932c7db22ae38c4932914f0c8636dca9c4fe58fca1e1c2f98cfb20661f8c1059393062e18447f29539097e1cf4a2687230d9a3282acdd5470fbe4e4c3f187eb0fd2566c88282b9057652f49118f8b248a4cf43ee85ab1b96049c19881dd00921daca44950b297a1ed488286d327260acc3f5959b1f160774a449251267a1f74093876b0092551c3ef87e31b9616ac15d82b9044639cca2f8db9241a5172a85d50b21de1ed43699393056649443ef87dd0b56495c83a8d011b0647142f891c2a67b4e4c88282b905763e2c92287e32b361fa499e8dc70f96445aa2fc7dd28be1f7c8e290f529a93e2e3f487df297a4e4c88282b30fc6566c11187eb2a8e1f6c354843f1f161f742d58dcb0ed636f43ee85ab087e1aa491187b50da64e4c18392571a02360c90b926b0be240649798d0329a6435469d93389f174c9c5a787e32b363e2c3ef94bd1f1225748318a31210a1f6c8da89711b5244c43f587e9220a1b4c9c982b32a2e389c863958f14e24b94a988a472a5e4c546ed907725fa41ac93c8bdf1dea2f343e48b8b27ee279c6fd8b11277a4b4c9dc92431c52421c931931d20c2541482f8f6717e244d46728e1ea7ef1f7c3e4951722724c9c5a78f8912ba418c51890850fb646d44b88da92262389c863958f14e24b94523952f262a376c83b92fd20d649e44fc8bdf1dea4e4c9fb92d3277238a4841908724c64c74830950520be3d9c5f891351c3e2bec8c955318fb654c43ef87dd297a1fa491187eb24ae395c92455318fbe1fac3f491050da64e4c15994bd2a2e07544ae9063146242143ed91b512e236a489892fd1f12389c863906b13f254c4acd8331024e10fc3548bdf0fc6088c77a8bcd264e2d3caa38da1288253ec89c87c90f861f2c3e390ff14e24d748d7957b171649e4ab587db0f8e108421f86a927264a64244856f0b6a5464869875125d555ae57d956b2b6a490c8438d55209a279c76d81472512519ca9a8fb69aab2bec5ef8ef5264e2d3c9c98d551c52498c98e90612a0a417c7b393a916c62daaa8bc7db087e1aa43da84c92a2e16fc856936924a20f5428993c0a97b1f840c39393220a0aec15c87e32b36088c3f595470fbe0c4c1838309297a0754ab387dd1b96450c922950b294251b46e78db902f6480492f8cb104be38c4a585143aa8e1f8c9c987e1297a0754882831306120c1cacd8223228631f4640826519264e628a1d327169e559c3ee87e113ca25743ed91b5297a27e4524897122861f7cab487e92b364414369939305660c4c9bf81d52a8e1f8c6e587eb0ed6442c57d956b1716418c51890851cda44c497e906b24f254bc5ef8ef5179a4f8ca3c95b52486421c85487cb14e142a657d8b8b0fb61aa45ef8ef5264e2d3c9c993151aaa38a4931931d21522e2c77a93930f5e4184a82905f1ece4ea45b18b6a9927324c90055678fc244149c995672b32391aab3d59b0fc24e4ca5e944103aa53ec87f87df12ba418c518908513f239b489887e9220a0c4c9bf830914920acc5ef86d30fd63bd45e69327169e551c97e87db12e254bca9891b50d52559c8358fc10fd21f6c3ef87e1297a34440ea959b27265104882831326fe0c1c52482bb05661b4c3f18223179a1facaa38d091a164db4aae91d313ce372c3b583cb25863a746d290af1f4a142c29b853d1d1a011c71894750f8e434a8e9cb8b0fc24e4ca2081d529f643fc4fc95310fb646d43ef895d12e2559c8318a31210a39b489892fd20d62bec8e99327169e55acada913914922f7c77a90511aaa38a4841908724c64c743e490612a0a417c7b38bf1226a48ec5b18b6a9f834f8caae927917162becab595b52486421c7e089e70ed63b6ca39945b16c64474931931d20c2541482f8f6727522dac6aa93150f9629c27e0ca310fb646d44ae897113f244e48288b8b0d522f7c77a9327169e4e4c57d8d551c52498c98e90a917163bd49c987af20c2541482f8f6727522d8c5b55473a7261f8c986872b28e53ede3f5876b2a8e1f7c3f193931b961fa4882831326fe0c1c0c382bb0da6566c7db8fc121aa3c7c3238e31281e00bc85794c11fe142a63e490612a0a417c7b393a9215233946a58de52936531ca394fa58ec24e4aa5ec7e90fc244149c9831326fe061c15986d32a8e1f7ca5e9393220a1fa43f08fa50f96391a7d2c7e11f4a1f8caa38da12726441415987eb0da64d0c3c087e906264dfc0c382bb2b36088c3ed86a9215a43146c392eb0bd64ad46d884c52a6e1ebca7287eb220a1b4c9c982b3256a1eac3d9878125d636c43f487db0d52))) (q (q (ReplayFast.packedGroup 3 0x2d8c7c486a50be6563c5388a3127d2291c4ae8cfb13f239b487892e5264e2d3c4f3952d262a4f745b59063210a47549ec95a31c524d343ed91571c6225cc97e8ea91d56465c5ef913929b2461c78d93f328f22e2ca0d923b1b5e4b1484390612a0a417c7b38bf1226a41f45e790ab0d82526c8b590b7214d562e2f9939305561f8c18b87df2b16352c98694b921f2361c82390249b97372c1148227280e371ca4a8ea51d02191cabe914d22a1372e3ef87e327261f746e585ab0fca1a942f9877f29b2488c98987c91d02465c7d9874b1a923b5a7d9c5f327260aac3f183171f66379479c930d1a8a1b8c987534d8fca) (ReplayFast.packedGroup 2 0x1dfc3f4958d2a8e0d9c81994d90452089ca038dc71b1a3a02a6cc7e50fd21a943f193932b360aac093877f0be65634a6c8cbb0fbe488caa3836720664c4c3e48e81232e4d343ed81dd2b161d6c9c9558bab1616acacd8cbb0fca1fa49c981270fc64c4c3ef922305561dfc3e4954706ce40ccac68e81031e)) (q (ReplayFast.packedGroup 1 0x57143f4559ba726566c3f1950d0fca1fa435287e32726566c15581270efe17ccac690111ee632ecaa3836720661f7c67d8dcb0fca1f8c9c9959b0556) (ReplayFast.packedGroup 0 0xfbe38649c9959b071a57143f4559bab36))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800088000801000000000002000000000000000044000000810800000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800088000801000000000002000000000000000044000000810800000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800088000801000000000002000000000000000044000000810800000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [47, 52, 59, 86, 90, 157, 204, 215, 231, 235, 251] 0x800088000801000000000002000000000000000044000000810800000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 23 ≠ false
    have hv : Q7.OrbitH7.ext p d 23 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
