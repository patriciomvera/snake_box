import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1da3a4728c5)) (.fork (leaf 0x19224444809) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x17e2e45b897) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x146685508))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x12789e)) (leaf 0x1da3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x16a2744a815) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xc758723e)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1322240c809)) (.fork (leaf 0x17e2bc5382f) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x12f82e)) (leaf 0x1f23646a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1d239c54869)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x1398c2))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xb6d66234)) (leaf 0x1f62f45d8b3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0xeedd63aa)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x2023c4768d1)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xd5da4346)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0xc611c21803) (leaf 0xbe16c2784b)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x108e0a264)) (leaf 0x1ba3544e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 1 7 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(prev h 17 7 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 10 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 25 3 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1de39c53867)) (.fork (leaf 0x19a2744688b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x1da3ac728e3)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1101a7) (leaf 0x14c691520))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe7dc8250)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1b62744d893) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xced96242)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1422741081d)) (.fork (leaf 0x1822c4578a9) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x102dfe3fa)) (leaf 0x1c23746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1a22c448889) (leaf 0x128649276))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xbfd782ee)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x6604c)) (.fork (leaf 0x1da2c45688d) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x12d8aa)) (leaf 0x3d86f0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x14227448821) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xdcdb224a)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xa212423809) (leaf 0x1ba3544e895)) (.fork (leaf 0x1722d4598a5) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x104a07) (leaf 0x10de14266)) (leaf 0x1d6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 15 7 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 8 6 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(prev h 23 5 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 4 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 12 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(conC h 1 (by decide)),(inc h 26 6 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x15623c45883) (leaf 0x115623444))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1ee39c6b8c7)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ee35c5b877)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x128820)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1b22644b889) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xcad8e240)) (leaf 0x37c3f8600bf16c2b84f03e))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xde13c1780f)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0xffdf83ee)) (leaf 0x1be36c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1f63b47586b)) (.fork (leaf 0x14224447889) (leaf 0x124e42274))) (.fork (.fork (leaf 0xb615429843) (leaf 0xbbd702de)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x87)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1d61ec3582b) (leaf 0x12c828)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13e675282))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xd9dac248)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0x2023c440871)) (.fork (leaf 0x1e62d459893) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xfa1ec3986b) (leaf 0x10ae0e41a)) (leaf 0x2023846e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 7 5 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(prev h 22 6 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 3 3 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 11 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 61 [62, 57, 53] (by decide)),(prev h 25 7 (by decide))⟩,(up h 112 [110, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x19a2b44680d) (leaf 0x138840))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xb2d5e2ba)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1722c454889) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xeb5cf252)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1de39c5786f)) (.fork (leaf 0x1422744d895) (leaf 0x140850))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xd259d338)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1622bc1882f)) (.fork (leaf 0x1622b454831) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x105e04262)) (leaf 0x1fa3746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1aa2644a893) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xc357f2fc)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x640a813024043084)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0xfadee25c)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x144681286))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xdf5b736c)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0x17e2dc578a7)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x12622c41803) (leaf 0x110619430)) (leaf 0x1d639c71863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 0 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 16 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(prev h 9 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 24 4 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 5 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 21 3 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(prev h 13 4 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(prev h 27 4 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x11e23445883) (leaf 0x114621440))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1f63cc5d8b3)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x148689288))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xe35bf24e)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x120810)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xba1340e80d)) (.fork (leaf 0x1de2fc5782f) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x10a16f) (leaf 0xfedf63ea)) (leaf 0x1be3746d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1d239464869)) (.fork (leaf 0x11218f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xb8d6a236)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x20238460881)) (.fork (leaf 0x1d62b45588b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0xf0dda256)) (leaf 0x1ba3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1418d2))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xd7da8248)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0xf61cc2d853)) (.fork (leaf 0x1762d459893) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1021e43b875) (leaf 0x109e0c416)) (leaf 0x1fe37c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 14 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(bitC h 54 0 4 (by decide)),(prev h 22 4 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 2 4 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 18 4 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 11 3 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 60 [59, 58, 64] (by decide)),(prev h 25 5 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x19a2b44888d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xb0d5a2b2)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f63cc758db)) (.fork (leaf 0x1d22a453889) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe95cb252)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1de3ac738af)) (.fork (leaf 0x1762744d81b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xd0d9a244)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xee19c1b827)) (.fork (leaf 0x1e22c457891) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x103e003fe)) (leaf 0x1fa3746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1d638c658ab)) (.fork (leaf 0x1a626c49883) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x11e80c)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x79072)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0xf8dea25a)) (leaf 0x3d86f0d81ae34863056)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16629451883) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x12681c)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0xb214424809) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1021fc3d86f) (leaf 0x134838)) (leaf 0x1e6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 0 2 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 16 3 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 9 3 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 23 7 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 20 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1de3a4738a7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1ba36c6a8d3)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16e2bc53827) (leaf 0x1458da))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0xe65c5388)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1722844c889) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x121892)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x4207c0e81b)) (.fork (leaf 0x1822c4578ad) (leaf 0x14e86c))) (.fork (.fork (leaf 0xf61cc29833) (leaf 0x101dfc260)) (leaf 0x1b634c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1de3ac7186b)) (.fork (leaf 0x16224446889) (leaf 0x126645274))) (.fork (.fork (leaf 0xe615429843) (leaf 0xbdd742e6)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x5702e)) (.fork (leaf 0x1d62ec558a3) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xf4de2258)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1c22844e899) (leaf 0x142854))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xdbdb024a)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x18e19c27847) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1e62dc598a3) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xfe1ec3585b) (leaf 0x10ce12266)) (leaf 0x1ce394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(prev h 15 4 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 57 [61, 41, 25] (by decide)),(inc h 23 3 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 3 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 19 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 12 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 61 [63, 53, 45] (by decide)),(inc h 26 4 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1d239c728a9)) (.fork (leaf 0x10f18d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xb4d62234)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1762bc568ab) (leaf 0x1478de))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xed5d3254)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1161ef)) (.fork (leaf 0x1ba2744d88d) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xd45a1246)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x1021041e831) (leaf 0xba15426845)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x1518f2))) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x107607262)) (leaf 0x1fa3746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x16a2744c895) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x11f80e)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x12620c09803)) (.fork (leaf 0x1de2c45788f) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0xfbdf03de)) (leaf 0x1f23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x145683504))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xe05b9370)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1da3ac568ab)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x2b5))) (.fork (.fork (leaf 0x18624c41803) (leaf 0x11161b434)) (leaf 0x1e63ac718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 1 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 17 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 10 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 24 7 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 21 5 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 13 6 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(prev h 27 6 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1da394628a5)) (.fork (leaf 0x19226444809) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x17e2dc53897) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ca2d452825) (leaf 0x1448d8))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xe2dbe24e)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1ae2644b893) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xc7d8830e)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x19222424809)) (.fork (leaf 0x1de2fc5788f) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xfe5f525e)) (leaf 0x1f23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1f23a4728c9)) (.fork (leaf 0x10d18f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xc214427849) (leaf 0xb7d68236)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x2023f470881)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x12b8a6)) (leaf 0x1aa34c62895)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x17a2744681d) (leaf 0x13be704de))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x124818)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xba16c2a853)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x10960b414)) (leaf 0x1ba3344e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 14 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 6 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 22 3 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 2 2 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(prev h 25 4 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x15a2744888d) (leaf 0x1378be))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1de3ac738e3)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1622a453889) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x129822)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e23bc738af)) (.fork (leaf 0x1b62744d88b) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x122814)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622bc54831) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x1035ff3fc)) (leaf 0x1c23746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1f63ac718cb)) (.fork (leaf 0x12e25449883) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xc0d7a2f2)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x6a054)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xf7de825a)) (leaf 0x3d86f0d81ae3484b056)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1c22844e821) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xdd5b324a)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0xa212422809) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x15687c))) (.fork (.fork (leaf 0x1021f43a85d) (leaf 0x10e615266)) (leaf 0x1d639471863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(prev h 23 6 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 4 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 20 4 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 12 7 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 62 [64, 58, 46] (by decide)),(inc h 26 7 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x15626c45883) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1f63ac6d8cb)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x2023e4748b9)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xe5dc4250)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1722644a889) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xcbd9031e)) (leaf 0x1161bf))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x13a2540e815)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xf61cc31833) (leaf 0x130830)) (leaf 0x1b634c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1a224447889) (leaf 0x125643484))) (.fork (.fork (leaf 0xb615429813) (leaf 0xbcd722e2)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x4f01e)) (.fork (leaf 0x1d62bc5588b) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf3de0258)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x12589a)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023f44087d)) (.fork (leaf 0x1762dc59893) (leaf 0x1548f8))) (.fork (.fork (leaf 0xfe1ec3986b) (leaf 0x1338b6)) (leaf 0x1d639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 15 3 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 7 7 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 3 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 19 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x11de34270))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x11a804)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x110a1f)) (.fork (leaf 0x1d22e454889) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x12a8a4)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1101ef)) (.fork (leaf 0x1ba2844e89b) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x123816)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1e22c456891) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x106605262)) (leaf 0x1c23746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1aa2744a893) (leaf 0x12d653278))) (.fork (.fork (leaf 0xea1742a815) (leaf 0xc4581300)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x2602c0380400620b014010) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1de2fc588af) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0xfb5ef3dc)) (leaf 0x1c23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ea3945a875)) (.fork (leaf 0x16a2b4528a3) (leaf 0x144e82502))) (.fork (.fork (leaf 0x10aa13) (leaf 0xdfdb836e)) (leaf 0x10f1cb))) (.fork (.fork (.fork (leaf 0xb613425843) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x18622c41803) (leaf 0x110e1a432)) (leaf 0x1e639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 24 5 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(low h 24 [22, 20, 32, 8, 56, 88] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(prev h 21 4 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 13 5 (by decide))⟩,(bitC h 36 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(prev h 27 5 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19623445883) (leaf 0x114e22442))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1da394668c5)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xe3dc037e)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1422644b889) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xc9d8c240)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1021c436831) (leaf 0xff5f73ec)) (leaf 0x1f63746d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1de3b4758ab)) (.fork (leaf 0x11518f) (leaf 0x13a844))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xb9d6c236)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x85)) (.fork (leaf 0x1d62bc558a3) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0xf1ddc256)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13de74282))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xd8daa248)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xee1cc33863)) (.fork (leaf 0x1762d459833) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1021e43a839) (leaf 0x10a60d418)) (leaf 0x1141df))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 14 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 7 3 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 56 [54, 64, 24] (by decide)),(prev h 22 5 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 2 6 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 18 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 11 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 60 [58, 64, 28] (by decide)),(prev h 25 6 (by decide))⟩,(bitC h 46 1 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x15a2744680d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xb1d5c2b6)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1722a452889) (leaf 0x1468dc))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xea5cd252)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xd1d9c244)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xde1ac1782b)) (.fork (leaf 0x1822c4568a9) (leaf 0x150870))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1318b2)) (leaf 0x1fa3746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1d638c5586b)) (.fork (leaf 0x13a2644a893) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xb215422815) (leaf 0xc2d7e23c)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x610a212422843084)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x12e82c)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1c62cc51883) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xdedb624c)) (leaf 0x1d63346584b))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0x1da394568a5)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x15787e))) (.fork (.fork (leaf 0x1021fc3785f) (leaf 0x10fe18268)) (leaf 0x1d639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 0 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 16 5 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 9 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 5 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 13 3 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 63 [64, 55, 47] (by decide)),(inc h 27 3 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1de39c71867)) (.fork (leaf 0x19a2444688b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ee3cc6b8d3)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xe6dc638a)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1da3946686d)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xcdd94242)) (leaf 0x2023045e8b9))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1e22c4578ad) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0x1025fd3f8)) (leaf 0x1b632c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1f63bc7586b)) (.fork (leaf 0x16228448889) (leaf 0x13b846))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x11d88a)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x5b036)) (.fork (leaf 0x1d62ec5582b) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0xf5de4258)) (leaf 0x1be3646b897)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1822844e891) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xdc5b124a)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x107147) (leaf 0x1da3345688d)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1f61ec3985b) (leaf 0x10d613266)) (leaf 0x1ce39471863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 15 5 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 8 4 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(prev h 23 4 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 19 7 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 12 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(bitC h 34 0 3 (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 61 [57, 45, 125] (by decide)),(inc h 26 5 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xb5d64234)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x2023fc778bf)) (.fork (leaf 0x1d62bc568ab) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0xee5d5254)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x2023c4778d1)) (.fork (leaf 0x1ba2744d81d) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xd55a3246)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0xa213c2684b)) (.fork (leaf 0x10e1b1) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x132834)) (leaf 0x1ba3546685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xc658523e)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x18620c21803)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14c868))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0xfcdf225c)) (leaf 0x1c23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x145e84506))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xe0dba372)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0x1de3ac578ab)) (.fork (leaf 0x17e2e45b8b3) (leaf 0x2b9))) (.fork (.fork (leaf 0x13224444809) (leaf 0x111e1c436)) (leaf 0x1ea394718c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 1 5 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 17 6 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 10 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 21 7 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 13 7 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 91 [92, 89, 95] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(prev h 27 7 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x15226444809) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x17e2e45b837) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ca2b452825) (leaf 0x144858))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xe25bd24e)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xc758730c)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x15222414809)) (.fork (leaf 0x15e29c4782f) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1de1bc2782f) (leaf 0x12f8ae)) (leaf 0x1b235464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x11b806)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x2023fc60881)) (.fork (leaf 0x1762b45588b) (leaf 0x148860))) (.fork (.fork (leaf 0xf61bc3584b) (leaf 0x12b826)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x2023c4748b1)) (.fork (leaf 0x13a2544681d) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xd65a5348)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0xf61ac2d84b)) (.fork (leaf 0x16e2d459893) (leaf 0x152874))) (.fork (.fork (leaf 0x1ee1dc39867) (leaf 0x10960b264)) (leaf 0x1fa3746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 14 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 6 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 10 7 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 59 [57, 51, 123] (by decide)),(inc h 25 4 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ee39c53867)) (.fork (leaf 0x19a2b44688b) (leaf 0x13783e))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1ea3cc728e3)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1111a7) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xe7dc838e)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1e23bc758af)) (.fork (leaf 0x1762744d88b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0xcf597242)) (leaf 0x2023045c8b1))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x15a29416825)) (.fork (leaf 0x1e22c4578a9) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x1035ff260)) (leaf 0x1c23746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1de3ac5586b)) (.fork (leaf 0x340580a012223846010) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xb215429845) (leaf 0xc05792f0)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x6704e)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0xf75e725a)) (leaf 0x3d86c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1822844e821) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xdcdb2362)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0x1ea3545a895)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x185703604))) (.fork (.fork (leaf 0x1021f43d875) (leaf 0x10de14426)) (leaf 0x1d6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 15 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(inc h 8 7 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 23 6 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(prev h 4 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 20 3 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 12 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 62 [61, 64, 58] (by decide)),(prev h 26 6 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x19623c45883) (leaf 0x13683c))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1da3ac668cb)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x112a23)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x1288a0)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1422644a889) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xcb58f240)) (leaf 0x1141bf))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xba1540e815)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x168eca592))) (.fork (.fork (leaf 0xf61dc39833) (leaf 0x1005f93f0)) (leaf 0x1f637c6d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1da3ac658ab)) (.fork (leaf 0x16224447889) (leaf 0x125643274))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xbc5712e0)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x4e01c)) (.fork (leaf 0x1762bc5582b) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x12c8a8)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x12581a)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x2023e440879)) (.fork (leaf 0x1762dc598a3) (leaf 0x154878))) (.fork (.fork (leaf 0xfa1ec3985b) (leaf 0x133836)) (leaf 0x3846f0dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 7 6 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 57 [59, 61, 25] (by decide)),(prev h 22 7 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 3 4 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x1388c0))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xb355f2bc)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x10ea1b)) (.fork (leaf 0x1d22c454889) (leaf 0x15069928c))) (.fork (.fork (leaf 0xf21a433829) (leaf 0x12a824)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1422744d88d) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xd2d9e33a)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xee1cc1b833)) (.fork (leaf 0x1822c456891) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xf21d439855) (leaf 0x105e04406)) (leaf 0x1c23746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1d632c5586b)) (.fork (leaf 0x16a2744a893) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xc3d802fe)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622bc5382f) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0xfb5ef25c)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x144e82286))) (.fork (.fork (leaf 0x10915f) (leaf 0xdfdb824c)) (leaf 0x394368670cc1963084504a))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1de39c578a7)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x14622c41803) (leaf 0x110e1a268)) (leaf 0x1e639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 0 7 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 9 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(prev h 24 4 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 21 4 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(inc h 13 5 (by decide))⟩,(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(inc h 27 5 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x13623445883) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1ba354668c5)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16e2bc548a7) (leaf 0x148689510))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xe3dc024e)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x120890)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xda1341680d)) (.fork (leaf 0x1de2bc4782f) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1021c437851) (leaf 0xff5f725e)) (leaf 0x1ba36c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1d239454869)) (.fork (leaf 0x11318f) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xb956b236)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x5)) (.fork (leaf 0x1762bc558a3) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0xf15db256)) (leaf 0x1b235462895)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e638c59873)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13d673282))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xd85a9248)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x20238440861)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x153876))) (.fork (.fork (leaf 0x1021e43a859) (leaf 0x10a60d264)) (leaf 0x3bc3f8700df1b43384f05e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 14 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(inc h 22 5 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 2 5 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 18 5 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 11 4 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 60 [58, 64, 44] (by decide)),(inc h 25 6 (by decide))⟩,(low h 111 [112, 109, 103, 127, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x19a2b44e88d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xb155b2b4)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1622a452889) (leaf 0x14685c))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xe9dcc252)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1b62ec4d893) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xd159b244)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x620bc1682b)) (.fork (leaf 0x1622bc48831) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x131832)) (leaf 0x1ba36c6a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1d638c6586b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13c848))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x11e88c)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x2102202402803004)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14b866))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0xf95eb25a)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1c629c51883) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x12689c)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0xd214424809) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1722d452895) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1021fc3b86f) (leaf 0x1348b8)) (leaf 0x1e63ac738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(prev h 0 3 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 16 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 9 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 20 7 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1de3a473867)) (.fork (leaf 0x13a2444688b) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1be36c6b8d3)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xe6dc6250)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1da394668ad)) (.fork (leaf 0x1b22844c889) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xcd593242)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xba16c0e81b)) (.fork (leaf 0x1622bc56891) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x1025fd260)) (leaf 0x1f636c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1a224446889) (leaf 0x126e46274))) (.fork (.fork (leaf 0xe615429813) (leaf 0x11d80a)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x5a034)) (.fork (leaf 0x1d62ec5588b) (leaf 0x14a864))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xf55e3258)) (leaf 0x1ee37c6c8d7)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1422744c821) (leaf 0x1428d4))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xdbdb035e)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1e62dc59893) (leaf 0x15587a))) (.fork (.fork (leaf 0xf61cc3585b) (leaf 0x10ce12422)) (leaf 0x1ce394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 15 5 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 8 3 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(inc h 23 4 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 19 6 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 12 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 61 [57, 53, 45] (by decide)),(prev h 26 4 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1d239c72869)) (.fork (leaf 0x15e2444788b) (leaf 0x11f637270))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xb5563234)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x15e2b45588b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xeddd4254)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x2023c4778ed)) (.fork (leaf 0x13a26c4681d) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xd4da2246)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xde19c27847)) (.fork (leaf 0x3603c0588ae1582a048030) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x10760740c)) (leaf 0x1ba3546689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1aa2744c895) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xea15422815) (leaf 0x11f88e)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x14620c11803)) (.fork (leaf 0x1de2c45782f) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0xfc5f13e0)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1f23dc738d7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x145e84286))) (.fork (.fork (leaf 0x10218428821) (leaf 0xe0dba24c)) (leaf 0x1ba3346584d))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0x17e2ec578ab)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x2b7))) (.fork (.fork (leaf 0x18628c41803) (leaf 0x111e1c268)) (leaf 0x1e63ac71863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 1 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 17 5 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 10 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 88 [87, 86, 84, 72, 120, 24] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(prev h 24 7 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(prev h 21 6 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 13 7 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(inc h 27 7 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1922a444809) (leaf 0x11462126a))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x17e2ec5b8b3)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x16e2a4538a3) (leaf 0x147e88288))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xe2dbe37a)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13e84c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xc8589310)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x108a0f) (leaf 0xfedf625e)) (leaf 0x1b23544c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1f23a4728a9)) (.fork (leaf 0x11018f) (leaf 0x12263d272))) (.fork (.fork (leaf 0xe214427849) (leaf 0xb8569236)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x2023c460881)) (.fork (leaf 0x1762b45582b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xf05d9256)) (leaf 0x1ea35469895)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1f63d479873)) (.fork (leaf 0x1ba2744681d) (leaf 0x141852))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x124898)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0xea1cc2a853)) (.fork (leaf 0x1762d4598a3) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0x109e0c264)) (leaf 0x1c237c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 14 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 6 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 22 4 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 2 3 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 18 3 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(inc h 25 5 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x19a2744888d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1ee3cc738e3)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1722a453889) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1298a2)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x122894)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xde19c17827)) (.fork (leaf 0x1822c457891) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x103e00260)) (leaf 0x1ba36c6a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1f63ac7186b)) (.fork (leaf 0x13625449883) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xc157b2f4)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x73066)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x10316d) (leaf 0xf85e925a)) (leaf 0x3786c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1f23d4728d5)) (.fork (leaf 0x14e29451883) (leaf 0x14267d284))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xdd5b3364)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0xd212422809) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x17a2e45a895) (leaf 0x1568fc))) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x10e615428)) (leaf 0x1e6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 23 7 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 4 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(bitC h 53 0 1 (by decide)),(inc h 20 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 12 7 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 26 7 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1de3a4738c7)) (.fork (leaf 0x19626c45883) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1b235c6a8d3)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xe65c5250)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1b22644a889) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x121812)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1622bc568a9) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0x1308b0)) (leaf 0x1f636c6985b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1da3ac5586b)) (.fork (leaf 0x14224446889) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xbd5732e4)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x5602c)) (.fork (leaf 0x1d62bc5582b) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xf45e1258)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1822844e899) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xdb5af24a)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x18e13c23843) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xfe1ec3985b) (leaf 0x10c611266)) (leaf 0x1e639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 15 4 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 3 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 19 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 12 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 61 [63, 57, 45] (by decide)),(inc h 26 3 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1d239c728c9)) (.fork (leaf 0x10e18d) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xb4561234)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x2023f46e8bd)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14785e))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xecdd2254)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x114a27)) (.fork (leaf 0x13a26c4a88d) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x123896)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x20230440841)) (.fork (leaf 0x1622b448831) (leaf 0x151872))) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0x106e06262)) (leaf 0x1c23746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xc4d82302)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x11620c05803)) (.fork (leaf 0x17e2c45782f) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0xfbdf025c)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x145683286))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xe05b924c)) (leaf 0x1ba334658c5))) (.fork (.fork (.fork (leaf 0xd613425843) (leaf 0x1622bc568ab)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x2b3))) (.fork (.fork (leaf 0x14624c41803) (leaf 0x11161b268)) (leaf 0x1e63ac718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 1 2 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 17 3 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(inc h 24 6 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 21 5 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 13 6 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 27 6 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x13623c45883) (leaf 0x11562326a))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1ea3946a8c5)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xde1a433863) (leaf 0xe45c124e)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1722644b889) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xca58d240)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xf61dc3a873) (leaf 0xffdf825e)) (leaf 0x1ba36c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f63b4758cb)) (.fork (leaf 0x12223c46889) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xba56d236)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x7)) (.fork (leaf 0x1762bc5588b) (leaf 0x149862))) (.fork (.fork (leaf 0xf61ac2582b) (leaf 0xf25dd256)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xd95ab248)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0xf61cc35863)) (.fork (leaf 0x1e62d4598a3) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10ae0e264)) (leaf 0x116a2b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 14 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 61] (by decide)),(inc h 22 6 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 2 7 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 53 [61, 37, 21] (by decide)),(inc h 18 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 11 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 25 7 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x19a2744680d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xb255d2b8)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1d22a452889) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xeadce252)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xd1d9c336)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1622b41882d)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1508f0))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x105603262)) (leaf 0x1ba36c6689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1f63ac6586b)) (.fork (leaf 0x16a2644a893) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xc357f23c)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x2402803004003004)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x160eba296))) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x12e8ac)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x143856))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xdf5b724c)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1578fe))) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x110619268)) (leaf 0x1d639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 0 5 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 16 6 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(prev h 9 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 24 3 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 5 4 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 13 4 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 27 4 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1de39c63867)) (.fork (leaf 0x15a2744688b) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1d239c728e3)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xe75c738c)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1da3945686d)) (.fork (leaf 0x1762744d893) (leaf 0x13666527e))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xce595242)) (leaf 0x2023045e8b1))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1622bc56831) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xe618c29833) (leaf 0x102dfe260)) (leaf 0x3e86f0dc1b63486509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1de3ac658ab)) (.fork (leaf 0x1a228448889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xbf57723a)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x5d03a)) (.fork (leaf 0x1622b45288d) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x12d82a)) (leaf 0x1ee37c6b8c7)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1c22844e891) (leaf 0x14167b284))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xdc5b1360)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0x17a2d44e895)) (.fork (leaf 0x1e62ec59893) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1f61ec3585b) (leaf 0x10d613424)) (leaf 0x1e63ac728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 15 6 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(inc h 8 5 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(inc h 23 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 4 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 12 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 61 [53, 45, 125] (by decide)),(prev h 26 5 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x139842))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xb6565234)) (leaf 0x17e2f45d8b3))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1762b4558a3) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0xee5d53a8)) (leaf 0x1e635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x2023c4778b1)) (.fork (leaf 0x1422744a88d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xd5da4246)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0xba16c2684b)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x1328b4)) (leaf 0x1fa3746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1aa2d44e895) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xc6d8623e)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x12222408809)) (.fork (leaf 0x1de2fc578a7) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1de1bc3384f) (leaf 0xfcdf23e2)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x146685286))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x12781e)) (leaf 0x1da3346288d))) (.fork (.fork (.fork (leaf 0xb613c25843) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x2bb))) (.fork (.fork (leaf 0x15224444809) (leaf 0x13583a)) (leaf 0x1ca38c628a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 1 6 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(prev h 17 6 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 10 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 119] (by decide)),(prev h 21 7 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x35121accdcf06b10d9e17e83a686cb257c253892d0cb50d764b183790461075e0eb8dd886b3075c6eb4357906a20cc4ba434f9056259a1a6c4fd03590d2e4ac83790631075e6e981d71ba90d264e482be868f177c2ee81a4867b1cf419e43458cb2282432f43438bb617640d243418a8a21f219fc4a10995045608a81a4867b1cec0d2415b82b6256219bc6cb12cd0cd63e287af057506665f4819917d50cc64af892b0a8a19720bac17512c90cbe4b18235137608c211ac23512c501fe03f848b12b90cae4ab86710a8a0caa196c3ab12d10cae4ab842b112615920f9c1f303da067a03ac07509062592194c95902160dd4115432782160c72191c6c90ec10c7e3b38a110ec90c660aa8958862b133c4a9431385fa0c461e083a6861f1f1c3e4897485f71db417d43038f521e844ba42ff84ba097c0cf417582ea1d4c17dc77103590be6269895285ef25741e0807d03150bd64ae8969074e01540c542f381ae03640d342f18e461c9c0d2417592ca1d3c0ba875285d3254c17182db033e072c10b42e392a60b6c03880b885c3096c12c819e85bf08ec12081a685af37d47024245848a312a166c24518910b261228c46858b091462242af848a310a0efc1df16b90ab60ef8b5a8557077c5ac42a383be2d5a150c1df16a9043e0878b4e853f043c5a6429d821e2d2a14dc10f16910a660878b4683c7078c598429783c62cba147c1e316590a2e0f18b2a850b078c594428180162c8213fc20d159d09ee1068acc84eb08345654273841a2b22138c1e9155907de0fb8a9c84df07dc54d41fd83fa2a3a110c1fd1519079653f822103ca29c2136c22114d909ae4a8844284cf2544220426392a210fa12ac94d086909464a68432849b06ec23b872f08d5092e0668954848f31743658c5e848b30fc0008c40845705444ac422992b201444b142018fee1fe40d24027842e009c10f41f592ae15ac4ec856883d72a9455381e78902256a0f1cb25037a2c9a087cb43168a04364ac810d021e257428e896683c32ccc4d18b3483bf2d440e08b5283bb12a44af40e796262c4457489a115d5002e0058b01161d002e11480e7041a2b441048ac304022acc0fb8aa303c2077c0f181e703d607740058e031c0228ca005c00b148107760ee8a4e83d707ac52c41e783ce299a0f1c1e314ed077e0ef8a8683c307d454a40e7841a08240f481f703fa2b945738ad315aa2b3c55f8ac1156a2abc54e8a8f045607940f08a6f14e229ac52f80e714b908ae53f8a79018e2552114c20d041207a457d8afd15d22bac1128ae1159e2b045568aa5132a2a9a112caeb15d22b4c4ce8ad48443088452d81b914b908860f08a5e841b2b140df8ac6841307a41008ab083d3082410681e903ca07845408a8314f629bc5388a6b14be039452e420d83fa2a42104c1f7153d080610081fd03ea2a4a100c1f7154107f65448003151507de54b81bb153107d60ef81e91509077e0f181df14e9078e0f381e314c9079e0f581e714ad07ae0f581f51c0237fc51841f5801628fa0f5c1dd149907a60ef81e514e5077e0f181df14c5078e0f381e314a9079e0f381e91bfe37f451741e9801628f20f3c1dd149507960ef81e114c1077e0f181df14a5078e0f181e51bfa37ec51641e5801628ea0f1c1dd149107860ef8a5103c2078c6fc8df71451078e0058a3683c3077452241df83be07846fd8df9145507860058a3883bf291c0eec94f1485002e4a58a34801300244eb800a83b700244ea800a83af00244e9800a839300244e8800a838700244e5800a800f00244db800a800b00144c28006838300144c18006837f00144c08006800700144bf8006800300044be8002837b00044bd8002837700044bc8002837300044bb8002835b25444a68970834f253c4a5896e834b25344a8896c833f252c4a7896a8337002c4a48008832f002c4a28008832724fc0054187927a002a0c2c93b0015060e48a800a8303230c005417f917e002a0bec8bb001505de36c800682eb1b5c00341738da6001a0b8c6ab000505be353800282db1a8c005414f8d3e002a0a6c69b0015052e34c800a82931a5c00541478a66001a0a2c52f000d04d62968006823f139c001411d8936001a08dc495000d04662498006822f1244003411588d2000a089c45d000d044622c80068207115c00340fb88a6001a079c451000d03c6227800681df105c00140ed8826000a075c411000503a6206800281cf102c00140e58812000a06ac007080e0012059c007080a0012058c00708060012057c00708020012056c00707fe0012055c00707fa001204ec00307f6000204ac00307f20002049c00307ee0002048c00307ea0002047c00307e60002046c00307e20002045c1e9000902260f28004810f078c002408583c20012041c1c10001020608f800480ef046c002406f822a0012034c1130009019e074800080cb024c0024063811e0012030c08d00090176045800480b702240024059810e001202bc0850009015603380008087018c000403d80c20002015c05d000900a602d8004804f0164002402580ae0012011c055000900860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x1004639429d87fe320214dc29b053a091c631429d880231c214dc3ff18fd0916122829b082a30ba14dc40318790a2e166828b082a30b2145c403187509ce1648273082a30aa139c403187109be162826f082a30a2137c403186d09b613682ab03fa2cec14e426d87ee2d9a110c22105460a6c1458b3884430fdc5b241eb84e60fb40f5826f044209b420243c98a0a256a1e2c42d007e254a177cd2d05aa34aa0e2c95505de258a013c001043e009c1e281c4837706ec238846a80d706ec04b807d00d50e9e4ab888d0a0615aa1b9c1bd06e50e961e4896886ef20cc41a83a707490c4e0db869085cb0c4c4b4424d89561724126400986ee002417283d907dd13364a984cd13c20be226bc95b0bf2278c2fb40cd819a03421a2c34512bd0ec61d88968863b0c744b344d38c2a2572268c61112b9133e2fa895a899717cc4ad44c98c262572263c60f12b9131600386a4898715b44ab42838506259225ec0010d5d12de4138966896b20bc4b344b39052259a258c82512cd0f9e416896683b7076c1f340bd817a254a257c4cb12a512a62648952893b13344a9449b8cb6257a24cc65712bd125e0df849c892b1d544b244938ea22592248c10d12a2147a247c001038912363a9896481eb06f407a428985122592143c28712c9122e0dd806a817302e44a940bb8176254a05fc0bf12a5120e0dc802c82af055c4ac4325864a259a0a9c15312b105060a0895680bf000c02f413d827a255a0a1c14312ad12060de84ee831b06344ae418f831e25720c8c19112b908be117896288df15ac4ab44698aca255a233c1db127108de11b8962845b08b44b1446591aa25a2231c8cd12d1118632e895e88bf17c44ad445d91ae25a222dc8d312d1116646789688197032c4aa40c9819225521d4c3a912d1115e0dd846a88ab197c4af44538cb2257a147c65512bd09d600483ee83fb0a3c13a8b1b163a2c4c58880e708a609d458d80e7163a2c045828aef03fa2b4c0ee8ad488a7254c06f8aff160a2bbc0fe8ad301462b5213acb0104e90e5e68183971a0904fe09f895688a3029c052819e889f254c335847f0629110e4ac812d020a08aa220c95901fe057c0ad40cf819e255221fc77f0f0a25d221dc87d142621d2202c40514f909d613a8b0887f70fec6e4443787f6371a0f5c1eb15510fb61f68ab8886b228443e443392ca1afc3de874e86ff368c6d2843306fe259a219cda311563692218ccb1048632ca214cbe90c462faa20ccd030ee63412044c2170112086220bc005034d105661281b71845104e5fb8bf917d22fac5ee89b517a91046306895c881f0adc4cd82c0816f254c05c8999016d103633486568817042c1924409843e262410d415982b22562203c1b712b225541be805104550f86083895886430af44df82b68623258c0f782e707c10a063b7876b12e909ee18889688183254c0608989017909c61bc812506a9093e2a08549034908ce4998436836f25540db8958844b0a443b98964841b08cc4b142098ab2156c0d241e98642259a0f1c1b9083107864ad85f913de17d20efc4f90be1043e4ae850f0c3a1842062c72f0e560692054ccb1049e32ca005c1e1080e077c08781f71682078c13d8271001607a4104820d16422c8c11280c515aa2b4c5898b11154a2a9c05484b112a503165568ac105022b4c5888ab5018a2552140cacf157a2b345718af716022c2a138c27115ba0a040738af284f70a04073827b15ee2c340058b22880f0fdc5b541e196fe2df42038b6d03c22dba203c1f7167a0a7c156829787ee2da20fbc297080e09d458681f704f62be2203cb1f04ea2c04584427583ee2bd4579822503fb079456c41f783ca09c456f41e584ea101c20481f703fa10140f2440983d62aaa203c3ed157510164aa8a7900a629ea201cc31000e30ca200cc6b000a31b21ffc96318f2081c63d42eb92aa34dc1758d3887fb0ff46cc889f1b350ff64ab8d9906c6366a1fdcdc50796370a1fccde503b6379a13fcded001237ba13dc27115c609fc1f68209157d09c613d83f903d609c21fcc3ed157907ae552895b154e07ac03a895287ef2d7c4af855d16c1091e4b18c5f18ba091c0ec89668317062c4ae43f592b6238c1f9c5010be10fc64ac8163008a0c621f6cab500fe2ada0aacb111626054627084db035901be4ac815100de05521f5c5f712b50fa64068a0f101d0f963a6896487c717bc4ad43ad875a25a21f0c96305be069c023832e87ab25a448187eb11990f463f087e303490f3e2b38956879b151c4af43cb91ea256a1e4c8e10fae235a1e2c085034d0f0e2688952877b04240c543b7861a0c2c0cf43af92ca1d4c507875487571d3c4b243a789ba137c4ba43a5907220d44198837035a135c26c8974874735f441d8d7e8743222c372887680a7014c4b141a397d2068c5f5439f92b2258c1ae8379069608b40a8808500de069a1cec95f0a7e177432b439b8dc606921ccc6710cad0e5e3bd877703590e5637287f710ed0e4e4d2815687230cf4466438d8fde1fb40d242318462258a1c5cb9b17610346068895487131d5c4b243878ed227943b343858d9206921bdc95902b6269c18c437389ee13ba0e4cdad039236ba1b8c67112bd034e069895486db06b435c8756819b25544cb80cc86d70aec4e282b680ff01fc4aa436999aa33aa0e1cd430386)) (q (ReplayFast.packedGroup 6 0x34a416445eb8b3235522f4c5991aad179e24f84a30349179624f84a30401176e08581908bb3104c5de8bc68ba3220c44489748b9f18ec31c81ac8b7b1efc23340bd817e261c05e45b586ea041c11544c392ae130c4f683ce8b67090401b821c80eb01d44ad45b192d2175c48384628b5f36146c383a31ada35c22d6c957083e16ae33b84688b5308f411f89728b4f0b7c0e982368b4b258c65f84308b4732ec21845a183ae10dc1ac85948823131c50084108b3f0f744b4892b12bd167641d833912cd164e445887e89cb1adc404400b86fe13942ce8b810b36164c005459d84da002a2cdc57516d916666a783091aa10dfe59983c916690b5e1bf896283d716640f583c505ad16664ab82d7008207aa2cbc2dd12a516566f1827e8b2707f40fb45418a8225922c8c84b109206b22c7c9050fd623622c6cb1301be2c422bfc57f07cd1326264895c8b1724a43ef88d88b13255c0d2824f09ea04422c3c9df093916164b286c308fe0eaa1c4c9e10711160e26789df099516061ba83548997256c30e84ca899f256c30e84ff07d504d622f8135099d123e0ea848e85bb0b743e089648aff05cc25842498492069a036c07900d915f65ca816b172d08865c1829a83cb338c67b8d0c81cf079407382208af732ec2bccc91194915de6be884b1afd15d65ca8167172d07a64b381e913760c9227dc95709f616c423745739abe35c22b8cbbf178d15b63fb856c8adf224c43b456d8d6612f22b5c20503fe067a2b4c04502a5045e3b481170ec1159e5f4863917d5159627f8839100d134e4ae861d09a5158e03a847f0171158667d8d1080db01b4245455f85ce25522aecc4d039e313a027c04f005d0446234811108dd155e6b185559aea36122a9c2e7081d089611281a68aa3137417581d7086e0a5c1ac82ac8a9f187c0d642bd857a270415c454d978e2f722a5c47708ad132630f84870991151e239845686db25940ba82fb08fa0db22a0c2fb035a1ae424a443391161f54219453f92ca1afc47983aa8a6325940d682fb08fa125208dc45f02360faa219c5290a6102864b288f30865027e04f80a1033d073e36181cf12c914f60c689a5031d134e28784d28a77221443f414192ae022426c81408a73254c1bb8529084a133229bc5430a7e0692184c7fb12d20c243f889668a6b041c07a45338a7e0dca298c811101e1aec297c4ff035905de40781771011132e27f84ca8a5b1f643ed81a48a571ad425e4529906e20e40d641e783ce254a235c1b709350e4e4ac8393063106ce0fc80a108d506ae0d581b312e500be01780a10246120a291c17b02f2067a09fc307060a067a09ec13d135604fa26cc15f02c6069a238c96911c21f7c22c446b806204bc241442d99be33e220accdf19e5103665b8ccc880b32346504403991a329a1ffc40307fd10065f78c0287fb2fbc60443f9850a2f621fbcbc317b10fbe5e18bde83e707cc5d8402d805a2e32157cb7317190a860168b8685372dcc5c3426f84de1364670426f848e11c46674247848e105465c4247848e10046514247848e09bc14d82af18a9091e1238c8e84df0a84137846b18350a8614c842d18090a6614c840517e10a6614283fd17b50a1614283f917890a160f983f7176507ce09883ef173904c601682a1171100b614c828516e9003e4af8125026210344ab400d801e00340dc804d03e600b2290c1c50f9511363e7844c889722dc22544e39226148a223c93511690fee49a852087db24d422343d9926616f20f2c1e509c508860f28b0504420fb458c429983ca0a641ec8b06839307241fd44dd89ba0fea293cd7b1b1514966bc8d8a8a3f35ec6c4451d9af2362228dcd591ad114666ac8d668a2f349c16445139a02345a288ccff1a2d14366808d148a1733fc68a450799aa33b2282ccd719d5140e6568cc289ef32bc66244f385563262122cc0f048913be608824489db2f9c5fd44eb97ca2fea274cbe717f9139e5dd8bd08017002c5d444e580162e9a271cb050531079627181e515b5138e56b8af084ff377413f42ad9bb609fa14fcddd1bc10a5e6ed8de083ef07dc5c8426d83ee2e3a005c1f700162e4a0fec26d16ed07de2718297055a0a7c0fe81f7167d138e1368b7a89bf09b45bc427f9bbe09fa0ebcdd103ad0fee6df83fa886f36ec21b41c99b2e072226ecd9503910b366c982cc85d7364416642c99a6a0b22162cd330589070e69881c305d634f20e1c1c31a9113666658471996a105664f8401848e322a155cc5b05550a8e62c82a2853b315c14e43ff98a60a6a123c2af07fe1004628824718c110062008c6e87ff0ffc63e424598420912145cc1f051509ce60e82728807306413742af88d60abc2018c17082a309a201c403186911ae600842d97da10165eb83fd97820fe65d783f797320fbe5c282a1850a2dc214ccb1704410a161f683ef05420a6459b8b1505090fbe1fb8b6287db2c0c1eccad715d907ae53581ea85af29a40f5427f85ae09fc1fc8dea84ff09fc6f942d785ae0f641fc8de887b309fc6f841c9839236ac1fe8da0839307246da42cd859a36a41fe8d9e859b07246d942c985920bac6a042c983863532162c2c505d634fa162c1c31a950aae15582c5048e31a2162c40118ed0aae1ff8c8485470a8c155824718cd0aae2008c7485470ffc641429d853a0a8c1238c648547) (q (ReplayFast.packedGroup 6 0xbfa094c12b02520bfa012c0250052086a163c2c705a10a2e1398bf3180d018e1418063051109ce3578272848b1abc2748be3048a2fdc2798c0b0a060a2c1b485eb0a1632a41778cbf0a3a334c35182d687ff1abc1ff45058d5e0a2a277c6af09dd120e3578244848f1abc12343b59ad6259c1558d750a4e0b5c1d18d848097029c025848282cb0ecc1da816483b70ed40ed431d992232ac2d284f719a61414673850b19f60bbc688851d0d320c7416b45a599561692367c7e30d1915c65fb8413085215c22dbcb950b6e2e5a2b3c56712b519fe5fa867b977a0fda336c1110cda11ba124c9670962287c25b40a9996232cc05482488a8323842f940af815e02cc2a0462b8c56259218fc2fb0cf6121c18f462b8c5605d211bc9650eda19fa067c07b019d06ee24281ba841b258c11b898f04191b364b1837d00a208b2365c5150901163e2e2858e8d871b0c4b3433b87060cec43e46c786fa258a361c37d064d1b064b4873f08c50d8e1b1888d12ad1ae64af892b0c8118864ae88fd0c421342357cc150352304a0fbc1f717062e2a1c1c38312c51ab628086bf100e287c40445cd90722594294847b02e90d9e2df85cb0b9a25744b483c104a60f6c1b346ab92ae19a42f7432792ce0f0419346a992a60b6c01d80b68d4f17344ad46a592c60144173822c82cb05940b0897288eb11d422b46a399ce361467d8d751a221a6431846a1891a0b5234dc2e70ad60daa2aec1ef0ab91a5e20c8d0c8bd3255c21285e880a7014c4aa41e383c60102348c229045519fe35e837e8cf70bec0d686c70ed117a607d84c285a30b444b9455d85960b02276c74510110b366c082cc89d313b42748be917d62f845ea89b517a5146e37888768233127408c84ae868b0d1422983dd12d11466051849885930b2428d429d85921462139c273053909b61368ba283ef07dc5d2451b8bd2146a155c5e91ac9070e0e18d091a410a8e151855d0556326a30ac2a3192d17ae1518c948387070c2f542c59a4a0b121c1c38312b10f1e48883c712b906a630a895b0cfe06a44a9461592ae19ec4ad439f8c2a0e7a342c0ad0d21197e00986968c37025432f454b8126152a05fc95301b2025c05f45c38f761a6a2dac0950d09160e392861a8adb04b42da45358b06256a205c6e50ad90c164b383c1081507b618281ec86030c0429a42af89be0aba161c5c305851046208895c8d3f1bc437781a488bb240c22e445b91ca116a34ec90708b51a6e23f86bf11e61d6234ccd2305891a5e09f848e84031c9410046918a5213fc405468f92ae107c2f7468d89f21202345c967106e1b1c25946878afe06b2342c0910e461b2432f463791e2119a100c2010c3723942e2861a87c7256c1f1845e858711dc31b41dd85ce0b0a051c0a303ba254a177c2ef0a310a5614a841912c9033e4aa80cf131e034a33ccd0d0ceb17ac68f81c28ce719c433240e181c2255229ec53d12b919be4a9831513b20f0a336c14703590a5668182951a0916be5898b1101c225522cacd5b1abe35dc29384dd03ae16541ac84370b5e0baa333c8ed08cd19962298a070931197e1e8865d8d6e12f232dcc890df91966377820887371ba41cd4657895a12ac1c6465592be1a0c333849a8ca715643f788748c9f1eac3cf464385962592320c95f051e279c230463f81be136c4a9463d8b8612242a344a1894211cc2e18636817b02f44a9463b8a022234404454b85e2152a1f1ca0107c5081e10389628b57022c0d3455792ba2f4c2148bdd17e50c964ab842b0b550c762f48556810f0c7404383248c731cd439c81a48c6f1ce4244845684b30f8420341ed84b2072c0f6848e88272fe42098bd317b918d629483e68b9f107c0f1433797d2173c5f541d983b20cda10cc21b1372086204bc0970132067a319cd111b0a348c6ba82c50c6317a46b1462f86f208aa316c66d112e119a315c47b035918a625684ab0349189e0648999019514d609685348c23257c25686108c4b175c30dc90711b11846048808d0c22257a30bc05106b917e64ac85f90c2b258c4ac804906f208c4015834a8c27011c06641e78cd611fc257407580ea079a308c6690a6e1262307c5cb11ca2362306c6c90979180e47188d8831b25740c88997031917f64ac8157131a05622fcc051073d14ae371852a806f254c01b82db017d0fd61fa895a8bef1b1c3b145f5836208aa2f9c7d71206236205dc7d70175050e1e4814287eb172c1fa41718396067a02cc24b00b2032208ac0ef02e2045205dc903067a236202ec0b900ba02ea06ec1cd043d036e06d80dd12e517be4ab8501111a11a20ecc1d912c516664ac810102be055a2a8c3dd08c1145e04d895303ba11521c4c7b70f8625d21bfc9650712124a0fec37f170625644ab8b6f0aea07f45c58b9e85af0b5c2a842ef85de145a0e1c2ef0385137e1bf84de87ff15741ff429d8aba0a72151c55d054513ce2ae84f284db0dfc13641eb86fe07f2016c1eb06fe00b20fbc37f03ed09be0f5855d06fe09bc67943f986fe07ac1fc424783d60dfc2ae824719990a860f5837f05410a660f5837f0532300a0f9c37f03d607ca098c37f03d604c2073c37f03d6039a142c37f03d60a145ef44e78016139a26ec2d709b9072616b81c8859b0b5c16642eb85ae0baa28dc5990a3514662cc8518858b0bbc16242c985de) (ReplayFast.packedGroup 6 0x126c32a86890f6625d21accbd50cfe303428285eb195232fc3a9850713fe34644b3840d083236345ff8cef180e142c139857b0eba33a467d8d110d320b241ac47739a320ff4139857b0eba33a428687d105de34443b947f18f7e18da1c2c967121a18f41c284b48e93255407087488f670a043da8758854f254c4af866b08fe25644c88957125e1e743c586ef0de20c54369849903de1c5c104824d0586255403f895d05ce06c422080c901960a9c07087b28fd32ffc3bd41918316016c0c8434986920aea11ac235033d1c2616a83490e55086e384821a8fcf094c3dc4433886619fa3f2ccef19ed1b5e0f786d68fbb0d1c2a047d791e608da0f3c1e712a51eb62df87ac8fa7222c35f88088d2714a425a45c192ba14542e084d08d1b112c34942b385661a3236bc25305961b5a3e8ccef19f508d64b182df034e074411a45f7921a153c17d85f6887f35ac4b38d5b074610fa21bc6d50d6606921daccf71a220ed214ccbbd05310d666dc8d6b12ce0e8c28e84dd03ae0a7c13f8359086e0bac6c28d751ab618c23e7c2530ab91f2e0fe87548f37222c2ac855b0daa1e6a3e2c1b708c11f0e3da844e8f8312ac34f443388662fca3dec959170615d412347b985960afa3dbcbc70eba2f74145857a8f670b7c10f46878cd6179c38c44d392ce134c34347a98f52126a3d6c66b0f2e1ea64ff84548c4f0e3421d452f88ea0692219c42917a90476219811d0b850b1e29783e8834706c4064419983de06640d1819d058d06860d88626833b2fa45f581a1033a0b7a3d1c2ab1ae909ae029826a8b1f17042c747a19912258c64e843108091d9e3b384ae87172dbc4ab8959170615d41c5479b87a21e323cccc0b0a091e5e2df866b09350dfe0b7837e8f2b0aac2ca46c78d8e25622d5c20907a221f2015c02b0b551e4e5cf87548447088c10b479190f2288443a40dd847603723c7ccbb0eb9088e111821487170a6c1c5478d90f627fc43f478791161f542c989ff10f50c7666c831c876b1a6468683b48efb32fc285875305de339c28e8cfb0ef91e161c58bc88f0713640ad42c7858e087a1dac67507690fde1c583f68f0319d46488d0d194a33dc3bfccbb0eba338a2d1c5a30eb91df631982d68ef7301c139477787162f245ee47738d3214743188d751b0a0bac2d045938faa164a346c2a7042d15562bd875c843f087c4c5821c887f1474318855505ad053e4a9847b075e047421f814f0629183e4ac837912c5163e28a868c835f06bc12544f189e214241f3443391e610ca1f6c3ed087100c6472858e801b00c4006440d8fd624ac481860e880b101420646b38d6618323b7c6bd10251db631389548d430aec1b586a08ed71b5444043f392b623cc1f9462397d2188c5f5475f92be24ac2a285cb093117562ea875e87c7257c4978545093109de4ad88f30a020f8a132c26504ee0ec23b4c6a709311d9e081831483bf11fc47981de8ecb1adc2f3457b993a258c64484310af51d863d584ae8ebf122423a474f894e1d3a395c2dd0f560aea29fc47f0a7d150639285408b4732744b18c93194a168a166cd851ae20b342d0470b8d7a1c2a388c2370c551b7635b83aa8daf1c44160440b8e4a1b2420546af81e612a2012cb110b5e00940d343c7886e0d6218ec72b078e0c721dac3c70769091639583c7048916561e3859485af0f1c16b440d8e561032283c72b0a0d0da63958368805b1b74016426f8e561b7436b86af04dd0fe636e86d707f10a8636e82a085331b7436b829883e71b7436b81f282631b7409840e78dba039a1c5c6d707150a1636b86dd0509002e36b800b17722f420ebc3c703ad0d661e383588ebb1cac66847578dae2eda3aac6d717691d4e3958cd28e1310bc384821e885f1eec21784ae8a7f1eec29f47458cd6113c3a284cc8ea3259c2138421035a0e342bf43b192d20ec44d983a88e9f255417382b68e9b037c173809b01990ae615c899f05811c2616e87088e971384254454f8c3a153a3a4c07b01951d1602082dd042d1d0e01980a700191d06019804a8e7f114415b4739925e129c33042478dae1cac36e8c9d048d16861e381c90b41001e00389728e6722342a288768e631b5c36e82a10716166c0f9472f87920c02396c9bd0429071e0d382df038e087207ec081034d03de07e80f701e90f1e1e389671b96243c6e643c79b960f1c6e6472b998e1cac663872919911cae4b282571991139e36b8bb709cd104e5f184128c2f185c4b1471f92d224ac3f584648e3b0c544ed82f88e37028c2af836a8c47188c0d0895c8e330f7424c4717824e2562246c9650e421eac24646d797561a9c5d645d992ba2f545f085d8881f259420782c112a60b5436b471581c6032a389c2d30ded1c46113821e807300e412082188e1b18c46ba470b906e2042200c7ab0eb10f1620083fe80830f1402089568e130104257470797d206745f5470592a601cc16d80bc8e070b9c04d82ba8def0b9c04d82be8d47129c35146ed834a18e425e46e984c20ada370c96306f2080c11646df8f5e0b7416046d18da21b7656980a315a919fe5e48bdd0cfd1a9e353895e8db717ac65446d992ca1eec36bc47f07c91b5637286eb03491b4e2e385c903491b4658080e68d4719c422945a590fa285443d45278dee1be425743e78ab21202168c34f14220f9a095c12d025e)))) (q (q (ReplayFast.packedGroup 6 0x32fc1ff450599de1052279c25305960ae2278c2ff04f513be4798710817300ec16980b889cf0b1416442f782f60bda24ac9e3092904264ae84510212063217bc95d03620bda055c0b1015618aa269c49f0ba91326483858a895307b4171819e891f0aac2ca432185ce0bfc190448b84ba123a241c7ab0e1111ae3f785c709e10a8e27782a2887b120c151443789de13ca14fc48309e5075e0eb829e852f075c14b442f8ea6141a205c75319d10ffe3a98ce684db09b43ab41f783ee1d5a1fecc0d0a090fee5d08754874b028c3a743858f2e257a1b7c7ad12bd0d66253871a869310bc4a9433b81621a1218ec0910c350b5e046854a8023004432f42d18cfa1fc2160c7db0b1d02663d4895e801b026400642a78a7e259214cc71d12a509e6168896684cf0d8c19d42638ada25620d7c5d30fb61454299414580a6099a074c05312a210f206cc05304c500d601a80d902c6011402f40af85320ffa050c96712be03a405080af070606bc0a2896312aa0682113c38d086d06be49786e70cae12b42558653086d05164b487eb044d02864b387d50141036e4aa80db035e25ca08ec2090daa21e2068c95501b2184a050c95b0142257c074838312ce1e1c47986d509f21f4a050c95b12be034449780e90b3e0e0c4b3822712c602bc23b895501360b9c08e87870142081c15d40d18706259c4af80e9087603440a285c912b505161c1896712be03a421d855b01a225644b18991015e051404d8954828b256c2a5807f091225540a2895c844f25a4495840b044e0f520a2c2e70345047612982cf057903462ac855b086d02be074895f023a0e0c4b38953093e128c1c684370ab210ec3288145125625a432684a70b3e06f44aa89e701461eec4b182e712b611fc06882c1019a09e40578151084e0a9a068c95308fe0e0c0a287bb12ce25744ac890d0a2a264420884c900fe1d4406884d2854f0a9c29842798d3605ec129869b057a01f413c848a858326444ac40d18e960342153c6ff0df21e320a8c953095202bc0a8427392a61eec0f384210da505164b3850905a205141f3411d81d2257c4b3811d12b5089e2ef8209087504764a987bb03ce113c213811c81d3259c3ea80e884470bcc12541fb83521262074c95f12ce03a44b4890312560e920ccc1fb0331086e3df8666823f048c090819e81d3257c4ab838312c603a401d82d303de088c10f8363044e1e3408f80a30f3a0d2208fc95b12c603a41c1896712be25644c8895700760b4c111836303de087c113811f12aa06860f782d30e262724381411f8f1a169408f865912ba09344aa807f034107f62da8208823f0b0c32c858f0d3d03a6074896303de254c4ac895f12ce255c1c185b5023e028c25385e712aa06f432982e707ba0c840cc82fe823f047c4ad419982461d0208fc38312be03a43c689670b6a0e8c1b1896303de32742188c8916de07ac0fb84e70eae07f43aa8bcd09d21b441c58bc9082613bc279850312a625644c88d6b0832255c6c6840d08fe19ac3a28db90332257c4b3840d1b720e0c074878d06c6258c0f789530e8a19ac44485b5074632742188c8916de07ac0fb84e70eae07f43aa8bcd09d22ba4368838b1792104c27784f30a062e0c4ab89590aea35ac20c8d8d0b7e10a431e82090e3221d449789250dae0ddc66c87d705a20da4287815516020a145f98d5b023d06664ae8bd50cfe303428285eb195232fc3a9850701de089c0cc892f07ba1b5c66c8d5b023d066633588750e2e156c369846b08821d2416f40ef8436254a074c95b12c6257c15380e912a6258c0f780a312aa0b9c38487e701de19ac23f88f307561adc2f386d309f2117a08fcd1912c610c464e8c89181a14142f58ca9197e1d4c673850d05de147416b8d851aea18c434c87d11a2103a64b182a712be259c2068db912a607bc6448b6f03d607dc273875703fa1d545e684e90da20e2c5e4841309de13cc4ac836f070226445c189570aea35ac20c83831b1a0e8c479835912ba2f540cc867f181a14142f5895516020b9c0d8831d123e24941ee884f04e61d241bb811f03de06e407481e705aa087c16082df05fe0484220411f823e05bc408411f92c607bc37986f507f6254c4b3837705a2047c1f442739a322ba46448b13089e0fe416a83fd0582356c139431d92b20d644b18c9d086232245b781eb03ee139c3ab81fd0eaa2f3427486d107162f2420984ef09e6140c5ea867f181a14142f58ca9197e1d4c283895712ce0e8c153895f081a36e46b584191b1a0e12139c27304a633bc18e411f823e13fc248438592ba258c1b7838103322f546ad867b0ee50d661ac8963054e257c4b3840d1b72254c33581ef03fa1d54368838b17922dbc0f581f70eae2f3464484e7070636342df858f0e322554173857b123e24941c2896305ce254c33585bf0e3210a44b383a31a3207bc2188c9d1ad6106407481e705aa0b045ff825319de33646ad8244870b0e141bb844f0f6a1cac1ab86830a2d15ee2df89530cd612621acc963054e257c4a9847f03de15641ac80a30bce25540b782e70fce1c2447983aa86b3214c4af855b0ab227fc4b182a7193a10c46448b6f03d607dc273875703fa1d545e684e90da20e2c5e4841309de13cc281838306b2254c33588f30b7a259c486863d034a1b240b784b5106620d42df866b08fe) (ReplayFast.packedGroup 6 0x223443b407d92aa01f40d140cb80fe032a1c3c955160216341504327839216841e38627052d0c06242845685b30b642cb42f5972a2e5c4ac857d070d0b9603f80c884ff25a4494873707a9089e0b180490725062e12986c082db080c1ac4019802e006400d831080af080c02b415d87820cb208dc2dd057103d6178822681c308c4042822c81830764116405b836e130a02bc88d12b6015c4b485cb0cd20fd4479850101821f7c276845880af15144ad80c100ae172c02d82fd0a82259a02dc88d12b6015c2e5830101e9015e02d888d05fa259c186830b139e0c244aa805112b623cc28088090d6e015c2df85c70da625740dc81b1076e01f409686290236256c479845b12aa01440b6812506b60b9c3b680cb073e254c0708744823716b40ae405792b623cc184850105fa259c22d830d061625540288669018205b41bc83f3023611fc13f895306b6102404b823b08c206dc02b415d92a60b9c3b6412d85fe194a02dc88d07b6256c17283010b7e25744aa81b10d4e014428086690caa11bc3ea895d06f2259c18283270bb60f04085818b0102074c0ea82f500b604b40d3816b02b90c064ad866901820fcc23b83010c220f42180c95b0cd20fcc23f895312aa0682172c88d01eb256c479850110121adc0bb83e912aa0144334837907b6195407a866d12ba046c0d886d3037216b44a98277088509fe088834c828f22343ea81468437226410d427785a60bfc26b421383a608ec11c4211824a060626c815c829f19a4280846e828f13f441c83e8823306c422141138fb2117a07ac95b04ee1404479847d07d205dc33640c1818224ac4b440c1925e24ac4aa82e70406189c060830b061a114432982bb02560bfc02582130c2d03061018627023221bc06089550341030613f89550182080c313837902560d544aa82e700a2028c15d8211065d030617289530406189c43782610a8a03d44f08655018219c413b40c18182257207ac9530ce2080c313892510ba219c48f886f025621442a28051022619541d8825d08a206f44a986710256094c13084d304b2145c3538301099603d41d381a5028e060435b84bd0d8a053c0d643b192ba06c419442e58406189c4aa82e70576080c313837902560d54173805104220cba13fc96712a615142da86550a710466428886704fe259c4aa86270aa6254c338820305ce0adc05182b905ba1514172862712aa154c4a9820305720b7417382b7014609fc4b3811912a619c41e58747076212bc4ae841f035e0bc208cc6710a8a046420f81df05e10b96089847b05ce0144172447b92ba0ec413283cb046e02ac1a6411392a6044c138835a85cb259c48689530ce2247c42e892508f612d40ec86e08233254c08c834d0226195213fc9550c4e154c4a9820305ce0adc05280a302da09fc329812d05ca041c4ae840706de256a060c0c10a710f2635b863a81830c742da80c081eb0fa41e4830101ea175e08682788b23074c0d3453992b611fc33483f30d1e1b4a24ac47f07e50d36294880f0e160d32238c66d101d116e44d86ac81c725543a480e287e319c41f5436d92d2175c34e416d86da05b44b4872508e2172c4ad43eb8bce12621c3c169034d0db60b6892b12d10d9e02482308607114415f42c392d2172c22d42698f8a03220b6c20302d906560ca85a8830716fc4ae416d92b6073c0b6830911e618ea0b6c3db02d9034e25582c281830764361405792aa04941f8806f06320bcc0d3813901a6015c060417386da0bec24a416d92b619a40e78379111a23cc28088071012287c2a286550ca2044417d81830e4205b435388cb0b7e09a44ae849302e60c120c1c1cf111a256c28088f3100e202450f89670a8a19a432a865102220bec0c181df08fe16b41f982f106ce124a0c1c953034225520b9c47d0b2105b6390846f030204444ad88f302360fac3368591030605b40b9830512ba0e1c3e4830f0606248431b412d825e04b2261c10d04550886110859b0f25044e21284cd0226130a23dc53906ee11ec33744c7898e1344503895c8aa7080c2a9467b91e61612333c4fd10722032265c1b9083e0bfc3978468875324bc34f879e84fb23cc265426984fa09a41d4418b92ba0f04085818a8bb725741e085da8cbf19a436984988cab0d6c1384221855e08841fd422392aa01bc11140cf92aa035c067465385ce1cfa328c0b101aa13f43368806825b04b40cf46258fbe1892313c3dd125625a230dc66b094e1262309cbf307f91426104862689ff0d8c3ea878c869f12d44fa834e855b17ac284426b87da09aa056c0ad09fe0ab2210c95309461082071c0e3034d080649582008c1f109c24e45d58d32106468845d3942e1b622deccbf085d16964ad83f908520f122c7c70110fd162e35f870e8af70b4c15c448b8bce0dba13fc1ff0915075e0eb827e8adb19ac39c4135826a256a2a5cd0d0589135e04d81dc82f71854654406b82f601aa09ac47f0cd604d2267c45103b9132e0d2852d09f22022050c60f014102de2df854f09ad01d626784cb035201d405b42e582f20b9229fc4ad095618a4296845f8d6e1832156c5bf0a9e17ea14bc29705590c8622887430641050e0a1845e8143028436345338aae1dea210c9530f7610840f3449788fa121c24b453183de07720efc95b0b8e19ac0ef451581ce0a6a284cca90a0f)) (q (ReplayFast.packedGroup 6 0x18d647984b688ab11844f484548a0b336c2168504819b18d44b34023804600a4066467385a6135a2c3c95900a20df42fa453792ce0754361442392be1514211435583f20f6c1aa442392be129c33943cb92a6129c0f343c38b0e0f0a046c9570122023444d84230a6d0b0e4b4872505850e3e24e822a845b32744b185030861063e2d18ce2810b18c41e54069870608a41c9822d12b208c404284d880cb35ac28e806880c7018c030838f031d01860328061050d0ef64ae83c107791c1e0e783aa8e0b1a9404282308e030b4c0f787028b4f258c17385a686bb258c27a820305ce0144042835c8aaf254c25384e483cb19d42aa81e4875b06c42ab432d875a273c196462f824a18ba13dc52304f505660ac89588ddb1b2437644f789ee327465446ff89a603d214dc6d10535130608584c0815b19ac23f88f301591bde497861a8deb0144173876c8de7129c1c245f592b2042c2fa46e18bd6140c65483690ef91aee35d88370d51193e390864e8db32e2c3c945578aae1fa2174c95700ba048409182e889cb1d844a944b78fb21392259c9670966289425b46c583da067a358c6c50d621bb236bcbe117ed11e64458478851324ac14440f981f2056a363c7ab09ab11fc26a46b58e6606bc34f46258dce164a1a0c88d068113c635a896682b303fc0af815888f3154c1b184f088bb11744b444098cd611e2146c3010359001e6818d05051a001c20445a792c6075436644c18b4e2562234c46912ad12fe4958624875f130425f83ae8d6b143c4b388390faa12ca359c95900a219964ac81070b4f0df411544f18e5a1aca1cdc4f112d10e060d2839b0cc90d9e4b182df06fa0d9c2d34275870209d210ec23b04391ace1b18553042d1ab643a838304551aa640889ef10191a76373888b08650b062ac82c08057059401541cd839a087a331c66312d11a461c18690882f1c1c20b833688f311e414c404592aa011438a468d88e612ba2fec95902c617f2234c42b08d11a1602887488d03256427f854512ad123e164848e8733257c2a2839887df2ef41f7838b8da20e2a1e5cd750a3e0f2a10ec1cd043901a66ba80688cff257c33586d30e3118ee3ea863a892f153c17d8497035917e62fc896288cb1fb4232415992b205644c8815a8cfb15144978432869f0d3c4b346638fbe198a337c95301ae1c12001c397000608921f5c95f12560faa336c101034d199631c86548cc7238c147465f859e02f2328cb1301c62c42113c7170706089a0bbc501111a05da2d3c5a7034d118e02b84ff12ad1176481845d140a118a282c5051a1d16ee0db825a8a6f255c29b84688b03094c1d340bd92a60bcc05e81a68a7f11cc14c453592d20cf41ea44c9824a1602136c499093625640db805104560f34093895684ab09b45ca81f703d62dbc5b689af172d059e4ac895702ce16ea128c04104a100fe4a9803f04a9122e32c865084ef07bc13b417382e6259203ac53500e90836390853e83e707cc10643b18762257a1f8c3f112bd0356245895e815b035405640b7816e256a127c7370991027604e824e844f089c4ac40cf819e255232ac7d907d1186e30d895e89ff07c432a40b986b613fa059c0b912a502ae05980aa88cb1c8c359440d8e4a103222cc38311650a3e4b48465143a116212dc28f12bd01ae12d806a8a83081c2a042e5836e0b92060c1c501811976332895e809f0814027421b8d02086a28cc6270a31134e39384d2844b0894681445d88ba25a21c8c3db03f213ca17ac091013a25a448183908037006c00b82f48ca3156c1048559018a197229dc8a10a7511b60d88954860311b4180413d827a255a31bc95f0a8a197a301c65f12bd0d36446834c80d3356c034432586261a3406c424f92ae093c4498324859b06c44aa42259a0a0a5411240699abe0b32033c12512ad011e4b1806700d20b7c02342cd92ce35ac1d182cc89eb258c10184f48bfb012418c45ad92ae19dc2f744f586f21a92192c4f5064916864aa82e700a20162141c965059e01c414144fd834e13640b581f484330d6c10c445389fa259a181c2e706050a3e2298a03051d10ce21988788b2f016c24ec9ab02a5109e335849d062a109c23c85288afb028c25382be8adf0b3c37b4553911a255c01d422f92c60df4028822f0d990a263ef87328057018c015828886db25a4496873706da288c2d8406b80e201aa2a0c1d9045914e6313895e8a2f259c09f84fd83a61b0a276c5450add132e67e851305de147426e81d7078e0bac6c28d750c621a64261c7e51a2510263ba877912e90fa635a860c841b0fa43bd41d182d6054a01bc9530396073404b81a705e600da026c5cb0c05011e1068231008e01340d381d1033d033e0d880ce81df102407744bd92b213640d381010bf912164a9815f09b20bcc05ec0730179084607f821088f7238c39b85f288df257c33186830935117e4ac812506f2089a0aec15d12d104664ac837900a2046222dc1a90cd219ac354895688af258c1c18229045a08be4de822e8867289443b422189be25645c18b8b04410fd65e385d917c615c215bc95308fe1eac18a414182d2256202ac2070dce0daa021c04300aa0ada02ec95712a600ec02e814087d31b4426f8b8b0f262f24142843312b50f2e6c2832785d60c9a1d8c92b041219921d3c2cf09ad0e7e2e484568347) (q (ReplayFast.packedGroup 6 0x7e4180835300ce258a1a9c96509e6255207dc0fb01e20f3a180c00f03f2219c42e805306020d6c2648967096224344aa896309ea0de40ec83528963003c4978301036e014c4ae896306f213fc221830b064225521a9c05b09610c06007892f03f2255c4b1805712ca13cc4aa400f86020d4c007812b074a258a180c30112ca1d3c180896512c607c412982cb0c361a04185830d099e25523a7c39112a90c06180896308c6015c185830d12ae0c844aa430180a6129c39087ab12c618fc1bc846300b60c2417e89670d9621cc431811304f20c0410445058f0a1412349c49512c913be2778964822f259c08b86928e7f03cc39f4301860214a23a5c20f005708f4015472591c602ea2b8c833106a0ddc1c485708c3f013438c454d82160df41c744bf92ae140419543b18cd6238c31e84bf0e760ec2018c92b0e4a00c2198c8f30faa140444685fb0c3e0cc2135c0e504d50ffe37b83fe80372ef42a6801a89ab1eec26a40f982be03e2296c51d0a591d1e5de83f6803716a400d828a87e30fc44ab47458a661552305c60b0c0e09221f8c50107e1037e3d584a70cd6037c1e5463f81e603c426a4557807601042ab44098c7e1022135c0f104d5183e079860e87db05141f682508e831284295473f81e20be237ec1270c35163e37e858e84d709ac128434b824a0d2a306c7d50cb2082443f88010c190c5e18b831b071d1ce6172836e8e6304343c1471d8e460eaa387c253059614c2273ccef083233dc6888d0d09cd0ed64b28cd90832338c1da46f580b21c3a166c2cd1abd037e06f86c68c67141c218452d8c660c9a282cbdd0b5102161628084885b10b42828d13058a0a74042448f9a2634340e182c5091d085e0488095042e073c296860c87df2ffc4ac89570aea1f2c3c283ef0b511bce2ac88768a7f19ac29f405f82c6012402f46d799221bd226ac66b09a914ae0d286390d9214aa2fac2d905960eaa2b4cc93080514162b485048bbf015c027895684270df402882e70425008600f802112c607bc17383668bab0d6c1aa40a98152258a2d3c469085d0ffe1ff8469993a3292068c95505ce03420f1c6f103c50fee2ea863087e3255c44d846881270f342fa4015812602542ef83f08027258c00a80130ad6169a157c2af07f62e0c14d438f871e25622d4cbbd12b60a2c379842917aa0fda2cac62707b60d0223ec8390a520bec23e849287770eec1df85a8866306b4294876e8047008c19881b712b60dc64b1895f0a8a0d444e185cb0cd214641a3c95505ce0d1a198c95f0662172c4ad433192be0cc4334895a868f25544b189590b4217e2011c0230a8a257a1a1ccfb0a260bbc2618cf709961a646be8d7f03162104166c6750557000c68641af8f26166c073418b85561652011c96300460b9c4aa40238e72240c39889650fd6224c2cf88770dd6081c1ca86d70316254c011895d0686257c0d783f08047167c3f5889312b21b5c1ca8877040e1bac398896512061ce40c58953085621f44b1872f068e0b344aa85a104521c141188023034e03fc0a985970e390d1e39889650b3e224c3f58877040e1b5c39c8903072a1bac0c5837112a5062e16782bf03160d1c4af4739814611944ad47318b3e224c3f588770dd60e543ee895e8e5f0e0c1bc887c880b338c202449392ca23cc24943bd82f20ef2396c26d12a9053e0a789568e4f1b442ec44059ab6336c28384050a1a14141778cfd098619d434c87948e372f7430940e781ce0fec5c185148ba72594153c6bf11e6174c15347158d621b4427485d90e3500b6311802c87ff33041ff440b9982102a217ccc1085d185665f840a89ef185427b46f78c2a32aa2f5c5eb09ed1bd62f58caa87fb2fd41fe46f397ea1dea12ac2551799002e12a800a83ef07dc5e546d183ee2f32358c1f700150abe36882ae89bf1b4426f40e781ce0aba213c42712a5187635881a48bef18742fb427b84f625a224ac49512b51a5e37386968c5f18bc4ac467383de19ca372c6f512a91b2e37b895e8c5b1bcc4af44098812254a2dbc2e712a915c6477862c88cb1b2c4af41bb8e4e06ea1e1c3c312a50cb61968968887b1b94232409d81260272089c723022508865ff86d109be07dc1108715087a1e642db8b8312b22554580858d0e6113ae5ff8b8304aa25745e984eb0da210f4110857087eb2e0c12a872d04421c545e68bff087a1e645de83f48e5b2c04073438b970609543e5871517fe10f43cc838b0b6d18f639e863c8e3b05041e7471b8f3210f236bc8930dad15c62b887988daf24a437388768c47039c26f45b7979a2f2420944c985fa132220bc95d17a610a436b401b8c46006c2db84168e2b002c5e684e88b630cf42d84571979a2f842b8471392aa2c042c6802c89d72f4c4ae800b09d613a42148bbf1795019e02b80668e1f008c0d34709824204140ad46cb8cd21d7a361c2030e051abe4aa82e700f917064ae85c10bda1b2a348c0f10d5d01364b1804d12a6129c4aa82e70146256c206896504e9165e114838312b2054c4d5869085db25640db810d0b2d09d60f787e6809b01344b141b5836a0bb413a404d8fd624ac4aa890303421cdc026895a89db1b54276407d92aa014403e4697840e15bc4b14435910e10d22b4c42d0d2d05ae4ac816b0ad112764ac837d0216161c0d88051093915a64ac81b10ad1) (ReplayFast.packedGroup 6 0x116086808512aa04d44b18281033219ac1428db9121a1f545ff82e703de2724313800f1b1a2c040db805312ca0b2c2be81490e322dbc135812703f21a2c11981a104ea0294022896303422ba468c8c9d19122e0c3118b8b035e09542ba85150f0a104c3cc86db121a04343ea868b0862002c274829f0a06336c1b480010d920c0c27880f9020a05540018bd30a6616942aa8404808b082423984890e7e0be42a784d10312041407f8749008a08d2148c4830d6e1c72119c08512c625541738135050219ac38c812703f203ac086890d05821f5434486830c4e06dc02982b509421a7c31c873901920694376832303121b243c487c70c4212cc11985d11006119a140c1ef12ae0ff4321814884a30e3c083810108a216841b342338faa258c4aa86890d0606dc10482e703f2132208ac1270746153410d8d6b0a5902164ae81350c4e06dc335805312c60a446ad8c9d1706002c5808623171606bc12a84e919121c9c21b89630862140c4ae8135001e363467781b70cd6014c1d1811512ae2dbc2ba854d0a2a35ac3c2828d0db616f41f78c910aaa32942058cfb0a260a146dc80850cd604d41428db9193a32243138b83160204545b7851512ae15d43118b8b035e1e144ae83ef19223294393828d0db6155420589630862002c12a84e9086e140c2de8cef19f6144c02981b70a9a35ac1d18d5b001e363414a82cb193a322409a862717062c0408a8b6f0a2a255c2ba8623171606bc3c2895d07de32446528727051a1b6c2aa840b12c610c4005825509d210dc28185bd19de33ec28981ef00a606dc2a68d6b0746356c0078d8d0cd6129c23d82b505521bf43658db9088203ac10d8d11053a14741938d851aea18c41628d0d19ee338c66d847f0aae1eac10e863f028a1114119825105021b1a14acd1905de1474265832719c6361466d83fb1ae902164b28cd90832338c68884e701090a464b3854d12ae151424a85190c3625942af8274810b33dc6868084850b189c471861f0be603ac2ac833c8503038c125421b888215343ea8d031a0a0a5400182250522136441c82270bae056a08ac7d512c6257409a8627001e014c2a2888d06821ccc0c3820701da052407482cb089a045434a814f02960c4a0e9c2cb0293272431383990abe15f209ac1b700a604d44aa837f09ea074c1bf896507fa10346dc80ad11e611fc4aa8429026a003c6c6866b12c61c0414283310292193439f414992aa0b9c48687d511e611fc34486830cd6014c2a2888d0a021ccc21a821b02921cbc2fd854105021ca43008762850b25544b1870115d207bc0cc8d1916022e0c5b7826b0802097c12e82ff050a047c12c428599de259420c8cd9193a258c218800b0c462e2c0d7825509d232242ba85150f0a104c21b850306d2142c394823702aa0a1430986db0a0e33ec6888699059210fa27ac96709ea159e335869312ad13d64b1837d03de004c0cc838f020e04b208dc57b023510061d2811a87fb02b423f866b12ae15142f4833086ff255409a84f303de258a0e9cb8300162c043118b8b035e09542748c890e4e10dc4ae81351a32003c6c68cef036e014c4b18c9d0862140c0e9896519b210641b4850b06fe24ac6dc8bff0f321b6c2838cfb1a221a6416483fd0a9a10fa1fec1d312ca19ac24a8956876b1454282437f99de32745c1800b1602188c5c581af04aa13a46448727086e258c218850303a633641b489650832142c4ae81351a32003c6c681b700a60dfc2ba854d12ce10346dc811516de14543c2828d0db6141c67d8d110d320b241da83ef0aa90dfe0e989650cd612544ab428d97aa2f743a383fc829307bc33583a5093104560db854d12ce1f544b288f308fe19ac2a2888d0a02086c3998341086a1cbc2fd818705da052424c86cf0502179c08a837e83a7258c09a81ef09e6255209ac13503a607d2127c8e3049d07d6253896511e61c843d580ad046e18fc31541d3925e003c09a8689094207d437e896312aa06dc02981d3193a258c2188b8300162c043118b8b035e09542748c89026a003c34484a103ea0a3420b84370a062f4c49786fd0aea25542148d8d19de1f541d1847b0582243435a8db90d3e2dbc28a878517ba184c36d85bd09ea03ac104861d17fe16d4364853319b615543198ce319f6100417381f88803144c6ad89631ad613c421681550f4207bc2c0840089eb24bc30d41d392ce0df40f686650b3217f4173822f03a6069c22880588993259c48683570d9212d4258c4b3021a165a200cae90b490a364aa84a1036e12744b3870f0d96082400086c908a2182c082859683eb24bc33589570a8a223428085e90d1e07d40a283d1089a1ad41a088b902ff05fc22c413597aa12c42ba8b011706188c5c581af00a619ac0db84a712ba24bc37e896307c62dbc28a854d12ce11ec6dc83a3193a002c12a84e919121c9c21b84310a0611040078d8d099203ac2ac8bff07de18e43cc8c910aaa05ec2d38bbd07ee0aac66d847f11e61eac09a863f05f6100435b86bd051a0822264c92f0c3512c6253866b07c6255a155cd6b1ab6258c2188cef0a0e33ec2898ce3098633dc216829d0f4210fc1e282c50ace0aaa203c2cb03de133a1a9c17b0c650c6e68182931a09006e5ea801b12b90c0664883fe8237046c25741f992c62554203831b045d003e1ed800f125e))))) (q (q (q (ReplayFast.packedGroup 6 0x1424384890c0a082436a868b0d9214ec27884b3035a20d406c400580522ffc5c18b010c462e2c0d782550a8a255c2ba8b6f0a2a1e142098799193a14cc0bd896301d6003c2ac895d0dfe336c319838b045a0da46778cfb0a2624345e987d515d23634093864b004636e40db866b00a6043c05484730e7e0e5c68886990592062c33a8d0d19ee338c2d185a50b5e00140aa40a992ba243434486830faa15144ab85590c96082436a879b0d9214ec1c182ed0c4212cc1c480a881d3259c009837b0d6611442d084d9004103661c4860e815315c4213407d92c6003c4aa82e700521564075864b00a60b9403e8965036e014c4b1800f12aa0b9c12582e50b4200a42a28957013a008c4b480431392049c2ac80eb0c961f54054800f11161f540db805312c62554173824b005215144ab802312d2010c4e4864b0cd603e43cd859308e61a5c39f84090a4e14a435440a992ba243408780050e8219ac15f856f05ba102430781ac800b0014398868a8087010c4b181ee80fb03d41788474808700a42a28957024e258c0db8955008601f400780d900a606dc014854512ae25544b1800f05ce010c04d80eb17fe2e0c5808623171606bc12a857516de14543c2864b004625a464e8cef0cd6094c36f860f01d22554173896904a61b7c04d8d8d0a8a255c0938db91706002c33584c1088235ac02a84730a7e12bc3a480690152356c3ea83a31116164c10d86250d76196c37c8d19066e1aa412285290376336a074c95d01d212842ae40e98faa258c17385590a56157206cc2a712c901f64b3801300f9027618b86cc80ab15144ab855904121b540008451020a165c2c9404392c6255417380290a8a255c09381b700a616840a48963001e2554173805305ca00a42ac80eb0c96010c4b1800f12aa0b9c02a802901d615641b586390c96014c17285470caa0822021c11d12c900a6007802312d219ac02980430e320f6c251849f01d2113445c809d0052081c0a84029836e19ac0ad896312aa0b9c12585a1005206dc335815b12c62554173871907b6127c251838d087603e406c895c8053259c1be832f0e0a00a41c740438cd6056c011896912c606dc021820301f60e9409580b481f719ac24c4029805219b206cc66b0e32127c251838d07b60b041d08686813b255c04e842b11261b5406c83ce816b258c1018346808703ec4b1800f12aa0b9c0118969036e19ac02981630146128c24f85a104d2092c021820702a1010e24f84a3094e028c4b182e7066a0e941ac82bb0dd2010c12e80b5023e04d40a441638cd612620adc0a30931054644583d110ed05264b3837d06f61c1426c413592ca11fc33580f5037a11ac17f81510082012a08ec2d701e903ee00789570a020caa06cc43310f2061c0bf407d8d661142011c1350046192c1d8402392c6003c495813512aa0b9c483868900fa06dc33580530a3209a4172802301b2241c49589630cd61fac30f82f50e3e0fac2e081890c5e165c21d40d992ce0df42a682ed098e197425185e501d2113445c80d912560f6c21d8459110a0e54367868681b316c414785ed07cd008e495866b12ae0274215889300460dc407d83cf072a03642f3844d0c7a22e40bf811c826b24ac4b181b700a6257409a80eb0a8a15644ab854d0e4a259a09ac07d0cd614644ae800f1256258c0db805312aa04d435785a105ce15344b387eb0c3e0f5417a873d09320fac25181bd0ad603e428483510bf104d6495866b12ae0274215889301f60f3c0a58325030e04d424f85e50ed504d6495849881f325541c1859701c208c407f86f480fb01f44ae80f90c960ec207cc07d12ba255448386891256258c007805301f2028c251849f0bca03a410082e7089a259417288b900aa05b421d887702fa116402685b10b820a3a07cc07d12ba24ac335865c80fb014c0db80f912c615344b3840d12ca1fac495866b12aa01f402981b701f2258c2a68967125619ac026849901d61564392407d87aa09fc17a873d04120b9c24c80a30bce01f40de869a81f312fc007c00f12d224ac331408589b211442d0404585ce09d2007c955036e014c4b181ef05ce003c4b3801306fa09444b181ef026a255c0e98566801f32744b1843119122e0c0058b010c462e2c0d7825509d204d45ff829f0a0602144aa8627001e363467781b70cd6014c3ea890d050a36e41408575008a165c1c7859506fa2dbc28a878508261e6436d85bd01f234640d08ae90292258c042895501f2068468c8431193a32245c1800b1602188c5c581af04aa13a409a8bff053e140c14085750faa06dc02285970b2a2dbc28a878508261e6436d85bd00a60e3c1be8d6b04d619ac1428db9121a0b0417381ef13921a24313800f1b1a0b2c13a857d0a3203ac09380e902b6112c3e6816308fe02b40f382f10e7e1ed4290831e82c733bc0af8163044a142c1d189630862336c2838d5b19f6132c1778ce3022a1d120a4c96519b2106405685070a1633ec68886990592062c33a8d0d19ee338c2aa853303e6181c2bf815481f302144aa81b7026a258c14080450b2e0b040f7862700a60ad415284a10dfa1a7c0fa85a102b602e406e84d8808b04d4042896305020b044aa82e703de19ac086804508fe23cc26980f9094e08ca07cc0f9121a049c10481f90d92044c42f824881f3146434387e70521) (ReplayFast.packedGroup 6 0x258c2188c9d008603ac0178db912d2129c6448967000a19ac029800b07b60f4c5ff8099004a0e2c00485c90da6255c5b787cb0a061a7c0f586d10bb21e6436d85bd0226322464e81eb0da217643cc86db1b1a258c2188bd512ba336c2838cdb12ce0e8c093838d0d3e0b2c4b181ef1ad633bc3768cfb039e144c10f8065033a08f411f8bdd0516155467184c319ee356c14e851d064e36146ba8631058a34346818d0504360a4c0d5400b800a00244978043005e36e44b484a70cd6002c2e4849a801703ac31c8cef12c610c464e8b83001615145b781eb0f961b442748c890bb210dc2818957024e24bc165825303de2f544ae896700a6069434f838d0dda1b240e7821f0916067411d8cdb17fe126c1b487990d4e1b6c2838cfb0a2601945ee828b0aaa338c67b806d1b1a1a041ad8379042e0e4c019813702c213641db81db077601e4030853c80db356c261829d12ce15144ab812712c610fc1628d0d043606c44aa406792ca1eac23f80eb094e0014335805300121514062806309ca02642e483a9038a25540d8809b015101965de8bc680c703c41f64043925e0014253825a805f00142e5866b06c9009e2e5892d08f50096497854504b5003e3c2828c8013171c2ac856c800b014c0db80050d4e16fc2e5895d004a00241318329025e25a417e83db073500260128963004e015c4ab8067001211fc0db8053000a16fc4ae83790886259c2e586470cd6080c017800f054e25a417f820307b6255407482b906160992013c96512c619ac00480050c8a16fc4ae85cb12d200941f8825304060f6c0db805306f2110c16584ff0616133c4aa4009991200145ff8b010c462e0c5c581af0b7e1c9c3cc8c9d0db6258c218895d004a002402b89570aea2dbc28a8bd50f0a2f742d485550c2a172c4b4835b00a60de4033805b11e611fc4b383a30e2a17ac2de81b7088607c46dc86470c9217242e38cef083233ec2858d1106aa0c2c01383db03e2094c16584cf12a9009e66c8d5b19c60a7467b8d0d058a18c403286751a321eac34f8721091a18fc2e6864f0eb60304259400992c610c4644800517fe2c043118b83171606bc2df87270f32327436d8cdb0a0e1c542f585bd19de33ec289896512ce0e8c0db8053004a25741bc844303e2172c6dc896917aa192435383db04a60b2c6ad80270aea04941ad834b08be010c0ac80dd09b2089418585af1a220a740048b6f0a2a1e145ee85a90aaa338c67b8d0d058a18c403281c3082a1e840578ae90366027c03683b6804f0b2c00285cb12d2094c2df895d004a0f6c0db805312c60de422181f10c8a19ac34786d30002133c4aa400982c20d6c165896904a60f6c0f881390276076c10c83bb047a0cb40048164804b014c0db80050d4e172c2e386450b7e257401289690bb60f040858191004e259423f866b12c60df42a6815312ae17a4347888d0da60bc427d86b705f6124a013c66b12c6153425f82cb02160df42a681ef02a6255c2f78077111a1404020821d09f9009600280250c9219144b385c70b921b544458432804b259c3ea80b501ea2dbc002864917062c0428a85bf07de1554012896303de259c2e589690c8e19142e3895504d60b9c06f80d90326061c0c2887501da1b4c17886c9022d00960028bff16022e0c3228649036e014c2e385c90b7e25742e589691b72258c2188623171606bc39387990e2a08b464e8c890db616f430a89670746259466d8ce301f60b2c12981ef0aea36345ea86a712aa0b9c0cc80e90002072c369821f01da08ec219887506c611e42cb845715d203fc0418027004a01ec1fc8063055503ee6b58d8d024204146ad86ad09961a7c68c40f592ce0014322864901ea068c446850101da18d436940f592c610c45ff8b010c462e0c5c581af0b7e1c9c3cc8715045a327464486db0b7a35ac4b38d8d0b9636e45ea86450c9217242e38cdb0a0e068c1d180ed0d3e1b4c68c816f1ab618ec26585e319c62fac5de87b681d3255422886af033d02d64b387d512ae001432485c90b8e13b44ab8967000a191432485c70cd602d44b285e90d1e068c446850111e61b4c178816f08fa204a06fc9630cd6255417380d9064a053436381a10999036623f866b0c7e1cfc04d8482816b255c4b380050c8a192421a896303de19ac16585e90d1e17bc0d1888d028a1b4c020816f029e111410e814b07b202d428086670d5216e429481bf09f902d60e081690b7102a606f824a80fb156429a402f80a600bc1a4804b12a9010e101827080531e3c20540238d7e09f2007c7af094e18fc35f88f30e42170c17d888b0ac90016007802912aa0014497896305ce189c011896904a61572014c2a712c90016014854512ae00140db802312d20f6c4b1812712aa02d405280a7076e1a02002c0290a8a255c0938963036e014c4aa80e912c607bc021800f00fa0ad468c89550136014c0db80290a8a255c4b182e7013a1564325866b0faa001400780531602008c014804300fa222c3ea82b51a32255404d8ae9036e15144ab896305ce02746b58d8d07162ffc5c18623171606bc12a857516de14543c284130f3208b4093864b1b723274677866b08820154239853f1ab61aec39f814d0e9201a42c985270d5220e4294857102aa06ec34481f319b62f540bd83690c6602bc0c78342800b25743418689121a)) (q (ReplayFast.packedGroup 6 0x4440a785ef0b7e24bc308849908aa00fc255868908720f44223817f10f900de01d896505b619bc1708071017a00dc10a808b050d04d60698066825f1f04106412b83de1ee2092c95d17a610a438d411d8596073208dc1ff040a03a208bc20b047102161be895500a2043c0f782e712ca084c23f88f309a6021405184a309060f4408b84f90ab212041768640822f179c17886dc822b254c3d583ca821f255416582530cd607bc0f682e706fa084c2be80fb04da042c083895d0606128404240fb8c4e24bc3e7408586fa2554028866b06de197413681b7024e0824083837b0002021207ac3d7077e06d2079c96712aa1272078c5430b9d03b6479870b0a520b1a075c6ef0c6d03960ca82de803f24bc34e401d88d2102a00bc01f003a005c4a9809b0cbd037e58984e1162100d6120803481b3084c25e40c9860e03da062c5c70ab21b2a02fc2df00be069a044c9570112050a04fc209013d030600686c4816b07ec174404392d2172c021402f805e324a054c6e70a8a24bc1f184ab02a1022604484d8813f18a412d400d82460032041c88b0f4e162a03cc6690b9211dc2f8406d8f0a0a845c140678cb207f2032ccfd0a2610b2031c2530ce501565e983f705422e0a029c92b0fbe160a001ccf71ada1054216848f1afa35fc2bb859d000500ce10183a6806304942ea402583220602011c9570a8a2234280817708e1002e0f7835880130024005802512ce127c251888b087a008a012c025000a25742df8030804b002c004896312ce00143358053087a00cc04c86d301ca009426a4033800a259c00580090cd610f41398098804b1d344aa400b92ce002c01280050c4e25a42e583d50e7a1cec10486b8801700943138cef19b600246b58967000a19ac02983db1b1a2ffc01983a30faa12fc4458963193a15d45c180630b7e172c2e4895d1b72002c36a8d190f0e1ccc2198383044e2dbc3e5838b024e0e4c0f586d10bb2057c3cc8225045a0da42858065004a0f6c004862712ce222c33580050066018c2e486d5086616fc4ae8963001625940d880550089019657f851500c205ec3198cfb1a221a64164851d064e36146ba8d5b0c61018e012862712c619ac00289650936028c253895500890096012849f0b9200143358098804b259c01289690b96238c481871e804b00944b1896512aa0b9c3e740439256198a018c66b013100964b38009094e001449787d5004a082412d400b925e1f54005869c804b1b8c39a83e8801703ac2954009804a25944b38009081a25a2004c02519b2002c31380630cd600142df85510a8a0e2c6448bff09be2c045c18b8b035e1b444ab857516de14543c284130f3217ac1b48967006603541c284a3014625940188db907b636340048cef08320bc4364850b083233bc4aa847f1a3232244b3805312c632740f7843103420b9c36d84830a0e1a4467d80431a2201fc34c80c90592062c1d681e480c7259c0128965081a36e420c8cef0cd60014005803307b636344e4862708fe3364004896303de018c1a284a30bce255417882e70afa23cc35b85f480c7258c2188c9d17fe346464485451706255c5b787cb071615d40f587270a061e641b486db0a16141c67d8d110d320b240c586751a1a33dc6718555053601865ea85048017002c4b38025001200144b1896511e611fc0f780610d6e1c8c2fa85b70576028c1b7406185820352021c90d0ec617dc17d850f0c31002e0058955014600944b2847f0012259c335896303de0684173872b0dd21a4447984ef075611ac3b2400b92aa010c677826104ba097c4b1802512ca11fc004866b03421cfc5ff896511e608dc4b383a312c6068457484df05ce10c40f78c9d081a36e420c847f19b234646448d6b1602356c00580b10ee20554350802d08a206bc0308d8d061a118a005cd5b12ce0e8c26f84310832257468c8d6b0016255c3e5811f0642018408c8d8c8087010c4aa40618e4e1c543cc86e08087258c0f7802512ca19ac002847f00120ae408d82dd01ca02642e386d311e60bc435b83aa804b19ac01285c9093e001404c4025804a259c0028043004a002400280610c4e0e140518955008a258a021c96312d224ac2df866b00861984075807c80c3094c165800900c2028c15e896280c30094002836e804b001401284a300c200944aa80a3001201144b1406192ce25a449585cb00fa1ae2021c9691256255416581ef05ce15f412b83d48067171c2ac8550804b259c002866b004a25a42e5892b0cc203ac03e40258cd6001400489630132172c6dc8bff086207bc64e82531a3232244b3805319de00cc31383db068a3634075854504120e340318b6f07161f2c0f585030da217643cc86db0b7a010c079802519b613342b789548087258c2188c9d001215141c5850319122ffc5b781eb0f961b442ec87990db616f44b386c901d6172c6dc85c71a3200143358053028a111422483d909c6009466d847f11e60bc408986b70676214c42f82fb09220b4435484b70eb2092441a88330bc21ed4484897502ce0ddc26240338012258c0f784f312a900be3a383c4804b259c1d18d5b191232742a28b6f03d61f2c36885d90f321b6c4ab85751706258c2188bd512ba35ac2838cfb0996144c67182ef0aaa04540d88aff0769002e3ea834c80130024253800506dd0026021895d00ce) (q (ReplayFast.packedGroup 6 0x10c4b28253059e258c00b8207003a000c3ea803f12aa026c0d88051006a1a5c1d380d1009e1e7437786f10b2a1b4c01d821d017a011c1b188530169011e3ea887d024e110201ec965059e258c00b82070b3e24bc3818954802f005c04d8954802f00cc00187d5008e24bc3998963002e044c479801d007e00f4169803b03de014c05c8791024e156c104805d0da611dc0d480cf0111014e01f81ef009f25540d882e700a203e2023c04312c606844aa403d8f0e25540d882e700a2165c07c8105023500de3c98b8b1705005e4b28033008600fc00e800312aa005c4b1800d92aa00d449781b101360144173824b059e00ec0f78037043a0034179812702b100de4aa81b101f21e1a01ac2530ade07ba00ec01d00062574160804312aa00dc4b18035034100de4aa809b003a00cc001895d058216fc3ea803f12c60b9c0288037125e04d409787330f2221dc0fd85bb07060d8c2a980b30dca16841c781ef027a00f4023403792aa010c0d0403581a61a7a017c7d5110622843c6401d8066010c4b28253059e336c4ae85bf08522f4c57584df00060e8c01f85751b1a255458087130b1a026c3c986d1082e007410386971912356c1fa8bbd178e04942f5836912c60b9c0ee856f01f62ffc01380c10f3a14cc6dc8b6f0aaa01c418087bd19c635ac032401d95d6137c01f85750e261e4c368841712ca255400b809b0b1a2c0466d895d0b7e10a45e9803300061f541d180431b1a258c00e83dd04421ccc5ff806d17062dbc3cc85330b4a0e1c01784f70dee169c1ff804f191210c402284031ab62ef43c78027048e338c6dc8cfd0a2610b46b580350e2e00da027c03300061f54021803f12ca014400e83dd05ce026c167895d05822434445859310ee0e0c093855b03420ac429580e109121214043401d8086018a001c003007e03cc4b140038006259c01f804312ba16fc00e83dd12c6021200ec95d12c6255402181a1125e013a001c963007e03cc019800312ba16fc214807912c607bc21883f512ce0df401f8aeb09be10642ba804312aa2c04389858d03421e4c39080d30da2105c02780c117fe01b45b787990a6613dc6778c9d0d4a05ec0ec85bd0a162ef402a83c51926168c00e8cfb00a61b9c03a831d041101d62df82d3000623cc4aa803f007600cc4b18967008601440f782e700f2068419780750486034c39086bf0f4e1b9c0a88083095a1074038817280a73274001895d0b1a00cc0298db908522f4c20c803f0aea363464487a119ca33dc247826f1705013e00180430342034c39081ef12ce0df401f804f04ee06f409082590d3e1a940ec831d013d01e64b1859f125e1c044aa402586d21432001c967007e010c4b28963009e000c03c802512a901e601f85bf0086043a038c0170136013c01d80350e2e04840fd84a8800700fc4b180f315d6137c01f85750e261e4c3688417193a01c4019804312c6013c4aa80250b7e093c6dc842912ca005c02882e701361634580892f04a6336c4b38d8d07ea10c40f780630a060d9c19783d307ae33bc5de836917fe01b4080823f047a01543cc83c50a66036c2d1835307660ee41998ce319f607a4289813f1ab60a0c001820f0f4100d61be81ef006a0362038c95512c6010c4b2809b008900fe0198957111a151401f87d500e224bc33e851b0f3a1bbc301407192c6010c0d089548093206c354403f809223cc4b1896706fa00cc4ab8545111a19a42808111008600fc040808d06121f8c18280790d3e02a405b807112a902360198081125e255c2a2888d0a36068c3ce86ef0c05020602189630342255201fc0490066255c280866912ba020449780d3011a108c01f408192c60202046c92f12ae151404686e702a1020602181a112a901264b1896706fa00cc4ab888d0a8a053c0218965017e0f7404b895d0782042c04080c10d4e171c2e4869f0e660c243f0830508a618a4024825a8103020404d895481032594021896312aa0112024c1b70322176c04081a700920742060c3dd0a8a19a438c86110f3a12ac1e88732812f00cc02180bf07ba094c4b189570a8a1aac33485bf0cba255425d81ef0ade025c01f40bf8086094c167896303de135c4aa403380660f6c021403380662552054c6bd1092201a019c033015206c404d80bf12c60d7417380510c2e0de437a85a1042102fe1018962806700cc4ab805712c500ce4b2804304a600cc4b140a981520f6c02140a992aa02fc4b1895d015203042ef8463061a09da060c969120e0b0a05fc95d12ca258c4aa8203059e1b0c2c0836c815324bc4b1895507be1c0204bc6690c2202a2043c157063204340db841080e70004369402580a225740d88967004a257408582f6804b145c4ae896700e6042c1e0837d024205e4012407392ce04fc29b819e80d700ec02182db001a035c039845b02b6030a006c03b05b60874035849d12ce1f540068051036213643848087033e11e42d981c710fa022e07f859680bf01ec02f408780d605c2038c95d0362010c1e0810b125e1e441c189570cd22234399814f08660c243f087e302d60c1404386290ed206340c880fc80bf0bcc02f403786fa014409081230076259416d81ed0182025c03882e308b602fc0998455006e06dc080838e807f255c2a286690b7e24bc24c803f0956195c35a403f92ae19a444685010a8a) (ReplayFast.packedGroup 6 0x158434c8d5b074601e2031c0290efe00f403880628017002c4aa401591de0052042c95f125e255c06280850a8a1f84301408592be24bc4ab80c501d61cca01bc95f0a8a00da01eccef007901e628e807880c70bbc34c806280ef1e8c292806503ae017c043807680fb15840328699010a075a031c70d00ea018c036807c810b1c34036805e8107065c0cd80d680ff137c03f895880ef361c04640639b0a018a036cd85011901966c6806480b316f4036403d885e01b2018c785082500662008952800f0c6c0034015923a0162006c0c112bd002e00680d312ce00544a9800b0722256c17e895f094e256423283750062255a00ac96312a6034c005803d001a0064010892912ba259c24e858712be255c1e68014807b034c006801912c60084005803d12b5008617387ce8033256c06983dd004200644ab40158512005405440598f622224233400b92c6256c4ac896706fa003406981ed12be254c335805904a60b2c00582e703de14c43e784cf014e24bc183810704f6060c136405992b6034c1ee8059004325644b1805112ce0df44af8545001a034c4a982530596008417381ef0afa03041cc85bb12ba1a9c1e0810b0bb606440a98077062101664ad89570033257c4b38963093a25742df895906fa003406981ed12a619ac1ee82530596006401082e703de039c2be830307c21cb2006c00d12bd00d639086e8801b003401a895b12a6004e4ab854512ca02b42d680dd084a1c8c06d400d92be25644b380d3001a01644b18013018600d40908259037a07bc173895b12a619ac2df896508fe026406a80a30e461cac040c96511e61b7202cc95b006a16fc497895312b2259c4b182e700a21bf4040801912c6254c4ac822f03aa24bc31681b704b2114402c400d81a60f744b1803512ce254c4af895b0b7e19ac4ac837d00a20064173808312a6259c01a896312b625944ac841919de336464e8431093a13ac28183690a162ffc26f8b8300fe1b4420b8799001a257c2e98c890db6141c2b080850a662ef45e3408592a619ac4b2847f01a60f7420c8cd91ada23cc05685d30aaa338c67b854b0592038468c83db1b1a0212041c9570a8a020c0ad8059017e22340a740e792b20df44af85bf0c5a1bf415a81b70b4212f2070c96512a61eac39084a70ece1c4206ec5bf12ca11fc33888f30a0217ec056888d09a61514355868f0b120f440d2854f05f60dcc35e83e50bfe12e41b7401186fa014400881d5022d00364af84d30cd616fc100808f0122003206dc96505f623cc11b83af092d03666448780806b00d44af409385e2179c297403592c6254c06c895701a6259c4ae896512b20df40d88051006a024c4ad895d0216054c23f89570ce20f04446850101b6053c0c880bf09f9036e35383f281b325744b3849c81a7034c4ad40d7861e1e943cf40d38086257a005c00b12a503164ab8677018900b60168958818b152434740bb9256238c06280ba81a312c41a740cf92a611cc19f407382b601cc22840b592a62554173888b0faa034433586e70702033c23980b4809715ac4a9829908e60694000819f0606012c16e80410785021633c87a30a4a01940eb805f05d6356c04240d18ab61bac43b40cf92b225540d8878d10ee165c38b8105023601a6173806880e31f9403840c5925617742ac8498817f040405f405992c62554028822f00b21642061c1ef033204b2029c55b00a5030633885450cb902fe0a08152817b1b5421940b792c6038413380dc816b1d2414c40b385ce04aa054c671094e0e7434f409f83ee01aa04dcc9d0db502166c283a30109025e4b4873712521fac22e40798e1a363403c407f80fe0aba046cd8d05d5022664e82ac810f356c2b940859ada259c6c28d871afa35fc2bb8d7106720b32041c1b708c102061be859880ff166c36c407d80be075a016c0e70b3600b203cc0651b0a0a5c175805e80eb18c428f407199fa344a036ccfb0a2101ae35884e880cb36e426e40639b72072202fcdb9078d01763f084c88093207402440558dda0692029c9ff00f9011e25281e2807f1c244ac403d8b8a093a00dc01b12b500ee2a68958806f1a8c4af4015802a257a01ac1ef042500ce25180f0803f03144af4017877a2572006c55b07d5000e01980030faa005c006801f125e258c01a85bf09a6019c365403592ba03144aa809b05ce01440d8876d00fe0934033869f00a621d200fc04312c606844aa400d802e000c01f8965059e258c01a800d040e00dc37386ef0de21b4c01d86fd043a007c4ae846d0dca056402f8954806f0034103896300862594129856f12a9007e16084a10d3d0036006809b12a900364b18965059e07bc01f803b0066000c00b8035006e007c10e8043001a005c0198043000625544b1805105ce129c01a866b0faa00fc2df890d010a12841c2865d0dfa08240db82230e6a1b241c1860d096900364ae80cf0019007e3ea888b0f0e007c379855b0e82013c4ae403792c6010c0d08954806b258c021896504a60b3c2cf892f057a026c4aa401d8c4600da00bc03f0066000c00b8963006a011c01e803b05a623cc103801d0086255404d81b10342013c37287210f161e7437786f100fe1b4c16b80670b5607ec23c806b0ac61c1a01ec6e70079011e4b1859f125e1c044aa402d805a1e4a01ec0430342255201ac03d0066)))) (q (q (ReplayFast.packedGroup 6 0x28c02289628027254c009895f0036257c4a9800b002619ac1b7801d0cba156c00b85590dfe1c5c4ac81b712aa004412982cb0032258c1c1822903de0084173806f063208c41eb874a8037255c0068627003500764af89550022189c0108962803700444aa802112c5005e64484df0026257c4a9836f170601fc368806b17fe0a7c4ac8575001a2dbc14d80310f3217ac335865d0e2e1a2434181b712aa002c21480111a32356c1d180170036002c4af89530cd6005c3ea83a31ab62ba426f8013170601fc368806b17fe0a7c4ac8575053600c43cc85eb0e2e2554580890d0b7e34643038963086207bc24e8d6b193a1b6c00e86090ab61564005895301261b24089885f0c15007666d80630af207cc5898b110b5e037c26d80690199006e5e9877705161b5c4b1843103de0b9c028801b19b600740f78253059607b43598302803b35ac0318c9d0af1006e00587d50ab625644a984d3013a021c104885310be1b24168801d069d004e00880130146255402289628027002c4af89530cd6009431380170faa0e8c6ad8bff1a32137c00d800b12be254c33580250c4e005c1d18d5b12b22574008825317fe137c2ba896303de25540d88051008a0b9c05280130ab215142ad8717170612745b7838b0f9605646b5829b0e4e01843cc84f7005a00642cb8069020a1d24025402d96020b9c028895d036207bc2188d1915d2322436b8cef00b215a404685af005a194200dc95716da12fc06285450a0222342ca81a3055e322433f8b8312c63274393871502de18d414d84310a061e640248cdb0db635ac031801b0af100b616f811c8027258c4aa82e712b201444ae81b103de10c42ba800b12be254c33580250c4e005c3ea83a31ab62ba426f809500220b2c5ff8d1909321da42e385c9193a004c0168d6b191202dc14f850316022e0c03f87270f321b6c67780590af2018414d82a116de19440458594805b222c05e40178b96013400b855b0931009600889630042255200cc00b0faa254c4af866b0b2610ec37d858f0d1a1e6a00bc5cb0175004e02280a7014a00841e983d705ce07bc4ae8253059607b41e0813f060604240ae8017076601ec06380e5065d00464a9895f0022004c4a9801112aa257c4ac896300a20b9c0f789650032128c335855b0cba247c047809101aa1a2434181b70b7e002c486847f0faa027400e80d103b2115c13c85ff03c10076005895306ee1f0c1ab401992be00444ac895312aa2594269847f00160b04043801305e2069410380810002258c3da87bf05ce014424180a3014a11441b7811f036e1a0c344866500b900464aa896312b201444a9895f0cd601dc2ad84a300220d140db895d0c4e137c04a8bff12ca1084644829f0862002c206841919b234646ad83a3018a2e0c01d807f1ad61c9c3cc85eb00322ffc26f807f0e4e1e642838c9d0db5006601282ef0a3a01940eb805f00da1c3434c8cef0ac10046580896312aa0b9c4af896500ee10846448953094606e40f7895d0016103423f8bff1a3219ac47980c512b206c40288575005a1ca450b803500320ae420780a50836107c16c81cf0d7a00745b7844f0e92004400587d512a611fc05881c1013203b2008c0791ad6004409f827a80f32ba426f8095053e1c9c3cc85eb1602257c0058965081a106466c895302aa04c40308301013500b64aa896312b201444ae81b100ee254c062896511e6002c3ea8b0105ce257c21084a3037207bc2188bff1a3201f416a84830572029412e82ff19de148c08f81050112254c0628b0115d2137c04a895f12ca1084644829f094606e44ae800b081a106466c866b01be106c0168c9d099a1c9c28187490f321b6c28380791ad604fc07b83668113022419d8147039e0284115408992a62594479823715d2137c04a8c89053e10c44af800b081a106423f8cd905f605540d68493005a06fc0e78727043e1e6416f85eb019235ac044409b99de01e2044c08900f101f64b288f312a611fc335844f0ece05d42c2874900fa070404cc2df06c603ba04acbbd013d01de4af896512a6077c04c895f0c4e258c4aa8d1912a602544a985d319122ffc26f8b8300fe1c5439387990bd625644b288f300161f546ad8963086225744af840d0832336468c83c9193a255c5b786db093a15d414d85071ad6018467780250ac20bbc34c8076812b179c0d289530ba632245ff84df170601fc38a87270f3217ac4ac896511e6002c3ea83a31ab625744af840d0832336433580950b9206ec31b802316de12742ba829b1ad60184180802505de147403281d700be01b4386869919de158204cc95312ca257c0ef895512be254c04d89530ba632245ff84df170601fc38a87270f3217ac4b288f300161f544b1843112ba257c206841919b234641e48c9d12ae1b6c24e8cef0131026e2f381a512a6174c6448bff09be2e0c03f87150e4e1e642f5896512aa2574479800b0faa258c218895f081a106466c8d190cd617240dd8023093a35ac67780790136141a04cc5071ad601e2046cbd512ae2dbc2ba80ae80f3356c012807881030b0404081a4810f0b0408981a480fb25940058953010e23cc055407985de01e203acd5b074601d4386806500da017c14b893103ad0166014805900c60bbc66d851d083201f2043c7d501d901de4b2841919b2174c06c807680f3) (ReplayFast.packedGroup 4 0x1b2449787d50e66255c4ac878d1002027425a400792a6257c00884a7010a00444af80070b8e172434f895d12b225540d8896300a2004c00587d5012e24bc4a984a703de0b2c129819901ea02d4004855b0e2e019c104805502b2006a004c95d12b225540d8801112be001c2e38963001624bc0288953094e02d40cc81ef0b921a7c24e8009002619ac3c88433009e165c1b1810501d201cc0e580470565001e008895f003215642ad863912ba25644aa81b112c6254c49786fd02b20144009800b0faa025c25381ef0596094c173819901ea02d400e8c9d170601fc26f872712b215d44af80190a8a2dbc14d800f12ba0044497801312c6002c04b895507de05ec21881b10ab201444a984a7093a19ac05a8c890af200a407a86d100d60a8c28186fd02b235ac6ad8015004e1eac3c58cdb005e00f43bf8071053a01d401080b906c20d7c4538007002d00860f78039044a005a00ec01d12a6129c3358473073e032c4a98473019e0c54020821d01c5007634f80670412015400dc001039e03a410f802b007d005e00b854a8033254c4af8011125e186a00bccef19ed004e00587d512be00444a984a70cd625942e9847f022a1eac39082b711e6258c081817501562554056802305ce25744ac8051036207bc03e401192be010c00889550026)) (q (ReplayFast.packedGroup 3 0xdc00f85c9000a1a7c01986370002255408c800a801b00344ae400f92b200240078013000e14e427f830b061a030c4aa4013925e257a008c00703e2194c09681290e85003e0038957001e001c0048011125e257a008c39112a9003e4b2895f00ae2562005c253080d00264af8955001225a42e589530cd6002c48187eb012e014c49586c102b602ca004c969001610344b2400392be000c4ac400792b6258c4ac895f0022001c4aa805112a624bc2df800b0faa1284160869f0e66255c37e802f121a19ac00a84a703de0b9c365838508de156c10481b70d12015431c86c900120e0c02d809d0966017441a80828013) (q (ReplayFast.packedGroup 2 0x254c33584a7000a259415b87210f5611fc003800106b607c42e988f30cf6256407080ef038202b416f895d12aa06c41738684800b002400383db000e00044ac800909fe0c34185800b12a90006004800707b6255c003800112ca015c4ac400192ae254c253800f001a25644a984a712ae003c00480070732) (ReplayFast.packedGroup 1 0x4001895a8003256c4b1895f000e002400083db12b20014004800700020e444aa400592ca015c231895706160c3400889548003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x82000804000000040004000000000000010084020000410000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x82000804000000040004000000000000010084020000410000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x82000804000000040004000000000000010084020000410000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 58, 77, 86, 91, 100, 158, 174, 206, 215, 229, 235] 0x82000804000000040004000000000000010084020000410000000000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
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
    exact (j11.mp hpred)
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
