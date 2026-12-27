import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0xb8569236)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x12363f272)) (leaf 0x1c23646b859))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x12b8a6)) (leaf 0x2023045e8a1)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x157ea8290)) (leaf 0x1ea3946a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x124898)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x102169) (leaf 0x13d673282)) (leaf 0x3d8770e71c431853066))) (.fork (.fork (.fork (leaf 0x18e19c27847) (leaf 0x109e0c416)) (leaf 0x3b86f0d019e3284704e)) (.fork (.fork (leaf 0x1aa2744c895) (leaf 0x1538f6)) (leaf 0x7e0ec1b833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0xc8589310)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0xee1a433847) (leaf 0x13365f27c)) (leaf 0x1be35c4f85f))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xfedf63ea)) (leaf 0x1b633c668cb)) (.fork (.fork (leaf 0x19a2444688b) (leaf 0x165ec4586)) (leaf 0x79072)))) (.fork (.fork (.fork (.fork (leaf 0x101127) (leaf 0xe35bf24e)) (leaf 0x17e2dc59837)) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x148e8a288)) (leaf 0x1f63ac718ab))) (.fork (.fork (.fork (leaf 0x1a214427849) (leaf 0x114e2226a)) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1de39c578a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 2 3 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 32 7 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(inc h 47 7 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(bitC h 51 0 0 (by decide)),(inc h 40 3 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 51, 99] (by decide)),(prev h 25 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [25, 27, 29, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(prev h 6 7 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(inc h 37 4 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 22 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨⟨(up h 70 [69, 72, 102] (by decide)),(prev h 51 7 (by decide))⟩,(filled h 56 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 0 (by decide)),(inc h 14 5 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(inc h 43 5 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 28 6 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0xc157b2f4)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x13c848)) (leaf 0x1c23746d89d))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xf7de825a)) (leaf 0x1ae33c638c3)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x14b866)) (leaf 0x1f63ac6d87b)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0xdd5b3364)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x142e7e284)) (leaf 0x1f23a4738a9))) (.fork (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x1348b8)) (leaf 0x1c2344668c9)) (.fork (.fork (leaf 0x1b22644b889) (leaf 0x18bf102ae)) (leaf 0x2023e440879))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x122894)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x137e684ce)) (leaf 0x1ca38c62865))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0x103e003fe)) (leaf 0x1da344668c5)) (.fork (.fork (leaf 0x14224447889) (leaf 0x1706d929e)) (leaf 0x13a2340e80d)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xe7dc838e)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1468dc)) (leaf 0x1de39c6786f))) (.fork (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x11b62f26e)) (leaf 0x1ee35c698c7)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1f63cc758e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 4 7 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(inc h 20 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 125 [117, 109, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(prev h 12 7 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 41 7 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 39 [37, 47, 103] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩,⟨⟨(up h 76 [75, 68, 108] (by decide)),(inc h 62 6 (by decide))⟩,(cycle h [60, 64, 124, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 38 6 (by decide))⟩,(up h 114 [113, 98, 50] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 23 7 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩,⟨⟨(up h 72 [71, 68, 80] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [6, 14, 70, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(prev h 15 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 119 [115, 103, 55] (by decide))⟩⟩,⟨⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 30 5 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0xbd5732e4)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0xce19431843) (leaf 0x126e46274)) (leaf 0x1f637c6e8db))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xf3de0258)) (leaf 0x1ca354648c5)) (.fork (.fork (leaf 0xf61cc3583b) (leaf 0x14a8e4)) (leaf 0x1ee39c6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xdb5af24a)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x1428d4)) (leaf 0x1f23a4738e5))) (.fork (.fork (.fork (leaf 0xd613c2580b) (leaf 0x10ce12422)) (leaf 0x1a233c66891)) (.fork (.fork (leaf 0x16e27c4b893) (leaf 0x184f022aa)) (leaf 0xde1ac2784b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x121812)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0xee19c23827) (leaf 0x13f84e)) (leaf 0x1e63ac738e3))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x101dfc260)) (leaf 0x1b633c658c3)) (.fork (.fork (leaf 0x19e2bc4888f) (leaf 0x14e8ec)) (leaf 0x12620c09803)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xe5dc4250)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x1021c437869) (leaf 0x14be9028a)) (leaf 0x1da3ac6686d))) (.fork (.fork (.fork (leaf 0xe615429813) (leaf 0x11762744c)) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x17a2744d81d) (leaf 0x1ee39c6b8c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(prev h 3 6 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 33 7 (by decide))⟩,(up h 109 [110, 111, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 19 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(inc h 12 3 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 26 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩,⟨⟨(up h 75 [73, 79, 91] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [37, 39, 53, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 51 [59, 35, 19] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 23 3 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩,⟨⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 53 1 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 15 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(inc h 44 4 (by decide))⟩,(up h 118 [117, 102, 54] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 29 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0xc4d82302)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x13d8ca)) (leaf 0x1c237c6b89f))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xfb5ef3dc)) (leaf 0x1d232463889)) (.fork (.fork (leaf 0x15226444809) (leaf 0x1626bd578)) (leaf 0x4f01e)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0xe05b9370)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x145e84286)) (leaf 0x1d239464869))) (.fork (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x111e1c268)) (leaf 0x1b635c6a8d3)) (.fork (.fork (leaf 0x1b627c4e89b) (leaf 0x2bd)) (leaf 0x1ea3545a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x123896)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x13ae6e280)) (leaf 0x3d0760e51c431052064))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x107607262)) (leaf 0x3b06e0d019a3284604c)) (.fork (.fork (leaf 0x1a22c448889) (leaf 0x176ee65ca)) (leaf 0x7e0ec0f81b)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x12a824)) (leaf 0x1822fc5b89f)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x15369f28e)) (leaf 0x3d87a0f31c434859072))) (.fork (.fork (.fork (leaf 0x1b21842c855) (leaf 0x11f637270)) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1be2844f81f) (leaf 0xb4561234))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(prev h 5 7 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 21 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(prev h 50 7 (by decide))⟩,(filled h 14 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(prev h 13 6 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(inc h 42 6 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 27 7 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩,⟨⟨(up h 77 [78, 79, 109] (by decide)),(start h 6 (by decide))⟩,(cycle h [74, 90, 106, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 39 5 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 24 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 72 [68, 88, 104] (by decide)),(prev h 56 6 (by decide))⟩,(cycle h [13, 15, 29, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 46 5 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 31 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 1 2 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0xba56d236)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x125643274)) (leaf 0x1b235c4c859))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xf1ddc256)) (leaf 0x1ca334628c3)) (.fork (.fork (leaf 0x108177) (leaf 0x15a6ad292)) (leaf 0x1f23dc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0xd95ab248)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x13ee76282)) (leaf 0x3d8770e81ce38853066))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0x10ae0e41a)) (leaf 0x3b86f0d019e3286308e)) (.fork (.fork (leaf 0x16e2644b893) (leaf 0x1548f8)) (leaf 0x20230440841))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0xca58d240)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x13466127c)) (leaf 0x1ce394718c3))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xffdf83ee)) (leaf 0x1d6334658c3)) (.fork (.fork (leaf 0x15e2444788b) (leaf 0x168eca592)) (leaf 0x640a813024043084)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xe45c124e)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x149e8c288)) (leaf 0x3b8760eb1c43285506a))) (.fork (.fork (.fork (leaf 0x1a214427811) (leaf 0x13683c)) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1422744d81d) (leaf 0x1da394668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 2 7 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 33 4 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 18 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨⟨(bitC h 58 0 3 (by decide)),(inc h 48 5 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(inc h 11 6 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 40 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 25 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [32, 64, 96, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 7 4 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 37 6 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 22 6 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩,⟨⟨(up h 71 [72, 69, 87] (by decide)),(prev h 52 6 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 14 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 43 7 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 29 0 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0xc357f23c)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x12ce52278)) (leaf 0x1ba36c6685d))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x12e82c)) (leaf 0x1ae33c63847)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x1616bb574)) (leaf 0x5)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xdf5b736c)) (leaf 0x1ea2f45a8a5)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x144e82286)) (leaf 0x1e23a4728a9))) (.fork (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x110e1a268)) (leaf 0x1c234466851)) (.fork (.fork (leaf 0x1b22844c889) (leaf 0x2b5)) (leaf 0x17e2bc4f88f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xd1d9c336)) (leaf 0x17e2c45788f)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x1408d0)) (leaf 0x1d2394628a5))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x105e04262)) (leaf 0x19a3144684d)) (.fork (.fork (leaf 0x16224446889) (leaf 0x1736df2a0)) (leaf 0x13a2540e815)))) (.fork (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0xe9dcc252)) (leaf 0x1822f45a89d)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x150e9a28c)) (leaf 0x2023c4748d1))) (.fork (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1388c0)) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x3705009d1342504601c) (leaf 0xb255d2b8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 5 4 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 35 5 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(prev h 50 5 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(prev h 13 4 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 42 4 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩,⟨⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 27 5 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩,⟨⟨(up h 76 [80, 68, 108] (by decide)),(start h 2 (by decide))⟩,(cycle h [71, 79, 87, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(prev h 9 5 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 114 [116, 98, 82] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 24 4 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩,⟨⟨(up h 72 [70, 68, 88] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(inc h 16 4 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 45 7 (by decide))⟩,(up h 120 [116, 128, 104] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 31 1 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 0 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0xbf57723a)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0xd619431823) (leaf 0x128e4a276)) (leaf 0x1f636c6989b))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0xf5de4258)) (leaf 0x1ae324638c3)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x15e6b5294)) (leaf 0x1fe3ec758db)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xdc5b1360)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x141e7c284)) (leaf 0x1e23a4738c9))) (.fork (.fork (.fork (leaf 0xa213c2580f) (leaf 0x10de14426)) (leaf 0x1a233c64851)) (.fork (.fork (leaf 0x1ae2dc4b817) (leaf 0x1887092ac)) (leaf 0xea1cc32863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xce595242)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x136e664ca)) (leaf 0x1e63ac71863))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0x102dfe3fa)) (leaf 0x1d633c6588b)) (.fork (.fork (leaf 0x19e2bc4f88f) (leaf 0x14f86e)) (leaf 0x1322240c809)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xe6dc638a)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0xea1cc29833) (leaf 0x14ce92522)) (leaf 0x1de3ac7386f))) (.fork (.fork (.fork (leaf 0x1aa15429845) (leaf 0x13783e)) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1b235c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 4 3 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 34 4 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(inc h 19 7 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 49 6 (by decide))⟩,(up h 125 [127, 117, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(prev h 12 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 41 5 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 37, 7] (by decide)),(prev h 26 6 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩,⟨⟨(up h 75 [91, 107, 11] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [49, 50, 57, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 8 5 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 38 4 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 23 5 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩,⟨⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(prev h 15 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(prev h 44 6 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0xc6d8623e)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x130e5a27a)) (leaf 0x1be36c6b85f))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xfcdf225c)) (leaf 0x1b234464889)) (.fork (.fork (leaf 0x13623445883) (leaf 0x164ec2582)) (leaf 0x6a054)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x12789e)) (leaf 0x17e2e45b897)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x144858)) (leaf 0x1f63b4758ab))) (.fork (.fork (.fork (leaf 0xe21442784d) (leaf 0x113e2026a)) (leaf 0x1b6354698c3)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14227c4e89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xd5da4246)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x13be70280)) (leaf 0x3d0760e81ca38862064))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x108e0a264)) (leaf 0x3b06e0d019a3286208c)) (.fork (.fork (leaf 0x16a2644a893) (leaf 0x1528f4)) (leaf 0xda19416825)))) (.fork (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xeddd4254)) (leaf 0x1fe2fc5b8af)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x1488e0)) (leaf 0x1f23d4728b5))) (.fork (.fork (.fork (leaf 0xc21742a81d) (leaf 0x12163b272)) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1be27c4781f) (leaf 0xb6565234))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 6 4 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 36 6 (by decide))⟩,(up h 111 [109, 107, 47] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 21 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(prev h 51 5 (by decide))⟩,(filled h 41 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 117 [118, 125, 85] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 28 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(inc h 10 6 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 39 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 25 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [18, 22, 50, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 17 5 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩,⟨⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 32 3 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 1 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0xb956b236)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x13a8c4)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xf0dda256)) (leaf 0x1ca324628c3)) (.fork (.fork (leaf 0x1ee1dc39867) (leaf 0x1498e2)) (leaf 0x1ea3545a875)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0xd85a9248)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x13de744e6)) (leaf 0x3d8740e71c431853066))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0x10a60d418)) (leaf 0x378680cf1943184704e)) (.fork (.fork (leaf 0x1aa2d44e895) (leaf 0x17e6f52a6)) (leaf 0xf61cc1d833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x120890)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x133e6027c)) (leaf 0x202384688a1))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xff5f73ec)) (leaf 0x19e3346588b)) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x1686c929a)) (leaf 0x610a212422843084)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xe3dc024e)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x14968b288)) (leaf 0x1f63ac6586b))) (.fork (.fork (.fork (leaf 0xe214427811) (leaf 0x11562326a)) (leaf 0x1b635c69853)) (.fork (leaf 0x1422744d88d) (leaf 0x1722dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 2 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 18 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(inc h 11 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(prev h 40 4 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 25 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨⟨(up h 74 [78, 90, 106] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [25, 29, 57, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 37 5 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(prev h 22 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(inc h 52 5 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 14 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 43 6 (by decide))⟩,(up h 117 [125, 101, 53] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 28 7 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x11e88c)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x12be50278)) (leaf 0x1ba36c6a89d))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xf8dea25a)) (leaf 0x1ce35c638c3)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x160eba296)) (leaf 0x2023f460881)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0xdedb624c)) (leaf 0x1ea2f45c8b5)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x143856)) (leaf 0x1d239c64869))) (.fork (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x110619268)) (leaf 0x1a233464851)) (.fork (.fork (leaf 0x1b22644a889) (leaf 0x18ff1862e)) (leaf 0x2023fc4087f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0xd159b244)) (leaf 0x1622bc5388f)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x1386694d0)) (leaf 0x1ea3a4728c5))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0x1318b2)) (leaf 0x1da3346288d)) (.fork (.fork (leaf 0x1a224447889) (leaf 0x1508f0)) (leaf 0xde13c1780f)))) (.fork (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1298a2)) (leaf 0x1f62ec4d83b)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x14fe9828c)) (leaf 0x2023c4778b1))) (.fork (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x11c63126e)) (leaf 0x1be35c63897)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0xb155b2b4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 35 3 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(inc h 20 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 50 4 (by decide))⟩,(up h 128 [126, 96, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(inc h 13 3 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩,⟨⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 27 4 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩,⟨⟨(up h 76 [74, 68, 108] (by decide)),(prev h 63 7 (by decide))⟩,(cycle h [63, 64, 127, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(inc h 9 4 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 38 7 (by decide))⟩,(up h 114 [116, 122, 98] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩,⟨⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 55 1 (by decide))⟩,(cycle h [7, 23, 39, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 45 5 (by decide))⟩,(up h 120 [119, 128, 88] (by decide))⟩⟩,⟨⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 30 7 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x11d80a)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x13b8c6)) (leaf 0x1f63746d89b))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xf4de2258)) (leaf 0x1aa33462845)) (.fork (.fork (leaf 0x1f61ec3583b) (leaf 0x15deb4294)) (leaf 0x3e47b0f41d03605c078)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xdbdb035e)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x14167b284)) (leaf 0x1d239c728a9))) (.fork (.fork (.fork (leaf 0xbe1442784b) (leaf 0x10d613424)) (leaf 0x1c2344678c9)) (.fork (.fork (leaf 0x1ae2dc4b893) (leaf 0x15687c)) (leaf 0xea1cc2a853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0xcd593242)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x13666527e)) (leaf 0x1d639c718a3))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1025fd3f8)) (leaf 0x1d636c678cb)) (.fork (.fork (leaf 0x19e27c4788b) (leaf 0x16c6d129c)) (leaf 0x18620c21803)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xe65c5388)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0xee1d439833) (leaf 0x14c691520)) (leaf 0x1de3ac738cf))) (.fork (.fork (.fork (leaf 0xb215429845) (leaf 0x11862926c)) (leaf 0x1b235c69897)) (.fork (leaf 0x1422744681d) (leaf 0x1da3ac668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 109 [110, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 19 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨⟨(up h 61 [53, 29, 125] (by decide)),(inc h 49 5 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(prev h 12 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 41 4 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 37, 47] (by decide)),(prev h 26 5 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩,⟨⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [41, 42, 57, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 8 3 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 38 3 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 23 4 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩,⟨⟨(up h 71 [69, 79, 103] (by decide)),(inc h 53 6 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(prev h 15 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 57 [58, 59, 25] (by decide)),(prev h 44 5 (by decide))⟩,(up h 119 [117, 115, 103] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 29 6 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x11f88e)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x12fe5827a)) (leaf 0x1fe37c6d8d7))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xfbdf03de)) (leaf 0x1b232462889)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x14c8e8)) (leaf 0x5a034)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xe0dba372)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x146685286)) (leaf 0x1f63b4758e3))) (.fork (.fork (.fork (leaf 0xa213c26849) (leaf 0x1358ba)) (leaf 0x1e635c6a8d3)) (.fork (.fork (leaf 0x1b62744d893) (leaf 0x63e)) (leaf 0x1be35c4f897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0xd4da2246)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x13b66f280)) (leaf 0x3b0740e51c431052064))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0x132834)) (leaf 0x370680cd1943104604c)) (.fork (.fork (leaf 0x16626c49883) (leaf 0x1776e75cc)) (leaf 0x1422741081d)))) (.fork (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0xecdd2254)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0x1546a128e)) (leaf 0x1ea3cc6a8b5))) (.fork (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x139842)) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1be27c4d88f) (leaf 0xb5563234))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 36 4 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 21 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 51 1 (by decide))⟩,(filled h 25 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(prev h 13 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 42 7 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩,⟨⟨(up h 77 [78, 73, 109] (by decide)),(finish h)⟩,(cycle h [75, 79, 107, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(inc h 10 4 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 39 6 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(pinD h 25 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨⟨(up h 73 [77, 65, 89] (by decide)),(prev h 56 7 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(inc h 17 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(inc h 46 7 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0xbc5712e0)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x125e44274)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x12c828)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x15b6af292)) (leaf 0x1ee3cc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x12581a)) (leaf 0x1822c457831)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x13f6774ec)) (leaf 0x3d8770e81ce388630a6))) (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0x10c611266)) (leaf 0x1c2344678cd)) (.fork (.fork (leaf 0x1ae27c4c897) (leaf 0x181efc2a8)) (leaf 0xea1942a845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0xcb58f240)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xee1bc33827) (leaf 0x134e6227c)) (leaf 0x1d6394718c3))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x130830)) (leaf 0x1b63346588b)) (.fork (.fork (leaf 0x15e27c4888f) (leaf 0x1696cb594)) (leaf 0x7f0fc1f03c0700c0)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x128820)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x10716f) (leaf 0x14585a)) (leaf 0x1e23b4758cd))) (.fork (.fork (.fork (leaf 0x1a214426811) (leaf 0x116e2626c)) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1ba2744d895) (leaf 0x1be35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(prev h 3 4 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 33 5 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(inc h 48 7 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(prev h 40 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 26 3 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩,⟨⟨(up h 75 [76, 79, 107] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [34, 42, 50, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(inc h 7 6 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(inc h 37 7 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨⟨(up h 71 [72, 79, 87] (by decide)),(prev h 52 7 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(bitC h 54 0 3 (by decide)),(pinD h 44 0 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 29 3 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0xc3d802fe)) (leaf 0x15629451883)) (.fork (.fork (leaf 0xd219422825) (leaf 0x12de54278)) (leaf 0x1ba3344e85d))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xfadee25c)) (leaf 0x1a232463889)) (.fork (.fork (leaf 0x15224444809) (leaf 0x161ebc576)) (leaf 0x7)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xdfdb836e)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x145683286)) (leaf 0x1f23a4728a9))) (.fork (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x11161b268)) (leaf 0x1e234466851)) (.fork (.fork (leaf 0x13e2744d893) (leaf 0x2b9)) (leaf 0x17a2d44e895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xd2d9e33a)) (leaf 0x1de2c45788f)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x13a66d280)) (leaf 0x1ea39462865))) (.fork (.fork (.fork (leaf 0x18a15422843) (leaf 0x106605262)) (leaf 0x3b06e0d019a3104604c)) (.fork (.fork (leaf 0x16228448889) (leaf 0x1518f2)) (leaf 0x7a0ec0e81b)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xeadce252)) (leaf 0x17a2d44e83d)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x1478de)) (leaf 0x1ea3cc69873))) (.fork (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x11e635270)) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x14227c4d897) (leaf 0xb355f2bc))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(prev h 5 5 (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 35 7 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(inc h 21 3 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(prev h 50 6 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(prev h 13 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 42 5 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩,⟨⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 27 6 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩,⟨⟨(up h 77 [78, 79, 73] (by decide)),(start h 4 (by decide))⟩,(cycle h [74, 78, 90, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(prev h 9 7 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 39 4 (by decide))⟩,(up h 114 [122, 98, 50] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 98] (by decide)),(inc h 24 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 56 1 (by decide))⟩,(cycle h [13, 14, 29, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 16 6 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 121 [122, 105, 57] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 31 4 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0xc05792f0)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xe619431823) (leaf 0x129e4c276)) (leaf 0x3786e0db1a43284d05a))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x12d8aa)) (leaf 0x1ce33c648c7)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x15eeb6294)) (leaf 0x1f63cc6d87b)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0xdcdb2362)) (leaf 0x16a2cc51833)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x14267d284)) (leaf 0x1e23a473869))) (.fork (.fork (.fork (leaf 0x19e13c25847) (leaf 0x10e615428)) (leaf 0x1e234467891)) (.fork (.fork (leaf 0x1422644b889) (leaf 0x15787e)) (leaf 0xf61cc35863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xcf597242)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1376674cc)) (leaf 0x1ea394718c5))) (.fork (.fork (.fork (leaf 0xa611c21803) (leaf 0x1035ff3fc)) (leaf 0x1d636c6588b)) (.fork (.fork (leaf 0x19e2bc4780f) (leaf 0x16f6d729e)) (leaf 0x19222424809)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xe75c738c)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x14d693524)) (leaf 0x1de3ac678af))) (.fork (.fork (.fork (leaf 0x1aa15429815) (leaf 0x11a62d26e)) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x1d239c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 4 5 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 34 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 49 7 (by decide))⟩,(up h 125 [121, 109, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(prev h 12 6 (by decide))⟩,(up h 89 [90, 81, 25] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 41 6 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩,⟨⟨⟨(up h 39 [37, 35, 103] (by decide)),(prev h 26 7 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩,⟨⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [49, 53, 57, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 8 7 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 38 5 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 41, 1] (by decide)),(prev h 23 6 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩,⟨⟨(up h 71 [87, 103, 7] (by decide)),(inc h 54 5 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(prev h 15 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 44 7 (by decide))⟩,(up h 119 [117, 103, 87] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 30 3 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0xc758730c)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x13e84c)) (leaf 0x1be35c6789f))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xfe5f525e)) (leaf 0x1d236464889)) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1656c3584)) (leaf 0x72064)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xe2dbe24e)) (leaf 0x1722dc53897)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x148689288)) (leaf 0x1f63bc7586b))) (.fork (.fork (.fork (leaf 0x1a21442784d) (leaf 0x11462126a)) (leaf 0x1b635469853)) (.fork (leaf 0x1b627c4d893) (leaf 0x1ea3945a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0xd65a5348)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x141852)) (leaf 0x1d239c718c7))) (.fork (.fork (.fork (leaf 0x18e13c23843) (leaf 0x10960b414)) (leaf 0x3b86f0cf1943184704e)) (.fork (.fork (leaf 0x1aa2d44a893) (leaf 0x17aeee2a4)) (leaf 0x7e0ec1782b)))) (.fork (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xeedd63aa)) (leaf 0x1fe2fc5b89f)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x156ea6290)) (leaf 0x1fa3d4728b5))) (.fork (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x12263d272)) (leaf 0x1b235c6a859)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x11b806))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(prev h 6 5 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 22 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 51 6 (by decide))⟩,(filled h 49 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 14 4 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 43 4 (by decide))⟩,(up h 117 [119, 125, 53] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 28 5 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(prev h 10 7 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 99] (by decide)),(prev h 25 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨⟨(up h 74 [73, 90, 106] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [21, 23, 29, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(prev h 17 7 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 47 5 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩,⟨⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 32 5 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0xb8d6a236)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x13a844)) (leaf 0x1b235c64859))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xf05d9256)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x149862)) (leaf 0x1ea3945a875)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0xd7da8248)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x107169) (leaf 0x13de74282)) (leaf 0x3d8770e81ce31853066))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0x10a60d264)) (leaf 0x3b8680cf1943184704e)) (.fork (.fork (leaf 0x1aa2d44c895) (leaf 0x17def42a6)) (leaf 0xee1cc1b833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x120810)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0xee1a433827) (leaf 0x13365f4bc)) (leaf 0x2023846c8d1))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xff5f725e)) (leaf 0x1d633c668cb)) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x14d86a)) (leaf 0x2102202402803004)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xe35bf37c)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x148e8a512)) (leaf 0x1f63ac7186b))) (.fork (.fork (.fork (leaf 0x1a21842884f) (leaf 0x114e22442)) (leaf 0x1b635c69893)) (.fork (leaf 0x1422744d895) (leaf 0x1ee39c5b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 2 4 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(inc h 18 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 122 [114, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(inc h 11 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(bitC h 51 0 3 (by decide)),(inc h 40 4 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 25 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨⟨(up h 74 [76, 90, 106] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [25, 27, 57, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(prev h 37 4 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 22 5 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 52 0 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(prev h 14 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(prev h 43 5 (by decide))⟩,(up h 117 [113, 125, 53] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 28 6 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x11e80c)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x13c8c8)) (leaf 0x1ba36c6a8cd))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xf85e925a)) (leaf 0x1ce33c638c3)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x14b8e6)) (leaf 0x2023f47d8bd)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x12681c)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x142e7e4fa)) (leaf 0x1f23a473869))) (.fork (.fork (.fork (leaf 0xde13c2580f) (leaf 0x10fe18268)) (leaf 0x1e2344668c9)) (.fork (.fork (leaf 0x1422644a889) (leaf 0x18c7112ae)) (leaf 0x2023f44087d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xd0d9a244)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x13866927e)) (leaf 0x1da3a4728c5))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x131832)) (leaf 0x1a23346288d)) (.fork (.fork (leaf 0x16224447889) (leaf 0x150870)) (leaf 0xbe13c0f80f)))) (.fork (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x129822)) (leaf 0x17a2ec5983b)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x14f69728c)) (leaf 0x1de33c5786f))) (.fork (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x11be3026e)) (leaf 0x1ae34c63897)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0xb0d5a2b2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(inc h 20 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 126 [125, 128, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(prev h 41 7 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩,⟨⟨⟨(up h 39 [37, 55, 7] (by decide)),(inc h 27 3 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩,⟨⟨(up h 76 [74, 80, 68] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [62, 64, 126, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(inc h 9 3 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 38 7 (by decide))⟩,(up h 114 [116, 118, 98] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩,⟨⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 55 0 (by decide))⟩,(cycle h [7, 15, 39, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 45 4 (by decide))⟩,(up h 119 [103, 87, 55] (by decide))⟩⟩,⟨⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 30 6 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 0 2 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0xbdd742e6)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0xce19431823) (leaf 0x13b846)) (leaf 0x1f63746d8d3))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xf45e1258)) (leaf 0x1ca354668c5)) (.fork (.fork (leaf 0x1f61ec3983b) (leaf 0x15d6b3294)) (leaf 0x1ee35c5b877)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xdbdb024a)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x140e7a284)) (leaf 0x1d239c728c9))) (.fork (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x10d613266)) (leaf 0x1a233c66851)) (.fork (.fork (leaf 0x1ae27c4b893) (leaf 0x1857032aa)) (leaf 0x1a233c2884f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x121892)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x13f8ce)) (leaf 0x1d639c718c3))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1025fd260)) (leaf 0x1d633c658c3)) (.fork (.fork (leaf 0x15e27c4788b) (leaf 0x16bed029c)) (leaf 0x14620c11803)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xe65c5250)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x14c69128a)) (leaf 0x1e23bc758af))) (.fork (.fork (.fork (leaf 0xba1642a853) (leaf 0x117e2826c)) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1ba2844e895) (leaf 0x1a233c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(prev h 3 7 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 19 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨⟨(up h 61 [57, 29, 125] (by decide)),(inc h 49 4 (by decide))⟩,(up h 123 [107, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(inc h 12 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 41 3 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 26 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩,⟨⟨(up h 75 [73, 79, 107] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [39, 40, 103, 104] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 23 4 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩,⟨⟨(up h 71 [69, 79, 87] (by decide)),(inc h 53 5 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 15 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 44 5 (by decide))⟩,(up h 119 [120, 117, 87] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 29 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x11f80e)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12f65727a)) (leaf 0x1be36c6b8cf))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xfbdf025c)) (leaf 0x1a232462889)) (.fork (.fork (leaf 0x19226444809) (leaf 0x14c868)) (leaf 0x5602c)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xe0dba24c)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x145e84506)) (leaf 0x1d239454869))) (.fork (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x111e1c436)) (leaf 0x1ae354698c3)) (.fork (.fork (leaf 0x13e2744d81b) (leaf 0x2bf)) (leaf 0x17e2dc4f897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0xd45a1246)) (leaf 0x17e2bc5582f)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x13ae6e4da)) (leaf 0x3d0740e51c431052064))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x10760740c)) (leaf 0x3b0680cd1943104604c)) (.fork (.fork (leaf 0x13625c49883) (leaf 0x1776e72a2)) (leaf 0x13e26c0f81b)))) (.fork (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x12a8a4)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x153ea028e)) (leaf 0x1ea3cc728b5))) (.fork (.fork (.fork (leaf 0x1b21642a849) (leaf 0x11fe38270)) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x13e26c4b88f) (leaf 0xb4d62234))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 36 3 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 21 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 51 0 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(inc h 13 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(prev h 42 6 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 27 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩,⟨⟨(up h 77 [78, 79, 13] (by decide)),(start h 7 (by decide))⟩,(cycle h [75, 79, 91, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(inc h 10 3 (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 39 5 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 24 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨⟨(up h 73 [75, 77, 65] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [13, 15, 77, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 46 6 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 31 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 1 3 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0xbbd702de)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x125643484)) (leaf 0x1c23646a899))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xf25dd256)) (leaf 0x1ca354628c3)) (.fork (.fork (leaf 0x1021e43b869) (leaf 0x15aeae292)) (leaf 0x1ee3cc738d7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xd9dac248)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x13f677282)) (leaf 0x3d8770e81ce38863066))) (.fork (.fork (.fork (leaf 0xd613425843) (leaf 0x133836)) (leaf 0x1a233c668c9)) (.fork (.fork (leaf 0x16e27c4c897) (leaf 0x1816fb2a8)) (leaf 0xda19426845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0xcad8e240)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x1346614c0)) (leaf 0x1ce394718a3))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1005f93f0)) (leaf 0x1d636c668cb)) (.fork (.fork (leaf 0x19e2444788b) (leaf 0x1696cb29a)) (leaf 0x3f07c0f01c030040)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xe45c1380)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x149e8c516)) (leaf 0x1e23b4758e5))) (.fork (.fork (.fork (leaf 0x1a214426849) (leaf 0x1368bc)) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x13a26c4a88d) (leaf 0x1ea3946a8c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 3 3 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 33 4 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(inc h 18 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨⟨(up h 60 [59, 64, 52] (by decide)),(inc h 48 6 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(inc h 11 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 40 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩,⟨⟨(up h 75 [76, 79, 91] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [34, 38, 50, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 7 5 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 37 6 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 22 7 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩,⟨⟨(up h 71 [72, 69, 103] (by decide)),(inc h 52 7 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(prev h 14 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(prev h 43 7 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 29 1 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0xc357f2fc)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x12d653278)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x12e8ac)) (leaf 0x1ce35c63847)) (.fork (.fork (leaf 0x13224444809) (leaf 0x161ebc296)) (leaf 0x85)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xdfdb824c)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x144e82502)) (leaf 0x1e23a472869))) (.fork (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x110e1a432)) (leaf 0x1e234466891)) (.fork (.fork (leaf 0x3605c0a01322584a018) (leaf 0x2b7)) (leaf 0x1de33c5788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0xd259d338)) (leaf 0x17e2c45782f)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x139e6c280)) (leaf 0x1d239462865))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x105e04406)) (leaf 0x1da3344684d)) (.fork (.fork (leaf 0x1a224446889) (leaf 0x173ee02a0)) (leaf 0x13e25c0f817)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xea5cd252)) (leaf 0x1fa2f45a89d)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x14785e)) (leaf 0x2023c4688b1))) (.fork (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11de34270)) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0xb2d5e2ba))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(prev h 5 4 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 35 6 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(inc h 50 6 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(inc h 13 5 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(prev h 42 4 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩,⟨⟨⟨(up h 39 [55, 7, 103] (by decide)),(prev h 27 5 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩,⟨⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(start h 3 (by decide))⟩,(cycle h [71, 87, 103, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(prev h 9 6 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 39 3 (by decide))⟩,(up h 114 [116, 98, 50] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 24 4 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩,⟨⟨(up h 72 [70, 68, 104] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [11, 15, 75, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 16 5 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 120 [128, 104, 88] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 31 3 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0xbfd782ee)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0xe619431843) (leaf 0x12964b276)) (leaf 0x1f636c6589b))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x12d82a)) (leaf 0x1ae33c648c7)) (.fork (.fork (leaf 0x1021fc3b86f) (leaf 0x15e6b5568)) (leaf 0x1f63cc758db)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0xdcdb224a)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x141e7c4f6)) (leaf 0x1e23a4738a9))) (.fork (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x10e615266)) (leaf 0x1c234467891)) (.fork (.fork (leaf 0x13225c4a889) (leaf 0x188f0a2ac)) (leaf 0xee1cc33863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xced96242)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x13766727e)) (leaf 0x1d2394718c5))) (.fork (.fork (.fork (leaf 0x9611c21803) (leaf 0x1035ff260)) (leaf 0x1d636c658c3)) (.fork (.fork (leaf 0x15e27c4780f) (leaf 0x14f8ee)) (leaf 0x15222414809)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xe75c7250)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0xee1cc29833) (leaf 0x14d69328a)) (leaf 0x1fe3bc758af))) (.fork (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1378be)) (leaf 0x1be3646b897)) (.fork (leaf 0x1ba2744a88d) (leaf 0x1be36c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(prev h 4 4 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 34 5 (by decide))⟩,(up h 109 [101, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨⟨(up h 63 [64, 59, 55] (by decide)),(prev h 49 6 (by decide))⟩,(up h 125 [121, 117, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(inc h 12 6 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(prev h 41 5 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 26 7 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩,⟨⟨(up h 76 [75, 74, 68] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [49, 51, 57, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 8 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 38 5 (by decide))⟩,(up h 114 [113, 116, 98] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 37, 1] (by decide)),(inc h 23 6 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩,⟨⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(inc h 15 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(up h 57 [59, 41, 25] (by decide)),(inc h 44 7 (by decide))⟩,(up h 119 [117, 127, 87] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 58, 106] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0xc758723e)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x13165b27a)) (leaf 0x1be36c6789f))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x12f82e)) (leaf 0x1d234464889)) (.fork (.fork (leaf 0x13623c45883) (leaf 0x1656c3298)) (leaf 0x6d05a)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xe25bd24e)) (leaf 0x1ee2fc5c8b7)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x1448d8)) (leaf 0x1f63b47586b))) (.fork (.fork (.fork (leaf 0xa213c26811) (leaf 0x113e2043e)) (leaf 0x1b635469893)) (.fork (leaf 0x1b62744d81b) (leaf 0x1f636c5d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0xd5da4346)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x13be704de)) (leaf 0x3d0760e81ca388620a4))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x10960b264)) (leaf 0x1be33c6384f)) (.fork (.fork (leaf 0x16a2744a893) (leaf 0x17a6ed2a4)) (leaf 0x7a0ec1682b)))) (.fork (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xee5d53a8)) (leaf 0x17e2dc5783f)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x1566a5290)) (leaf 0x1f23d46a8b5))) (.fork (.fork (.fork (leaf 0xc21742681d) (leaf 0x121e3c272)) (leaf 0x1b235c6a899)) (.fork (leaf 0x1be2fc4f81f) (leaf 0xb6d66234))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 6 5 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 36 7 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨⟨(up h 69 [71, 65, 77] (by decide)),(inc h 51 6 (by decide))⟩,(filled h 44 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(inc h 14 3 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 117 [118, 125, 53] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 28 4 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(prev h 10 6 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 39 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 25 4 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩,⟨⟨(up h 74 [73, 78, 90] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [21, 22, 29, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(prev h 17 6 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 47 4 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 32 4 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 1 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0xb9d6c236)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x124e42274)) (leaf 0x1f23646b859))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xf15db256)) (leaf 0x1aa334628c3)) (.fork (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x159eac292)) (leaf 0x1f23dc738b7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0xd8daa248)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0x13e675282)) (leaf 0x3b8740e71c431853066))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0x10ae0e264)) (leaf 0x3b86f0d019e3286304e)) (.fork (.fork (leaf 0x16a2744a815) (leaf 0x154878)) (leaf 0x1722dc1c837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0xc9d8c240)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x133e604be)) (leaf 0x1d639c728e3))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xffdf825e)) (leaf 0x1b6334658c3)) (.fork (.fork (leaf 0x19a2744680d) (leaf 0x168eca29a)) (leaf 0x2402803004003004)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xe3dc037e)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1de1bc3384f) (leaf 0x14968b514)) (leaf 0x1f63ac5586b))) (.fork (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x115623444)) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x17a2844e89b) (leaf 0x1ba354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 2 6 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 33 3 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(inc h 18 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 48 4 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(inc h 11 5 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(inc h 40 5 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 25 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [27, 28, 91, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(inc h 7 3 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(prev h 37 5 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 22 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩,⟨⟨(up h 70 [78, 102, 6] (by decide)),(inc h 52 6 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(prev h 14 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 55 [51, 39, 119] (by decide)),(prev h 43 6 (by decide))⟩,(up h 117 [125, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 28 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0xc2d7e23c)) (leaf 0x14227448821)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x12c651278)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0xf95eb25a)) (leaf 0x1ce35c678c7)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x1616bb296)) (leaf 0x2023e478881)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0xdf5b724c)) (leaf 0x17a2d452895)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x144681286)) (leaf 0x1d239c54869))) (.fork (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x110619430)) (leaf 0x1c234466891)) (.fork (.fork (leaf 0x1722844c889) (leaf 0x2b3)) (leaf 0x1ba3344e88d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0xd1d9c244)) (leaf 0x1de2c4578a7)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x140850)) (leaf 0x1ea3a472865))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x105603262)) (leaf 0x1da3346284d)) (.fork (.fork (leaf 0x14224446889) (leaf 0x172ede2a0)) (leaf 0xba1540e815)))) (.fork (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0xe95cb252)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x15069928c)) (leaf 0x2023c4768e9))) (.fork (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x138840)) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0xb1d5c2b6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 5 3 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 35 4 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 13] (by decide)),(inc h 20 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 50 5 (by decide))⟩,(up h 128 [124, 120, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(inc h 13 4 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 42 3 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩,⟨⟨⟨(up h 39 [37, 7, 103] (by decide)),(prev h 27 4 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩,⟨⟨(up h 76 [80, 68, 92] (by decide)),(start h 1 (by decide))⟩,(cycle h [70, 78, 102, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(inc h 9 5 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 114 [116, 122, 50] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 24 3 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩,⟨⟨(up h 72 [70, 68, 80] (by decide)),(inc h 55 5 (by decide))⟩,(cycle h [10, 14, 42, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(inc h 16 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 45 6 (by decide))⟩,(up h 120 [118, 116, 128] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 31 0 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x11d88a)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xd619431843) (leaf 0x128649276)) (leaf 0x1f637c6d89b))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xf55e3258)) (leaf 0x1ca33462845)) (.fork (.fork (leaf 0x102a03) (leaf 0x15deb4566)) (leaf 0x1fa3ec758db)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xdc5b124a)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x14167b4f4)) (leaf 0x1d239c72869))) (.fork (.fork (.fork (leaf 0xde1442784b) (leaf 0x10de14266)) (leaf 0x1e2344678c9)) (.fork (.fork (leaf 0x1ae2dc4f897) (leaf 0x1568fc)) (leaf 0x20238440861))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0xcdd94242)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x136e6627e)) (leaf 0x1d639c71863))) (.fork (.fork (.fork (leaf 0x9611421803) (leaf 0x102dfe260)) (leaf 0x1b633c6588b)) (.fork (.fork (leaf 0x19e2bc4788b) (leaf 0x16ced229c)) (leaf 0x12222408809)))) (.fork (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xe6dc6250)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0xf61d439853) (leaf 0x14ce9228a)) (leaf 0x1de3ac738af))) (.fork (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x118e2a26c)) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1f63ac6d8cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 34 3 (by decide))⟩,(up h 109 [111, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 19 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(prev h 49 5 (by decide))⟩,(up h 125 [126, 117, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(inc h 12 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 41 4 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 26 6 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩,⟨⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [48, 64, 112, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(inc h 8 4 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 38 4 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 23 5 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩,⟨⟨(up h 71 [69, 87, 103] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(inc h 15 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 57 [58, 61, 41] (by decide)),(inc h 44 6 (by decide))⟩,(up h 119 [117, 115, 87] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 29 7 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0xc658523e)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x13065927a)) (leaf 0x1be36c6b89f))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xfc5f13e0)) (leaf 0x1d232462889)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x164ec2298)) (leaf 0x6704e)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x12781e)) (leaf 0x17e2e45b8a7)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x146685508)) (leaf 0x1da3ac7186b))) (.fork (.fork (.fork (leaf 0xc21442784d) (leaf 0x11361f26a)) (leaf 0x1ae35469893)) (.fork (leaf 0x1b62744d88b) (leaf 0x1ee35c5b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xd55a3246)) (leaf 0x1de2fc5788f)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x13b66f4dc)) (leaf 0x3d0760e81ca38852064))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0x1328b4)) (leaf 0x3b06e0d019a3286204c)) (.fork (.fork (leaf 0x3485909a12c25049812) (leaf 0x152874)) (leaf 0x14227c1081f)))) (.fork (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xed5d3254)) (leaf 0x17e2dc5789f)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x148860)) (leaf 0x1ea3cc6a875))) (.fork (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1398c2)) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x17e27c4b81f) (leaf 0xb5d64234))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 6 3 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 36 5 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 21 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(inc h 51 5 (by decide))⟩,(filled h 38 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(prev h 42 7 (by decide))⟩,(up h 117 [118, 113, 53] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 28 3 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 10 5 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(prev h 39 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [15, 16, 79, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 17 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 1 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0xbcd722e2)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x126645274)) (leaf 0x1b23544c859))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x12c8a8)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0xfa1ec3983b) (leaf 0x14a864)) (leaf 0x1fe3dc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x12589a)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x142854)) (leaf 0x1e23a4738e5))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0x10ce12266)) (leaf 0x1e2344678cd)) (.fork (.fork (leaf 0x1ae2dc4c897) (leaf 0x15587a)) (leaf 0xde19c27847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0xcbd9031e)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x134e624c2)) (leaf 0x1d6394718a3))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1308b0)) (leaf 0x1d63346588b)) (.fork (.fork (leaf 0x19e27c4888f) (leaf 0x14e86c)) (leaf 0x11620c05803)))) (.fork (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1288a0)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x108a0f) (leaf 0x1458da)) (leaf 0x1da3ac728cd))) (.fork (.fork (.fork (leaf 0xe615429843) (leaf 0x11762726c)) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x1de39c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(prev h 3 5 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 33 6 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 26 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩,⟨⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [35, 39, 51, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(prev h 7 7 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(prev h 37 7 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 53 0 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(pinD h 44 1 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 29 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0xc4581300)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x13d84a)) (leaf 0x1c237c6d8d7))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xfb5ef25c)) (leaf 0x1b232463889)) (.fork (.fork (leaf 0x19224444809) (leaf 0x1626bd296)) (leaf 0x87)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xe05b924c)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x145683504)) (leaf 0x1f23a472869))) (.fork (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x11161b434)) (leaf 0x1a233448851)) (.fork (.fork (leaf 0x13e2744d88b) (leaf 0x2bb)) (leaf 0x1ba3544e895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x123816)) (leaf 0x1622bc4782f)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x13a66d4d8)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x106e06262)) (leaf 0x3b06e0cd1943104604c)) (.fork (.fork (leaf 0x1a228448889) (leaf 0x176ee62a2)) (leaf 0x13a26c0e81b)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xeb5cf252)) (leaf 0x1822fc5b8af)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x152e9e28e)) (leaf 0x1ee3cc59873))) (.fork (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x11ee36270)) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x14227c4781f) (leaf 0x11a804))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(prev h 5 6 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 21 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(inc h 50 7 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 13 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(prev h 42 5 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 27 6 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩,⟨⟨(up h 77 [78, 79, 69] (by decide)),(start h 5 (by decide))⟩,(cycle h [74, 78, 106, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(prev h 39 4 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 24 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 72 [68, 80, 104] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 16 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 46 4 (by decide))⟩,(up h 121 [123, 89, 57] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 31 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0xc0d7a2f2)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x12a64d276)) (leaf 0x1c23746d8cd))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xf75e725a)) (leaf 0x1ce35c648c7)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x15eeb656a)) (leaf 0x1f63ac6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0xdd5b324a)) (leaf 0x1ea2f45a8b3)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x14267d4f8)) (leaf 0x1f23a4738c9))) (.fork (.fork (.fork (leaf 0xde17c2784b) (leaf 0x134838)) (leaf 0x1a233c48851)) (.fork (.fork (leaf 0x1722644b889) (leaf 0x1578fe)) (leaf 0x2023c440871))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x122814)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x137e6827e)) (leaf 0x1ca38c628a5))) (.fork (.fork (.fork (leaf 0xa612c21803) (leaf 0x103e00260)) (leaf 0x1d636c6584b)) (.fork (.fork (leaf 0x12223c46889) (leaf 0x16fed829e)) (leaf 0x7a0b40e80d)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xe7dc8250)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x14685c)) (leaf 0x1de39c678af))) (.fork (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x11ae2e26e)) (leaf 0x1b235c63897)) (.fork (leaf 0x17a2744681d) (leaf 0x1de3ac738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(prev h 4 6 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 34 7 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(inc h 20 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(prev h 49 7 (by decide))⟩,(up h 125 [117, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(inc h 12 7 (by decide))⟩,(up h 90 [89, 94, 122] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 41 6 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 39 [37, 47, 55] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩,⟨⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [56, 64, 120, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 38 6 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 23 7 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩,⟨⟨(up h 72 [71, 70, 68] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [6, 14, 22, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(inc h 15 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 119 [115, 103, 87] (by decide))⟩⟩,⟨⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 30 4 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0xc7d8830e)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x132e5e27c)) (leaf 0x1be35c6785f))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xfedf625e)) (leaf 0x19e334658c3)) (.fork (.fork (leaf 0x13a2444688b) (leaf 0x165ec4298)) (leaf 0x73066)))) (.fork (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0xe2dbe37a)) (leaf 0x1ee2e45b897)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x148689510)) (leaf 0x1f63ac718cb))) (.fork (.fork (.fork (leaf 0xe214427849) (leaf 0x114621440)) (leaf 0x1b635c698c3)) (.fork (leaf 0x1b627c4d88b) (leaf 0x17e2dc578a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x124818)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x1418d2)) (leaf 0x1ee39c53867))) (.fork (.fork (.fork (leaf 0x18e19c23843) (leaf 0x109e0c264)) (leaf 0x3b86f0d019e3184704e)) (.fork (.fork (leaf 0x16a2744c895) (leaf 0x153876)) (leaf 0x1622bc1882f)))) (.fork (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x12b826)) (leaf 0x17e2dc4f83f)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x1576a7290)) (leaf 0x1fa3d46a8b5))) (.fork (.fork (.fork (leaf 0xba1542681d) (leaf 0x122e3e272)) (leaf 0x1c23646b899)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0xb7d68236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(prev h 6 6 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 37 3 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 22 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩,⟨⟨(up h 70 [69, 72, 78] (by decide)),(inc h 51 7 (by decide))⟩,(filled h 50 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(prev h 14 4 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 43 4 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 28 5 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 115 [123, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 51, 99] (by decide)),(inc h 25 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [23, 24, 87, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(inc h 47 6 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 32 6 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x32326aac5210af9354e11a878d046d35466398c8c9a9f1cdc2bf87d30af934a669487389a9b1cdc6a5878f0361352e0d987369a930b843a04d47831206146434d458e7a08c411c8bef04c6322a692c18d1a49350e2f38c650bd9350638684c29a7f02f412a4d3d822e044408a8119190e1c442618c95088a322269dcc93023211142184d3982721e140994d378bde1f442f64d358b021f3c2c24d338b22162c6464d318622045406f812e9a5f0bc416f4d2d86060b72695c62f0c6a1d32693c5f71a4d34a663585cd1a4f17ec6464d258316321a691c303060a1322690c0910126322a68fc7050dea0b9268ec5b30b6e322268dc5830e6d31ae39c85c918d6173268cc2f50959345e0e881cf190d34560da81bb1915344e5d28bb499ab33545004d1199aa27fa687ccd513f9343666a89fa9a1733544fc4cbd997a2462684ccbd122d341e65e89149a0b32f44894d03997a2442659ccb312153406659890899ff32cc4834cfd9966241267dccb3120532de65b88ee99f332dc4764cf7996e23aa67accb711d133ce65b88e699e3334446f4cef99722222676ccb9110d33ae65c888499d332e44414ce7998a219a65fccbf10ad339665f8854998333044244cb59982211a665c839199632d44154ce39996209a670c72d017d337e293868099bb12143d5848299b7106420d874c99b302243984cd7942614ac50a4cd593ea32544fb4cd389a2134c26a84d7191a169c2d5874c9963054c22384c49957015c02a4cad90be218465dc3870e6932de4718c9311c932ce47f8449120132be48d891d01aa1cca65ec90d1936243a667c8cf119a1dd44514cc9916e01f445c4cd199a2232445b88b9198633446638cb91192332443c88891136334465c8cc51192332446588af1162228c44b8887199e21da661c88d0ee6223a664c8b9116e21bc3b5887099a333446648cb91116331c43e8cc310da32fc42e8cbd195e32cc65b8cbb195a32ac5d98bb10fd932ae65587fa995b32b44044cbb9976204a65bccb7104132ce6598830995f32bc4204cbd997a213a664ccb9198e331465f8cc1113e2284446888f111221e443d886f10e221a442b8849199232d465888291056209440c8c21102d332641c8833106a02046644cd19972331c66288b3116a228c666889b111221ec667c86710be1da44304ccd914622343b7888e9997332c40a8c8f102d332e658881899930fcc3984cb990fe32644404cc7998a330c4354cc5998a331c65c8cb5196220ec41e8835105220ac4128819183e205a663ccc11095331665f88589987330c6608cbd1099330e65f885a9983210c64b8844997f21446488852997b32bc65c883e995f32cc657882e996732dc659881e996f32ec65b8810997732ec65e8bb1175e1faa65eccab0ff132ee6568806997332bc65a882c995f32cc657881c996732dc659880e996f32dc65c8baf175a1fa265cccab0fed32de6568804996b32bc658881a995f32cc657880c996732cc65a8bad17561f9a65accab0fe932ce6568802996332bc4058cb119662ea45d387e2996732ac3f84cb1995a1ffa657ccaf19622eac5d487e4996332ac3f94caf900232b639687fc99571ca43f74ca980121e940054ca780121e8c0054ca580121e840054ca380121e7c0054ca180121e5c0054c9f80121e240054c9d800a1d740034c9b800a1d6c0034c99800a1d640034c97800a1d5c0034c9580021d540014c9380021d4c0014c9180021d440014c8f80021d3c0014c8d8e5e1cac3a44c8b8e5a1ca43a34c898e561cbc3a24c878e521cb43a14c8580161c9c0044c8380161c940044c818e46002a63fc6eb001531f6374800a98f71b9c0054c798dca002a63bc645001531d6321800a98e714f40034c718a76001a637c539000d31b629b800698d714d40034c698a66001a633c531000d3196297800698c714b40034c618a02002a62fc459000d317622b800698b711540034c5988a6001a62bc451000d3156227800698a711340034c518896001a627c42f00053136216800298970ea40034c49874e001a623c3a5000d31161d1800698870e840034c41873e001a61fc39d000d30f61cd800698770dd40014c3986e6000a61bc371000d30d61b7800698670db40034c3186d6001a617c369000d30b61b3800698570d940034c2986c6001a613c361000d30961af800698470cec0014c218672000a60fc3370005307600383350009306e00383330009306600383310009305e003832f00093056003832d0009304e003832b0009304600183290001303e00183270001303600183250001302e00183230001302600183210001301e001831f0001301618d800898070c340044c01861600225ffc2d100112ff60c1800497f705840004bf982be00025fbc15d00012fd60ad800097e705640004bf182ae00025f7c0c500092fb6061800497d7029c0004be9814a00025f3c06500092f96031800497c701840024be180be00125efc05d00092f7602d800497b7014c0004bd980a200025ebc04f00012f56025800497a701240024bd1808e00125e7c04500092f360028023000d2f2e0028021000d2f26002801f000d2f1e002801d000d2f16002801b000d2f0e0028019000d2f06000801700052efe000801500052ef6000801300052eee000801100052ee6000800f00052ede000800d0005) (q (ReplayFast.packedGroup 6 0x1ce2670c44919c13aee64a81629d73173439c4d359a6a1cda75bc5870e6d3ad62c087369d6708c439e4eb1992602a2757c1e90e713ab60f787389d5732841054ea99936116a753cc9100a93a9664780249d47187439d4ea184721cf274fc22f0e793a7611a873c9d3708cc39e4e99846e1cf274bc25d0e7d3a5612d873e9d27096439f4e9199460b4a747c0f30e653a3607687329d17325c0264e8981de1cca743c0f10e653a1664984309d0706bc39b4e818cea1cf273fc6770e7939f633c873c9cf706b439b4e798de21d0273bc4ad0e6939d6337873c9ce7021c3984e71810a1cc2737c2df0e8139b620187309cd732441bb4e69880e1cc2733c3fd0e6139962028730998710043984ca999520c72715cc93093a11042184e57806a1cca67bccf71cae235c66788cd119e23642098731117222f44538e2b111a01d44474cbf911a223c1e0873a9caf395c65f88b9116e330c65f88b71cae399471588a9112233a470d8cad19ca32d47138ce310461d844124cc39146229c6618e2a9ccb2234035888e9b732ae46dc8aba9cc703ac3994e61831e06446434e5f8432321a72ec08b0e61396e305860d0e99389e7138836997f32fc4604d6b9ad62df272ccd6b16f5395e65f88c2995b32b44314e1b9c3621ca72ac7350706394e39a84d5096139465ac8b5b1ca20b1c39f4e5196b21b645ad4e4f94ce06f45344e4d933e13644d04e4b957217f455d4e499c6618e41fd80869c8f123c0848c8d1c8b32746454e4393b638cc4ec4e41935a267c3c389a09c7f299c2c98a689c7b0b0439b86e105761cfa707cd331c1e323271dc5f90bea1d32696cd2d0e8138e639e81731c6f0bc41184e35857e032c1494e3382a613fc3984e31827a04c2717c13d026238b608b8115190d33c61cb83fc9993111c23d4ccd985a30d42b64cb983e617f439c4cc784ae1cfa662cc8f06793346230845d191133b62a186cf0aed33be39a84b50f7a12c265bc435095932ce21f84d3098d32f62dd85b91911332e53381c914d138a67148ccb197a32cc67c88fd196e33bc6768cd1198a331c65c88df119a23844468ccd1992223c46783c310c13326433887b1992223c44688cf119a21bc438807907da1cc2664c88910ee221c44e88af19922312676cced112e33c466788aa99df33c46678cef115e231c66888e0999732bc4934e29925624e2660ccaf124933e667c8cc1197e231c7148cef1161330646e8cbf118222dc45c88db119e1ddc4664cbf9c5222b44558ccd1c5733ac4494e2999d633b444c4ceb99d638a47158cbf1982389c6654e2b995a2192714ce1b10e9389e7138731106a0d6c4194e27906636fc41a4e2593ce327c4f44e23944232745114e218e7628bc2af8a309c3f1cec576863915d537d65a786d116a135ae6b58b791bd62dda6b5c73d1ad62de46fa8b769ad735ac3a04ce7972a329c5cb4cd7973a32a45cf4cef99da22746778e1b198e21e2676cced19ae32b46734cd79c3621da70ece1d142a284c66b81810e7d387639b8a130a52285270dc86f073221c270cc8cd119e109c2108c8c9c2f298453a8a7714ce29a452d879314a138562a68627068615ba709cc8d1c2332646454e0f8a1a15da706c59d0e99382e39b857d0b0e0d3c7038c8d0b2e1d32703c5951c0d382625987349c0f166c6464e05875a0ebc6444e038a861b3c3644e018aaa1cea6ffc7350dea12ba61bcb3304d62cd26fcc47f1bf230dc6464dfd8b8e1ce26fdc4ab0e6937e623d8c5108fd37de27b844108f537d61798deb0e7937ce17187409be319343278c889bdf1cf464e86b104f937b62de873a9bd71c0c39a4de98e62100461f8de7881a32326f2c5270be1378e2a985591911378639e829b042e08c26efc26304ca322a6eec06d00de321a6edc22b0452321a6ecc297053a1d2a6ebc5a50b5e32326eac7390b9a1f2c2e74c3f8e62100461f83fc9ba7172439c4dd18ce21cf26a8c5f11aa2179a6e7c423084a1d326e6c6950d221a3c3498c8d083a107c3a64dcb96661a5c59a4dc98e761eec30e4dc7815e354a6e2c73d04ca02bc11b4dc3829a032469c4dc185b20b5c0974dbf80860d7439b4dbd811e323464e8d209b77151c6444d6b96ee2de46b586f70e7136e63048603191936de34c869f0e9936d601387329b6719543298c889b6315242b74daf92a625a26d6c08d0e6136ae2e887389a9f149c36f8d4e9b53083c6bd4da78be21edc2f74da584ee1d2a6d1cd5b0ae1368622186809b3f2d8c6518b649b3b1e040984d51988635426cdc1491ab9366610a82e69b2f150430e4d9596662cd435286a71919364e04787309b23323428685d09b1f13dc27d8cd89b1b083c39e4d8b95162a826c4caf719422be26c0cb831b01361e398814d011136163ca82e49b07085416f4d659aca2e326c0cd65171535be6b787389aff1a44347874c9afb152c2b74d7b85e20b9a6bcc6870e7d35de6bb84029ae30f341e98d711aef1ea42024d75823235d439a4d7382ea35ca6bac4d3099935ce28b873c9ae30f341e984029ac71c446b14d6f83d61e340f64d6d9666099c59a4d6b96ee0be45bc4d698b0e1eac2c24d678c0a1d326b2cb87194a2e226afcd5f0e61358e22384c29ac31cc41e783d70805357e1fe87b907fd3576088812e9893312462b8c8c9ab716342c7874c9ab314ac39f4d579896) (ReplayFast.packedGroup 6 0xd647334fab868a15c47be8c350f5a0fa27d4c37b1cd53e9e6e88c591cf93e96097877b02693e8e1a08cc49f4310ec26984ca9f3f317c62984ca9f3b1b3c7cdc5131f3315bc61885769b231ce46948d27070636427cbc345081a0fa27cacd27191a143475f4f938e7a1b3c3238f789f231cc4205838d1cd93e3e14d8e349f1b1ce428987011ba53e2e15782929f13118c71887329f0f0d3423f8c3319853e161be8ed69aeb10ec6ba4f838e72323469383831d7d3e0622383970e22130a7bfc7051bd61ce27becc3518620f927bdc37f07cd3de639e8f5f1cfd3dde21f84ca9d1f1ccc74687791d1d3dd61c5840b08113dce36f8cc89ee30d0c6624f6f819e321a7b6cec31d6a318c6fc4f6b8cb21d0411386570e7d3da639c837d0e023da2767c73d0e02144c7674f698e72144c7a74f67991a34cc28e8eb69cff1cf473e8e7f0a1e10dc6464f65886e3b5a7b1c5091da13d8626687c309913bc62838ef09ebf1a4c34a8c8c9cbf085c72f4da99b521d027aec0af1d0d3d6e0b58eba9eb302dc7584f57844a088c6434f5581f203ec6454deb9bd60be439e4f538a423b427a8ca8f15313d3e39c86231ba53d365898b289e972c4c5924cad960e2b8c6564f49957a2b427a3ca95155d3d1654a8aa89e8729b45414f419c42295a77bca4114ad388e5208a5c9c4b38947114efd934a26e277fc9a5137d343677a898e9a1725ec4c74d0792f62652679ccf312d132be65789449df724bc4a24f03995e24fa783c92f127d3c167828f07157d3c167808f0515553c067808f03152d3c067218f011509390e70e8e4314dd38767108e1d14b138867108efb1a0e342c5054e219c42290a77dcefb1a1a3bfc4e84efb9df63bf44dd4efb9df23bec4d34ef99dea3be44c84ef59dea3bdc4be4ef599e63bd44b54f3f992a1cdc29185870ac2140a679ccfb19e6255267dccaf19f62502655cc91177a345c6554caf9a0632bc4984d6b97722edc647803f1a8e0092709c1cd0b32167c0e58e129c8f122c0808e4699cf0b3c1664df5859e0a0a675c317050134066808cea9c37340445e8e1b1bea2352681cd011a06339c45f4d9f9b3e35aa786cd9f1e193c267848f0c9e7b2cc45a04f3b965e2d0279ccb31167d3cde5978b3e9e6b2c3458f4f33961a2c72798cadb19693cbe55b8aca9e5b2ad45654f2b956e2b22794cab515913c9e5458aa29e4b2a345504f2394c629e2790ca6514f13c7e5328a7a9e3b33d45264cd5938a335278dc9c719a93c664ce89b09e2f266c4d84f15933a26ca789c971130d33e64b989889c5338a44b04cf79c52257a675c8bd1a0534066808ceb1129340644888a89a272e3c6894d09971e2e4a788cf111291330678889469c533c44714894a9a0b34144994f119e2233046848d0119ee33e447d4f119a0a24da787cd051269344e5c88d129acb2e146b24d6b96ea35aa786cb731ad539665b88e589e172dbc72c4d9f969a367a784cb4b1b3d389e5a48e269c3f2d1c7134ce3968a338a65acae9196933965738ce49b132b946c48e1f15e136266c48afc9e0f2a9c782ca931e072a04780ca6b1c87295470ece21147d33d65088cf499fb283c67e4cff941a33fa711ca091a0d38866858e211c46281c70e8a169c47388c5124e219c4228ca66ac9d719a934464ea8d109a1f274c6874e25939e3432685ceff1a1638944e68e4313b9389671289ea9dff26dc77ec9a31df7263477cc9791def259c77ac95119e724f467dccaf1259340e4698e1a995f37d46578d0319f623d44688cf2995f32bc48f4df59176339e44888a499d320946744cd7904633a2689cd1319ae339c5cd4cd799ae2e8a689cd131bea339c5cc4df599ae2e826cfcd9f16c237d45ab4d9f9b3e2daa713ce2716be37d45aa4e279b3e2da2671cce316ba37d45a94ce39b3e2d9a65accb51c3e2bd265acd89160133966728e1f15e533966c48afe995b32b470f8aee995b362457d4cf599ea32b470e8a1e995b388c5164cf59c4228ea67eccfd19ea387450e4cf59c4628aa67ece21147133fe67f8cfd1c3a286a67ece23145133fe7108a369a0f341c67f8e1d143133fe7118a269a0f388451a4cd599aa341c72189e49a0f38944f94d119a22341c72189e29a0f38944f84d0f9a1e341c72189e09a0f38944f74d0d9a1a341c72189de9a0f38944f64d059a0a341c67b88f919fd341665789229c37386c6828cfd19ea23da70dccaf124133a66748e1b195a339465a8ce31c4d3bce21c87349c1b190439882090c7e1cda705c4d10e6e135426b84d31c161474646834f0b02381c7064dbd872e1cc41cc838f1b793bc664a85510a46140a777c0d31c6137366498213015a02a26ccc74105e236626e3c73d04ca371a6e7c68f0d22373c6e64eed992a05a410881629dd7324c06c80b90151353e6a787369ae335c43984d75822235d2658c14b19613ba646784131199328e1588ca304d206fc1694ee782621df409a4ee58e6a12d43d884b29dc71d04173878505c1354e6a9873c9ad335a439b4ee185ca1d0276fc2dd0e813b7617387409db7095439f4ed989621cd276bc4af0e693b5625a87349da7079c39c4ed1992a140a767c6730e793b36341873e9d971a2c39f4ec98d0a1cfa652cca50e293b1e340873e9d8b1a2439f4ec38afa1cda653cca706313b0664c83aa9d7f173c39c4ebd8b96))) (q (q (ReplayFast.packedGroup 6 0x336666c8bdf1ce13cc60588ef30e793fce39b8e3f14e1409e2bb8f99204d3f3628986cf0aee3e74813cc6f19193e2e14a8f8a9d1b25344a781010212322a6f3c40b1bcd2fb67318bed1d19330e3988cc30f663992728c095012e1d2a5fecbfd1915360e3a082f11b053af629481810e6d3f061a283cb078a3f0464650919ae6424476850578e72415c75e50a3a146394481350a38e7a39445968f3d21463f32845ce5121163fcc5308f1f1b163ca47988f331fea2c645858ce515ae2b145588a9d151229dc70b907aa19339447fa50c79ca23f32862d08b1e6132b67f9908b1959338e7288ce29b13422c6c44f0f99ae3c3a712cff11c49388666b8ff119d2388452e4cff9fe233fa67ecff119f93c767f88f1c9a0b335c6824caf99d2335c6574f1199ae3c42780cce91fe2335c7808aa89c3b335c7f88ce91c393d066748cd71fe23d02686ccd719d2343277cccd719d23be2721cce919ae3fc47218a829e0733a466b8f0299e7335c6748cf299f7335c6748cfa9a07335c6748d029a03335c6748d009deb335c6748ef513293c4e67b8f1299f333dc67c4f099ca23c226cfce511b3d3c367288f0c9c4f39447134e1f9ca2387a79acff31e69430e7f98f32a183422c6724cb5a1162b7465a50bf9fe62c2285ecff3161535ce28a8d730e712f3e7318bcf1d0d42ee06c80db190d42e61d784611ee142de06f80e1190d37a63988c17069a37a285ac4e109be3232859c4d519dd3aae84e8eab0e9542c6399813d01a6398a801c523200542be75e87c71d71384e5338e1314d141663129058a15b1cdc1ac86df1d8542ae1c785eaa153033471850a7919e104c46650a5829204da851cb3b167a372c5918b26a1432ccc83c8b34a13f052c0348134a13b06dc0dc874aa137294c39b8a7514ee42667278a5b212f28f4522509594e229cc7278a3d1ded424e26287c50985424629f85451911423e24d87349c53150c36450898d2e09c439f4cc19c1a18ec73d4cf799ae33dc660893b211a42247144cc1998238a2846d01912513fce5818f6b1609335e4788cd711e223cc058873299af1cf477988f29ca3394439b86dd16b533a6674834719ad3fc67f88ff30e71422e570862d15bd42266828f109f2b3e5439c5087877a0e447354ffb80d205347fd508580d20344836508381a6420615b8292a0ff1c6c39d4c1f81a2307a83ec0391b6a3a9283dca5314b541e635986b119193d7607c8f5c9f9301a47e45077991233441df8353198941d64678099119940c68188ec4a0e7322421a8cd10e6a32246f88e2aa0e31cf421b85091ba141be1de83bf1911318e6378c630bd13f5e64084471fae3342836c03f183d41ae38687131db941a675d903d02fe1cdc36e8ec2983f00a47524c219842307c73350679cda309c73350658e7a323473f850f18e215da73cc7410e1a39e2831c40d068a3e5c830c7ad07c9417e20784110e9941762d186cd0aed416e39c851520b30e146e950578f5e36aa704ce090f5a3d9282ac731191a0d3c6f450538e6e1b741ac8cd11ed94146398840b071639b2827c2b905253d9639a84d31ec9382639a84d3086e3822826c5270d19412e3688570a09305ac81e50478e6e1b741ac8ec2a08b15c4634856ea0870d1c752904181a21cca81fc4ed026603243994c579cee315c76c503d82f63aea81dc6cf0e7940e60168ea4a06f2ff40fb8c8aa06b30d461883e0a0671cc41cb8d5ea063319c763502f827a034c099502d829a1cc2815cd33191a143c2bb50298382322a621c5e71fc217c46218c8ca04f2cb479e8fcd204b2cec59e8d6d16422c9a811cb27166d408622484caa03f267c26d89a09c370a94667c2f7194d34066808ccf1c3540765228a5aa0372ccc3598b34a033253407f894ea02f1ccc6458f55005e3a3a80ad0131fb53f3e7e78736a0271cdc2c88fbca02310f47628c5d09053a5639f8cc70f1e3a52807cb15164d40366848d12985333242238c28a0172534247894ea01325dc4bf4c5b8876120c62d84cca00f10ec2658c5b090530f661e84cca00b267c26e89a0987b310c61e8eb8988f36ac6238dd2a007141c7685001828e05447e54fff821a043c6434ffd828e04ca68dc7371d6a1f3468d4ffb827a03240994ff995222a627fbc94d0916253a7fac73f164635b479b8b2b16763f327f9ca031ae628127f8ca030a2a28127e5c2611f9539e63f08e789903111c36b8cc9185330a42414feb89a23faa7bbc4d31eed31866308c810e993fb67f687309fdf323c7164fed829a39c27f5c4d70e993fa65588ac49fcf2b1456b4df9982e304c6158df89fcb053406e812e9fc705f475d4fe18e6e146c2f88c6f1d6d3f7e7d78d270bd935760a58d5c9fbb2ffc3a54fdb8e6e34cc6468fd98a363ada7d7c7b7071e3eba7decfbd0e6d3f5e1ca84c29fab1b5c6644fd396323f465958b3a9f9f149c36a8eb6997332e46454fcd9e12387c6b28f0b1a1236046894fcb84be1d2a7e4c13d1b853f1e0888fa10f6e35d27e2c5210a1219347684fc389aa32327e0c4d51d813efe4bf89929f7b3ee43e6873706a21b7468d4fbb8ae21f1c2b94fb98e6e0d4436e8eb49f6f0df47354d4f86b2353a7dac731072e17b46a18d571cd933b66998c8d0a1e33b27d9c3830ba53ec626a838f09913eb6398863d1f593ebe6938c8d0a3617c27d6c731072e) (ReplayFast.packedGroup 6 0x3a828e0c4371bcd46fe590873f19ea2cac8518f3d162a431c5888dcb1675329e1778ca69fa71cdc69a83511ecd3c965228a6121ea3c7c5448f25153a3ca455890c5158a3cdc8a48fd3218d43d653090f49fdb1cc40208fec981b3044606835922e54226327913aa01326b47208e4d20113fd60998d9d1fe9436686c9089191542d685a8734a00f1c441ca918098b7316c3db9006a37b146c2fb8da6a377299c2cf8a68a37326ac4ba8d0aa36f2c3c58a50d1a11243427d6cfad09ee1cc28dac55706ae3b0a8d9c73f1d8e1f747664dc98e76188c2a08dc8a3632c8411f8b22a35f13dc22384cea31b2ccc59a86a7231946b65338a69199640a28d5cf311d6546a639891411e29469e60b8c1b1f29469639d86231b2d436e86d8738a1a3436486851a39a4e45b41c78d3697df2fbc75050dba1b634a2664c3531991415e39c85f720ad365e39d86331b2d46866558f889baf299c6eb8a68a33f1cdc16280411cf546762228e84a3371c6c39d4d3f9a7e1cfa8ccc71b0e7534fe1628d3ea32f1c6c3a05195884a0d141f05193883a108c6ca519189ae131a788c9cb2282272279acf351e22463c4a14f119e22256a8c7c94d129e1dfc49d518d9666433c59a4e3d9c7a0adc762518b872e419a8c4c7d7229534fe39f83031a7d461e2a68fa2a30b035c83651838e9a135c37d8ed8a303179c3ec85e8a2ff38b48948eb0a2fb2a7459d8ab1165645ee562914921b945e64958efb0e66255c4ac901912763c1a6cecd9d026545de62b8c8ca2eb141c65e8ed0a2e7334423d517186b233226b3c5ff1acd36fe1ad8dbf0e6145be39f84470dae3b1a82bc51120ad45b66938c8d0a3e17c2664c4f7199145ae59b8e26a0671cc431e90329e2b04c43b881369e333c6478a899f1342265c3c3898aa2d344a41788ee2988b0f9462283e2a13f044484f4cff8e6222dc65f8d00a17b299c2d68a68996b32d485e50c3996a430a687cd0f19fd3cd6788895ca17b42f479a4cf5a17a2c6a6c4cd89157a2b5267eccfd1fe233d4527516799fa292a85fccfd149136266c490bea1832b648605165a2c21b5c39f516380ea0ecc3985161858e1b8c39b4cab80ea0f04398514189da1cd27b3cf670e6d450e6f89142977f2efc8a0510f981e443a808d0110e7d3f1e8478fc6a29f18ac8a75135981e44d2896d12d0e69337e66f873e9ebb3d743994de9982a37a2836c06720d9400e29f90029c13382439a50498422412281fc4e7207d410627384ed208204ca81dc16702da05ac81d85769f8b15247e24f8988be3e22778c5b91de135ee32887410c8e195c6bd873c976f2edc655503d831e40f285cc54f217143b611190eca1cb2ccc59a8c3721c9433e13d90cea15f42bc39c4c1f80de307a735c49706f20e247354e1b83fa386a77dcf0f1df5457e71984f51a71449624b9124a2bb35fc6e784e907cd456e719814b212545662ae855b1911455e894871b0e8139ce3988dad0ee239ca8aac5130d9e15ba839d0730e69454e08b8e790e693a9e0388ea6a2a31d041888e6ea29f0e148a6c5130e02174a8a5c73b1d4637241dd8132a07b088481e5115953e445458c514995ae43028a3cde30e6d45167b586511cdd450e6448cd10882125489d51419eae40f289fcc591d9944f639e82a104be3a8273cc7410b6a1bd424c8e78a27710d474250b986a642e289cc73f0d26147c7645137a062323289acc0b0b66149488750538e6e411c2909052a267147c6408c8ca24f1c44893873ea26338cc7d2512ba25638aa897ce33026544b621984d31da944ae7988eb2a253086c10e8c86a1f71cd487d8e76a24f1c4c3868ee3041e1d02892c37d21dd448e0388073190d431686290c2a223372c39f510da21a44443a54d9399f633cc6d790191275446688c8e4b0e7139763988e5d0ec6364a890cac1223f42fc5698d88a23b1aac59a511b8136104c3984d878e6201046c35119957207dc55d5117919e233404d90a70e61445685e8fe795623f9c86051139ada365439f511194ce4414534510f9be2142c768510d94d2299c0e1910b9c7e1cda884ca670f2629a2883c1c3038e1d2a882c593038e1cda7a4cf49195936ee2a68dbaa2071cdc31d83591d693f6639b86331fb1440626487bf098d3dfe7bf87349f53125c1ca8fa8a1ff0eec4478d01117222dc85380691146340a66fc6d519bd43f61da837b092e43ba68cc0cd01a2321a6f5c7351bd60f5c1e98d1921f71f146fd5037957240dc55d50f9931639344c989a89fa742f47e950f79676387a87ace17213543ce31d8730a0b3416439c50f18b7e170c64450ef8b860e5473550ed839e059c0c2903ca00b03845db818d00564012720c9af1c82262c4c950eb826e1db409750e99ebe3b126bbcd770e61439e0398ea4a00b321c6ee8ea4a03f407c8028c8ca1cb09b43a54d59933e42d44d04ebd9d7a3562871c103020e1d2a798cf310e65433e13382790e7e322c35290cea1c32b1459d90df95ae2cac86090dda17a2c6286dc3811919436613786970e7d435639c817121a93bce39e8ef31ce9435e31985e6a1ab1ce475687671d5d3286650874ca1a71cfc76587c11d91434683c8c971915433e64b8c8ca19b14947684f638a8e3d8a865c3991b5937963198de4a0f718a43118ed299cb151c7684ff59c66132a799c51f0bd52f7e05782650475)) (q (ReplayFast.packedGroup 6 0x450492192471bda45d27eec73f0e760a3c1459165195a366438887311b6635747f2844722de424c292838f19a240448995175856e1cdc39a83850e76152c14482851b3218cc80991bd1f861b0c6778495191214848ba51a9a48e37b439d854b241a46a431582b720fa1cda8d4c7350e760a3c1458cad235248461c2873f0e761b0c315916305120a148b28cad1b321c44398806924860f8c1a2844722de40c42928fc319121254677507da2c64032922c54b08c23562923d2470e8248349228735070a1cec1448285051a0a3c1459165195a16c46cc87311ffa41f42d8854b05120a14147828b056e1cdc8098633242141f639f87110d86111c7638ec519be3af429287371d76334415e8e2d191e41f401f8c89228634ec7988f251d663a7417882ed04f609e48578fdd191648f4102915b19b146061448285051a0a3c145904f2301491e3a09245022a491a924c69d0d461d3290ec73f243a3222923d1630e76152c3158289050a0a34147828b195a4034398873722461b0c8408fe32483300c39f5245a41a0a24147828b1cde360c76f8f7f0e6a0e149228289051639bc39a83851efe3b7c6c19240a48b3e94098914121f63cc41c2873b0c560a241428cad0b621c4c8fe87311f1a3a7411e873f247a111c8ad5243876e0d0c1f14fd39a663f4a920d1630e76152c3158289050a0a34147828b0b621c4c8fe900d1d461cdc36185d7210245ba91fc4d509a63e526ccc3b51f51484615b87370e821cd41c2908f0c5648446cc82f1047a1c4c7508fdf225f1c0470452118e821cd48478f8d242e3dfc9088d91228244bc7e3523d8e7e1c442ef86c322dd48ee09d8145026d3dc61aa8f70a4733dfc68f823d1d4148d6088873f088e1c4439d86250e6a0a2414291250d86334471e916f246a3a84759869d1e6238ac8ac8ea30e2e1c6491bc62f0bca3fac26352358e0219ac82c52339e6238aa918c50b20b148be3528c8ca45b04ec0a28132a01b1cec2d886331d45460639d8cad0e621cfc3888735070a0a241429165057e370c39b91410c66149c67791810d8640327fec13b1ff933a62938ce89e0b10cc7154cd789aa134c7f585971919403625f84bd1d8d36066b28d81201933a631e83970e2246027f8caad22922b0486e911f16562c5459d8b271e1a2cdc6b28e27201a3c2e7858d80995b1f5c6c9c6250b6248028dbc74105d20bf477050c985d20bb43a54f259efe1c047595201876247a631b8ea2a3f747ec8f451ffa3fe480479251bfa40246fa851d20119ea428c86491b6997f47ec65f8d929e2347fc65f91fb1e2232b47f88ce919ae3c145684cd5a3fe480466a522ba402428a845d1ff2402422a914d2012191431e90090c69e8747fc7a14e21a3f632fc7888e209e4f47fc7934d8ba3fe362a657ccbf195d3c068ff8cbf23f63c447804f41997e47ec7a04d0d997e47ec6864ef9997e47ec77c4f03997e3c0a679ccbf23f633ca67dccbf19f5340665f8d009b5f47ec6d74ef5a3f632fc77a4f13a3f63c4a67bd1fb19ee25c44c44d65a40235926c0d2011b01489e8ff8a86a44b47ec4b75223a3f625b2910d1ff1511487e3158f8ca43b36cc2228ec6a4371cdc31e83551d85486639f8345068632346d9903099df33bc76c4c69a06a349c6468c691d7d485e750823d1db948561448285051a0a3c145916521021cfc223864723a53a9601b8ea4a4271d0476e87831cdd484662b8d289cef31ac73b520f8e7e10f434a91d29f87134c7e1520d8e3e1cea6b5c02d1ad5482e79882d91d6541e60568eb098071c448b751ab984e30cc2404ed99db23b947bf91aaa08f18f48234fdd9d3a3f747598c031d39390e39e874105d23b746008ea09c3b47ec8ff8cbf1c3a3d0c9018e42a1b3436464c9078a413327c3a55207935625dc6854eff9dfe343a731c73300661ccc05682a91cc5481605980ab1d61480e528910914a548065bf8713170147fe53e873b0b8a29fa67cd1fb12de33e2720c9991c813a5622487130cfe3a52624c3e70f4e0faa666cccd186a1f542ba4e779cee312476c4f59815a3d628fec7390b62189475c51fb92c6423c4b251f994ce1694534514798121cdc1ab9146a3bb1d048ee8ede97a32f4464551cf964e2b048e751f7a1ba2caa8fac5510aae32227b7c0d71edd47ce31285d2a3e33bdc8f7cefd1c4947ae39e817323d547b60a591231f4947ae1788ea0a3d332fc3998e8d222e364a8f3c5eb0fb617a2768cc8921e23b428a3d1471a35340e6818cbf911a223c65f80750e6146e64c089932371479685f8a5e9bfb1ce431583851bf9478e17882151b061e0c76e4ce58b7e33928f0c5c51b05477e2a4854f191147763cc8df29a07340c68090a71171476e39c86231b5545468479150a3b31f5c36451d78dae191c36451d5a282138c78a51d39af21f447624f8189ee3e026acc35723770edc7b84e1794ea385c5338a69237629142cc8d5923a3343c4d489bca39f447c58a51cd8e7a083c71c517d8c4a45f28e5c4470d1945de7299176a39302b47594be59da62f94756517d870a174a688c0bb1b99343e7888d0e99ab3c4478c899919aa26b478e89c11e4634446c590bf1e52297c8628a751e6e2a248be90c69c4b3c4471251c79e22344278dcf111e3547167888cd49c3b3c4470e4f419e223d02721cf111c85470e39e82f1041e) (ReplayFast.packedGroup 6 0x411a96fc711072e13dc2239092995b32b439d4e51a5920ba47284e879d0e1d7c74452dda2f2488a96dca73244d4b6686e9228a5a73f2c96950c9812e4322731c733027a033473150c98e7a083c8648d44a5af39344d452d588c647627fdc8b91a0133fe67f8d031ff6228a606c4f718194b4e86492c8a5a3233c04f88cca59f334436452cd8aba156c8a152cb9a323c52964c73d1d421de474d4d6b80e635aa6e9cf7f05e2374a963c8cd24d302849344e779efe0bc473b52c59f8612ec25b9030a2e7322461191729cb71cf43678e5a9f271cd41c284290856460e8c187349cb70e14315873d0a261c048a78e7d0d1e373c62483e909d20d1472d8f92a587326c8d652c19f8646547f552bf870a31241f484e90aca1d3437d8dd2a57b1b3c32391d8a5674acc7124e1196662cd46ca827b04f238428ebc6cf23ad45fe0388073224602b48bf4dc39b863c5408a9122a57711247624f59818e3d6295cc2791d414ade25384a91d714ad667a8b2a98f72ccc59a86a318f61d32959d27f1df947ee064814d1e2a3e948a0807507c53a7e1da83b71ab944ee24a913a9d3b3a743cc8e9ea53b228c495929d1b5e32748fd50ad8e6e334429190aca56332547174cc3869e330a957c69b20bd45de8bb91aba3560f8a956ccff1a063f244514ff39bba38c2884d22722123fca955ca5b252930362208c0ca55333fc681906d11454a9e64d8c8aa54b051c09c52a3958a2a648a48aad196a448485152a19382471a94fc95724454a76451892b0e6636bc65f929b9fee386294cc0cd1a21391e723894ea52f450c843c37d210d4a565389226a527466c3a04cdb99b63d7a946c9a925194a4685f8d0f23fd4a3e2af873aa10f125c8434ded8c5637b2946ca5b251726f46878a44a5132a3c8ff5287887e1a5421b84d31d514a1677f91fea507452493350e1953a3cdc55890e0a50336bc4c0527f9b5e342a85eca6714d242f42d4874ca3e347c47a1527d948e296a93dcd0b23dd49e688f8a451582296c93bcaad24eb29c49138a98a4e742549135137985244da938c94d129e3a3464c91809f5f0ec47d752079302481a870d0e1218d481e4c590f91326481a937c9bd1a1d49b66d78981132549ae36891d8a4d3028c3a55137a02244da933cf3721ba3f467e890c6a4cb09e413d8c8a9bdb34cc6f65263868a15c286ccb3321b22cd289dc4452275400e32990029f273e4c39e4f5982263d627c9c7011f25498639f843f0d4e3b3292fd2551e8934866908e5ca30f0d248c3525d8dfe1bec3a6523d869a0fcc1fa923ca4b71cf428986cf0e0237427a0cf411c3a3d0c92cce4f1479495e3d88d90987b135461e52559dee3d0a929c507219936de39f851f0c5e36dc76652518e7e358c1c791338e7e1c44899916ea49f125424b8c88a43717ec8574de39bc6486a926ce251dfa48564cf84d913413196716812e9cab1cfc28f8e549d0b110474251359e6e362c89a51898e7e1c4476e8e43060d39563528ecca47b349c69b50ab8bf642aa925c73f087a1a9c8e951758e661cec38d873b0b6245d289acf29218945d68ba873d0e7644d41da83b71be2492c39b85550e6a3d4c8a14d5da2861cd289ac73b24961cdc2aa86252019492e39a91750e7a1cec1448285051a0a3c14590810e7e492c1da83b72286156c89a524ba2ea1cf439a924b0e820a3c1458289051a0a14840873f0c8e111c906873b0c4a32b43888fa90e6245bc6ae85252286157475187170bca48f427790929af30ee41d88d5d0e61492e39d85b122c61cec312924b0e6e1554806524ba2c61cec31291750e7a0a24142828d051e0a2c8b290810e7e111c323924b1af21dc403487351caa450427484eb247a46226bcc73b195a1cc272ac7350e020e1439f86251caa31241f18c2d22ee3d7c2888d7918ca45f2925d1750e7a0a3c1458289051a0a14840873f22c61cec847924b00d2475439a838518921c5c38c8dcf2429492e39d8cad0e6148f6147828b05120a3414290810e7e485431786351afd3ebe39d85550c763a8a8d5cc2d07cd32de3808cb6a423484439f508988ba11048444c038a4e300a6c0d14306ae45ca7a9c50b1ea5487e1c2921e9cb3367c72c8d80a46b24ac65f509594a61cdc5238a5b212941f67c88c8ca0ab414482a4ff194a2291c87a8a5b24423fcc54e8ff0a303122c2478c8c9cd3379c6f4834d0f6a39a27f8cab1244e2b1454c8ff0a4231c4466f4c3398660fa46128c2f08fd30ce6138c3308fd45d68ba871b0e7537b67dd83451c1d491e27584e90e993a968a18eb29b6b36d475251a98276050c09b5175a2ea1cfc3a0920d2352044439a908f248e37b439d828f0516366438886c3242245048c0873b195a1cc48ba8741248e46a416c8115211e37b42a5862b22c641f48918737192a073c91a5181a30204cc719916f1f8e3ec42928cd12265484639f87350e7636643618711070a18ac144828505164594677921109aa134c8c0844722de40c490c85251f8633447eb8e33205e46ac1f051758e8246a49238ded0e760adc39b92450e6a0e142a5862b051e0a2c8ba90130c6640348a0914b237a0f1c7198fc31f8e349c6468faf1d813f767a08f42a3531d049238ded0e7618ac906828f051646a47188fa5026238cc39a9141070a490c7ee862b0e760a2c90691a90e6a0e141478e310262)))) (q (q (q (ReplayFast.packedGroup 6 0x3124213839922ae34f49628ed8a5d328f452290f514c2488478f8f2725d232ac1db812f207e4bf490e908f22e61114896851f0e321c5c62686cd2582131c1cc838f1cba48647c983e0989b1cd41c2912d0e7e11142a591d9189a3b9426a8cd324323eea974c73b1b320e1439f854b24a632b445c8731159a1c4431589b51c962d0c8d2919b25c21c6438b8b6d0c5e31646658b1125d247ec8478efd22dd3896352827e9dfb393439f87111316228c590851f0bca32cc5528e191e5232fc8628d0b1e6e3bf48638e2516764254595922722294ba639f8711068a0d0c97e921d088a125428f85e525d1457639a83850e76152c929862b0e7a1b3c289914f0e0239f42fa87190e2e3a7c8ae4d7b8c663f3a6f1c7370a4e378a828c731072e1cfc38890511cda419c7af91d31d9610fc28f8de69b2b0ed41db8c889a2b1cdc68a8c8b02ee352a6acc71b0e7545ce312873f0e221cdc2938cdf0c663b2c75b8c53206a31c46938c8d071e17ca8d0cea908d63f1a899d011226546fe8df871b0e7546fe39a89b51256341479a8cf9244a1cfc8df86550ca61cec311906f117234048bc9223130a3c648e291a10e621ccc09e8b6d0e8245948b983130e8145ce84f898b1c9a265c4d689c1238e33f48b9811512ea25fc87c89bd1a1e459c39f87110e76152c566864716221cf47b58aa51642392c3999165168636643608db3191e35641db918714a6365452f8f1f213648847938f29218a3cdc8638b3b165643748a48ac515622a746bd8a8ea2e71cfc09e86550ca61cec311906f0e62427c223871100d242a47c48e311f4a03447199173247a32049708e59183a495a72cc73f088e1c448498483071e179472c8c8c97ff16441a885889803118c602ccd11a720e548ad4d7b85e2345c6bd92c9180a30041838bff0612339c1655257a4ae469a799c7111f86349c79951a18e6a26d44958d051e6a33e491288a31a0645e491189851e32471449d8f070c561cfc8df86550ca641bc45c929d130239044e091c719fa1cec8b2874106262b348d08733240e4bcc8b192e10c5e0c4c979807322c604441c287170e321b042a5862b0e7e191c7b58711088e36646d983432376490c8c383e91b7e45042748f151b6e03347e1923d257a13042348e49227e4b2493086a70bae4adc7544e49991a34a42108d1f024a3922903c6c10e820c4c2a5873f0c8e2c445b68aa5136a2c847258b431316481c3888d991c9a26f46d98d0f1ab246ec8b38a530692297c78f909b24423c9c79490c51b2a3cdc8638b3b165643748a48ac515622a7c91390951c4a3bf44ba8d0aa27f3dfc8578ed70bae44fa95ecfc309064af462e848918c238ec70852bd9f863234694838f093e133a708c6fb1949365659a8d950cfa42aa91ec6470e7a0bc468b91449cb3317476651a1995a1cc28dfc7350e7e1ccc8df813d0e824684189909f088e484439b916523a61c448b7873b0e2e1c6472c8069247a423c08b8e11257a4764763873d0d9a34e40688d1922ae48dc92884ef1c7617b41cc838f1cba02448928fe305b24b2492590cea4a3423c7e39250a24b067c0d18e709c23111c38884631c2204cc8928c3922b548f639f84470e2201a47d28f891d8d46863a0873322ca1cc472cce5902221cfc39d86230a9618dc92992e120de0c4c65591a108863e9491e91d2a37f1cd44da892b1a0a3cd491288a31a0645e4911898512763c1c65688b9253a260472089c1238e45943998aa50e762b3439f87310e822db467c8f19238a33f48df831325e6458c31592e11cb61d0418992f300e201cc8b187170e321cd41c2862f0e7e152c929862b0e22111c8b7912523a6175c66892ef1d7e159c8ec4e5b947a42fc317807100e61c5c38c8e5b22ae332c588873f1cb6152c929862b16da2c847258b43224a393466891d90da21b344ba8d07135226f468792ed151e4afc63d91fe9fa33cdc7e852fda3be494c6444e1188ba477c9298cd0a32b44a490951f39a4e453a62ccb33166a1a743518d2b09d2464c6244c7ba32631ea976c74105e2484c9768eb299970e14315873f229e45742ec85d71d9546fe39f8aa5136a392c9038447242226f45298d0f22ce297c78f909b24423c9c79491bf0e6a1cfc22391d30e2245bc39d854b24a632b439887170e320c4c31583851b3233448ec8ec70d9a159c2b58ccb19560edc30b8fa51912423c7158c59234649442778e3b23e61bec254919499970e1439d871925c20fa41f1862f0bae318437d91f2a37f28f439a873f088e4844529873713161cec2a5925306262b3455289b51642392c5a18e4d1b32334495e873d162243144ba8d0b1dfa389484a8ef7244e2a7c5588ac5229246fc86e911f16562b0479e8aad218e2a6c59d8f4314ce29a466585af1c214bee2fd8ebea32b46543a652f99b5e341a97bc7370a4e18cc8da90071b654bd631991b4a2db3464717523d9c6611ec2418c5d247945f6380917c9d8f3b1c39f8e3322b63204808838f0bca45b2979c14b02223e92978cd9922854bbe3128741070a457439e82a922ae0bc471c921325db02b468b52eb8e361cea8b9ce3322b60e548b9506f8e7618dc83792e09cb31cfc96f873499c7387c6718e58a5d33f0c26352e1a5c21cea973c73f0e221494329916ea5cb1cec8ac8c8925c70edc75152e18fae3a8a823c7370a4e) (ReplayFast.packedGroup 6 0x423c6c34fcd827a427c03481351f1238cc71252d58e6233e496a908719560efc8478df11f9a47641c1846322be422494b8fc71da214646464fcd8e6a1c042e98f651f99361e39a8701229e38247e6c5fb1f994b2e84787350e02487c8a78e091a4e404c978cd6b21da38b2867d26f25114b5639d86cf19f232ac1df83bd1c6237c496a4f8d8e76188c3eb87190e2e144c3678733195a1cc47c690cf22c601c46cb92e10e6e1cd490f914f070a175c88792f1248638548a090ed2595433e367873b0e2e1c643eb86231f1a1ccc656873125e61cec31187d70a261b3c8b28fa51c661cd48a7838521fa422471286c108c611847688f150bbe17748a090930876349c1a290350af13e36289908f0e6a1c048a783851c12349c1a285790b5640d42748e3a9c4b1cd4844873b21fa453c36791d90c9a37c474f92e51f4617642ed8e249ea719347a94dc1961e0aa411d51579a023c1a8b9ca5f245b29d49124ccb954a3d12712cd270876424a852c0c921494b9639d862521fa4b926facd011c8732b445c52a394be29d49108f29254549867e18ed6a0671cc41ac84f720654a8e52d9225252a2ac495151898e6a25d4726927a9b93372439d50ab961e3d2a7aeca3d184d37263198dc8a5a74b4c39e513f95662b1277ec94d020a253a613ce23252a4b6c71f8dc394a63bda864c091012a024c86451db8c46476c687c7b11d7d436e60c8c1321b5391e723894ca39f473c59b4f4f9c723c947a751fb9a3234e2868cb3321a22cd2666c94d2302253a793c4371d514a2668b928899fb32346938ec09ee315141d78f70a00b2eec5dc90049e373c6c67e51c5a38a33f278ecf1b1e3934268e28f1c9acb35946845221a4423c9a848d221153d48969108a9c9e6b3cd491251c79386471a911c95924454bb6976873c98d331a439c5213a4261d028b4d1690e8141de8ac90769f5f3ebc39d4f538b663d4a900d2010e7535e66558d78a28f301c8a351e3a3c61d028d3cc1d234d46d68da8736a21f302c8874bbf97762efa608cc0f18224242843c5bb210d3d6610e8f58a277192c89d5089892a42226c9cd930e75487e90f8738a3ab423c8ea51bb8a9a46ea8e9d1d30e7d30b66168ccc98b336cc62c4d6b81a235aa62ccc8922863a7424a8f3123394bf66d992fca43344a49094e9d9d3a1cf2948c9c1137a471c9484fa386923e8a899c73f0e2244ca8aecaa51fcd4a1685f8d0b250949269248b349d7705dc75d4d998e3e1cea8dfd1bf0e3e1cea65bccb70e69484639f844524213ede1ca8fb6a52709d41398c8aa5132a949444c0398061cfa7d4cac123372a945564e698e62305c73450e1a44243828dfc733237e466c7d49293029204f40648fc91a723b9c39d52938e821c6c39d4fa99f524a4a773c731195633e27d4c73f0e66466c09e91bf01923f243988fa9072e1c4439d83bf19560ef46d9915f06264bf47738445211e130a7d4c733233646fc7e4873119f31cec3118d9b8c6e4b828cdd19b0e6646fc6cd8cf8a337466c3a0521385e2345c9094d9b822205240648d9b22c60c4c0974d9b8e7e1c4408881490c5603248b28cad0e621cec8cd91a525c21cdc1898e0d0eca366c09b807100e61cd48a083851f520f8c9218d9918920d1497e915d088a125489691291cee48647708421024a39ca67cccf923361d026cccfa907c60d0c6d952e9888a12542635179a25239ba67cc9b51256341479a8cf9244a228c68191792446261478c91c51316265c80489c1238e33f439f87110c561ccc8df80c91c9645945a1873b159a32b42a5873111724ba47b586470ca21954329873d16222db418986b50d821c6438b873512ea0e146cc897f1b664b9487c83b724860d0c8dd863318b226f48a091fb07d21cdc5298d0f1b86423c61382c90566459c52f8f1f213648847938efd227e2db4588873d0e660324590873f055206147ae8aa521563ca48628f37218e2cec59590dd22922b145588a9d151e0bc48f581cf1eb646249308e4302ee0c246468df51c4944fe2b8904519a644fc1c78fb108ea131a89fcc8d24c210fc96482f1227d4ba68df8cad0e62053439d854b136a24ac6828f3519f248944518d0322f2488c4c28f19238a262c4cb90091382471c67e873f0e2218ac39980c922ca494c189873512ea0e146cc897f21f226f4687916725d24594399873f237e03246568731029a0c4c8ae873b0e6a36641c2854b24a61c4431582a9199632ac1db8d39025e48b481f92fd243a04fc8478115022e45cc222912d1d7a351c3b282c9056635ac8e98e2d22ae3aec6778d171b8213547c68ea104ee433c3a5820519b1332e399873f019232b4398814d06264574154873b0e6a36641c2862b234a4b8439b87190e2e38343178d6b1996361c39d87190c564b843178733019232b439883130e6a1c5c6658b11234a1cdc6b5873f070a31646ac8b6d22ba26d44518d0322f2488c4ba897f21f226f46878d990a96494c56687111316392c038915722de450492183e325fa48741a28445092a44b42f28f33098d45be4da892b1a0a3cd467c922522f2488c4c28f19238a265c80489c1238e33f48b387371c9e3c845298a5f14ea4884793873301922c845a18dc3030a2a9479490c51e6e431c59d8b2b21ba45245628ab1153a2a3c0e78fe322dd361e097903f1b0e3fb484781172486)) (q (ReplayFast.packedGroup 6 0x2acc562914921ba4bdc914519794a22db4588873d027a26d40998e330e6a25d46d5897f0e2243e49378a4514b64a548488f2b218a48a486e9149158a2a9455850cf8e7a083c6b68b11136a38c47178115177e1cd44ba82d912fe3a6c87c91b1219d36ae94b8daa9e671cec79991969f3f3b148188f9f191946264c59188a1e71cec03490f29b3345d48df873b0e663e3439e820f062636647738dc905e2470c75980ad25d604f40eb81cf03ba074468b90951a3200a4656813300ee1cc404b9000a5d71c6c90b4dc9a2ea366477387331f1a46fc39a8e4d131624ac6828f3512ea260c4cb89ad1276250c6fa8f07244625fc87c91c7136a49bc8b3873b0c46372467b8f171e362b347258b4306262a3c9758dff25d645d46cc87331f1a46fc39a8e4d131624ac6828f3512ea260c4cb89ad1276250c6fa8f07244625fc87c91c7136a49bc8b38dc919ee3c5c78d8b4306263f6c83f8ee7033e068c15882c32192363c5888acd1c962a3c0cb8a671e42362c0d28a5314be426c9128f2b218a2fe409e873b0c461cf410789750e6a35b45b68c0124722db46c789b51c9a262c7fb8fc71b5e38c46858d1923de2f5c5528a471b5a4b7c84552399b223dfc7929239259202b408b91b11a8e28f455291fe9bff37fc4da82b105862b3439d87330e7a083c39a8e4d12ea262c6b68b11033606ac0d4863323322db455290332192432c591908b23fe291c51e91ef0066064c68581fb040636bc77e92d29bff3f6c38d8b111c962a3c5298a5f1e3e362c84d92251e56431409e89b50e7a083c39a8e4d12ea262c5b68dff1622392c5298a5f1e3e362c84d92251e5643144da8e4d13161cf4107900b180236bc7198d0b1f4a47bc55282d9148e4b2411f908a9bff3ea454c8fed23de342c6d7894d129e3fdc0848d911efe1ec46a28c991f293ea65b68b1115662b148a490dd24562c547d4911ea197149c38892df2196179a975ca8f22ea366477387331f1a1cf48df820f0e6a39344c5892b1a0a3cd44ba8983132e26b449d89431bea3c1c911897f21f2471c4da926f22ce04f439d86231b9233dc78b8f1b159a392c5a18b110626396490d92eb06263e3439e9175237e083c39987351cb22a3c6cc8ee71c9a262c4958d051e6a25d44c18997135a24ec4a18df51e0e488c4bf90f9238e26d49379167027a1cec3118dc905620b0c67b8f171e362b347258b43162206940cf81a3032e294c5338a5f1e4629d46c592251e5643147ed90c91b1e1c6c6ff52eb977e4bac5df89b5159a1cec4c58e4b035618cc8cc8c1f16da38b455291bd2596422c6669206a5d7294c52f8f1f2136362c9128f2b218a3f6c8428e2d026a38cc9758dff951e392c5b68c011b223f1c6ff915d21b930064da8e4d1316392c8058daf1a1647bc7f68a9915662b148a490dd24523204388844708c211746008c0f25f93f6e39d854b1b261cc2773c73b00d23b9a6e4c7331f1a45d48df87351c9a262c4958d051e6a25d44c18997135a33dc78b893b128637d4783922312fe43e48e38f1b062637226ffcb6d259648a26e4c73b0e6e18cc2aa8a51159a1cf439a8e4b22ca2d0c5888dc9234a38fc97589b519563c8c5b6813d24de459c52f8a75244237fc7ed8c95039e2a945478f29244a43145588ac522924374914823f208e149c3888447200e1cc48da8c0118b13f6e5a18cab027a37fc5b687370aaa404c319873d041e1cd47ed81db238646f4759823d1f863cc4770908f07a23b927edc13d195626d439b8e3f0c4618cc2aa8a510e7a083c39a8e4d12ea262c725916516862c4454792251e5643147ed8ff7087636bc68591ef148e296c94a8a9915662b148a490dd245208fc82390030a4e1c449648731236a300416c8c5925aa38c27edd0130e7a083c39a91651b223f6c69387b11e4a48e426a838f1e62423c76083c71dc937fe5b689b50e6e38fc2aa90130c4618cc528873d041e1cd472689751316392c8b28b111cb237fc90b8ff709a610ec1788daf151e342c91291ef1e56291c8628a5b252a2a645598ac522924374914823f208e400c293871125963a7439891b51802423c7988f8518b137fe39e820f0e6a39646c88f9305e20e0c26a8eb3242e3cc424c8dfe9c2345ec91452b7951e422a724c73b0c4a35e480652bd8e6a134c24a84331dad36de247847ca40f36bc93d8a4699cf29148f78c269cb33dfc37a9216a58f4b1c4674d4f8e6e18f46a74dab9f623e4a90dc3832435311e62390271b5544568478e089cd3305473450c195824302913d16714bd3e368ba8f8ca5874b0c6eb50958282329a94bc43b09a64a5a7e9cfd30e6d3ece2fd8fb29f271cdc6998fdb06a2346a960c7b7099931367b18c88a5f70e0497d4ed9888e30a42418e25191934f61c085fb0ba53fb65298737148e309c52d8a3d1c9e4a52879ccab21e5374621a8dd0a1e743cc7514f33a2ea3e328b7cd0725ad355e21b8d569a27111c8184d659aca344a6acc43d1d994146398863720a13e367c6871f0e754a5e26687b71f41361e87c926e9c4b121c244874ca597093c1248ede9f9b1e6c73752d5992234627c6c5130d9e45948df83130e661cec3eb86231f1a04f439a92d51f9a0c4c8df873b0fae3e343999165259604f484f8069026a3e247198e249f9b32b439852d59f3a4b5439d87d71f1a188c39991651f9a) (ReplayFast.packedGroup 6 0x49aa78ecf1d2521385e2d88fb2a02b0e645db50238e7e2c8c6b690229a1f36446938d0e9f1b02d407b511da23a2cca6e1cdc31e85336e347869119b540660f181d91cdd48363118dbb1d4538d614f8e34a2df25d44bf916f0e694a4e46788cd013e445c94992c6a2e742fc8b952e58e76459438f873525ca483439d52cfa11e3e92906c5b1241a4b3c15c87351cf20b1439b89b51c9a262c4958d051e6a25d44c18997135a4a84399901919fe3bec94f897f21f249bc8b38cf71e2e3c6c5288a5f1e3e264c5a18f8d0e7a2c447259015147a38fc5228e1714b6488494a90911e56466490692cf058a1cdc4c589750e6640644958cff1df64a7c4bf8993136a1cd47268d051e6a260c4cb89ad254243e4937916714a2297c80a8a3d1c2e38fc5228a5b252a424415c8e791f1a1cf46b686331c961554388852720063b0c38d8b6d183e2b1472587351c9a262c4958d051e6a25d44c18997135a4a84399920d20323bec94f897f21f249bc8b38cf71e2e3c6c5288a5f1e3e1cdc4c98e17244238fc5228a5b252a42447958e791f1a2c4486186330aaa2d0c56691a52292308c86e8f39218e2cec59591b108f230ec6d55199959a46648628b6d183e384280ad2cf0e6a1ccc9068e791f1a1cf4154820f058a1cdc31985550c4a32b41c292e10e6232ac0a6903f1f4a423c67784d509a64052967c73b0b624b3a80bcbc5202d37f63ec8dfca02f2f0c5e39016a32f29d49104c4fa3de393439a52cfa2ea46fa8b0c7351a1a4582972c3131cf1458672691ee9fdb42447a18a9b1fd9327e85e8c9f22194ade289856e9ff73fec7834e59a28204f41c292429e9f1cfc2238c291f3f130c7cf84caa05f38cc817520d8e7616c4906522980d240ba773c11700e23e9262cc73714a238fc92a4f9f98823e7a935d1ad1932375a7f7cfef20e546c66688b23236236cc9358c58a37325fc87c4cfda47e33f26f6c5431bd93fb6588873d1e562acc7f6529d872e17b26ccc73714a6393c9554f3384ce470a906d20d22ea46fa906d20d1256341449d89431e66228c6818f072446262c79a8985132e402467b8f191b321d048ba8cad11724a748dc91c71e363e3439e83130e6626d493791672312291c87a8a611e3e488477382a9147a26d43a0873d041e2c445a18b6d159a392c8c48c2721223cac60f90c5158a452486e9229245608fc58a92c9223e0bc45608a8f15322a945564ee78e761f5c7734feda18a3842773c92b1a0a24ec4a18f331146340c783922313163cd44c28997201236643a09175195a22e494e91b9238e26d493791670e661cec7c69189148e43d467b8f191e36298478f92210e6a43f43988b4306262db45668e4b1dce3fb46138633248a38fc51e8f4f200608fc6688c589e9f4a5452d8a511ad63d3c39e820f0e6a2c447928e59015a345c55292b69e9f3d3c8b08507092a4b928b0c92b1a0a24ec4a18f331146340c7839223131636643a09175195a22e494e91b924de1ccc39d8f8d2312291c52d8a510e6a43f41c28e4d12ea0c4c8b08f4f0a0e143496792e5189e4af476b8e1909aa33347104ee78e821cf45888b6d159a392c8488f2b218a307c562914921ba48a4915823f162a470c88f8a8f15822a645528aac9e9f1d0439e820f0e6a0e1431290591ba63d3c8769217015a074464352cf8a0e159c9674d998e361cea8aec71b0e753cce39d871f0e763ccc189915c9e673ccc39e8b110e6604f44da9161159a1cec725892b1a0a24ec4a1898b1e6a33dc8ba8b431bea1c6c3eb8f070e822db49118d99130a1b4415489971e3228f48048ee71a124a8485f919714a6297c78f90cf211e04c48548f8901a20394364894d154a36bc8dc926f213646249108fed1e5242448628ab1158a452486e9229247a3d447d4515d8e3a1d02867c7330e7a0aa451e89b5131624ac6828f35130a265c80492a1217e33dc78c8d0914a6297c78f8779054e0a843a0820f16222b3472590cf01ca25346d791b924de426c8c492211fda424479590c522ba08fc96482f1151e2a647d4515d8e7a2db4588922922ba4372867c9b5131624ac6828f35130a265c80492a1217e33dc78c8d0914a6297c78f87371dce1d045b68733159a1cec725873512ea25fc87c926f148a426c52d9221219e04f40998e3305861cf43a08b6d1622065c0cf81a314ce4a548488f2b218a33e45b68b110e7a0e646b1922921ba45245628aa5156133e667c8f81245243748a48c1f158933e639e820f0e6239cc7fe809725a5433e86790850e620ec467c4c1f954a2ac28cbc7330e7a1d046cc82a9147a26d44958d051276250c6fa8f072446262c79a8985132e402495090bf19ee3c646848ee70da2083c5b68b431ada2c4409e9161159a1cec72586331c7e465c39e82a91c7e3c8451e8779054e0a843a0820f16da2c444da8e4b1316069416181a903562a9460f90cf01ca25346d791b924de291487a8735231248846138f29212243145588ac5229243749148ce9047e432c7288730a32f29448099197211e04c48548f8901a20394714894d154a46f497b8daf203e2c8c4c091b919aa49bc54792891a5d465e39e82a91c7e3c8439d86331dce28f43688b6d16862c444da9161159a392c4c58a5114be29d4910919708c60394714894d1b5e46e49378a4514b64a548488f2b218a462477b8f431536))) (q (q (ReplayFast.packedGroup 6 0x291465a8a5b252a2a645568ac1223e33d45958f3d21563d247a28f431dee46245eb88cd222e01ec6a5534189de4cfe35486ad0e994a0e52f8a752442296c94a909115623cbc8628b2325462a6492592eb20364a0a8a6c1c51d0530ee61d85d722994cf639884f70e260c0c99e533b8e620e5c99d527ba46a49ea930c7350a1e197c930533b86061c4c398863719e20d4c27b909321124cea62dccab00d243ac3988dab1c660e5c6a18c150876316c262533d8c6e0e5c678909306a64cee21d90f11b554aae39b8a511c7e4aaa99cc74102224c8a99bc74125de4c8c87c4cf18e6213dc67853358c6e13dc1cb8de7069a10226d5c73109ee36aa999c73b195616c48d25331929a253c24684910e993b1639f86470dae3b12997ccbd25c1472e36b91caa65b4b9439c4c839906105466d532b8c424b82942c97522de4a1282ac6930d2a4152697c71f0e75482655c8abb03e2482469753298e6e05ec8cf53278e76189c6cb4c4da1e20e542f28c4c9d6f30ac75b4d43872e18dc6a15325991a3f0c1c784cea6471d041818d84a6334c6439f4f85991236ec7c25321957207c455d531f9bce3b3a98ec2c919513a0636986cb23b139b639884110c6239b273ece7d0f7a3a0298dcd2f15754c6636b920e9dab0f6c76a51b38e7e356421e91b31d41478639d8d930c4e1ce48f09200a50b471c94253178532420298ac299057e0a4a989c73b0b82366a988cdb323394c3e14c917505254c360b28ebaa6171c4c3868ee09dff2f5c4ba8d0b1a064b748b78735242a3bfa8aac34322a938e61788e3902e61a5c11d52b98aba331296ac21f25a938de6b98f310cd238dc39e4d4ba052352a932c73d05e2499495c8d53015e322a95cc73d02e24ae2689cd130e7d4c2672691eea60f2a649619294a073035c0c690389883132c62084c2a0ff133483f84c4a60b1c4c38591dca6071cf41078fcb1d3135663538d58a603423c0888f80a4a7194c92952ff9c6605346404c7b8e3e1cea95fc38f0bf617ca977c1110e6a25d48dc4d559aaa1cda72dc2a90e6530e664485211da1492e6dc8c971971449671984f302654946693851b0b6238a27f8c11520f144d65288a5f1e3e44d47f852379f6234ca96ac29f25a93b1e389870d1b093e1687890cc98b73f0c39a4d639ac60e3c388844718b630a46468f5f0a3e1a3296ac18721013d3e3888f4e9dcb1d047168d8299db371c6764edd9efe1bb476e50078e8238b47e6504788921332607c7c90ae9397e6438e5f20f1378639e816b1bc14ade31192b69a931d04178820f1a91481e68c8e30a18f0d2c662509595322acc79790c51e6e42548634f739c6605347b952cba23e332c5614efda11e43aa610c397184137ce2a98f529f9b1d047e68df2a3ff1cf41078ced8e7a322c6ef8cec9b5b464c9244dff9bfe15da5ebccbf0e654bd697a87369d9f1cc41d886371aed317e39e87350e0210dc6fd8c5f1d9d48e68a084e70261300679a892b1a093bd61db8dbf0aba0cfc2308cc49a1f343c39c4cf399e63bd2906d20d0e7539663118e589bc7301c6f150cd8c9243326cdcd9b0e752f860698be0a2a312648a84e35830e38d27dbc5b71f6d4bee97d8738a437486c39c50db9836436a929c5b324a536163a08d851dbd3bb60c28eec99a7050466952c1a582132a5e8ce3317a146c670691b0a30b06448c24cb999722ae28d4c11123512fee5e38bc31d192f265e68bc91d192fd65fa8bfb1db54b6639e8b1125b1476e8ed8738a193392c5488f44a0ff423c38986ef1dbd3f6e64d8db8a46b48d43994ced82e24b2265ccabb223232e2926d1191e52431479b8ac5229243745958b3b1e1a35947858e27166e2c9c58a911f15822ab454c924d24e539963988de7191a0e347324da19b421cfa729ce530e69498e699854324c633b26ffc7a70ae5394e1bf8e529bc71cdc36a8de2a00338b48918fe49ddb05ec776509596762cac86e914925d7466c5634dc986261c6c7374da18caa1b5c6d04d2f8c02181c3a64eaf8c8e3aba944c7130e1a3b7a866c509219933563139062a03f1cdc15b817b1cf53c467808f491e224bde7258a90a3671cfc36f91b2a37b1cf4645816f1a893bd677a926e9c5318cc6d34d558c663552728cac3223d438e8718e8aa007398480150cb8e7a0a6c8e4d1c90e7935266a4874099f3144c6bec6cf1af9334e1008ccea5fb4bf42d08cd29f53450409e83e297c3118c757c6d723b12f8e6ee8fa5022e47ea5f3c4951d0940264bf8999201147ee09e91fa97bb2f747398be717c63aba5eecbdd17c23aba7a8c3850c4a0f9a91ec7370c6615542938ec2a5af1cec39c86250b6247f42eb92e09b370ec46cd4ef59a063c3c4a1929f13023bd496b87349a7b18ac69e5249a4922cca743ce870e65316651e8c589a971cdc74187911a953da639c85bb1ed14a7631b929c9d1b3a343994bd187320fdc7384bed9d1e2fb45e84ccf854e333a867c14b1ffe3e92708c29f210536ae39886370e621c4c1cb90669877477c8878c88a1572c8c58b8b27167a3c346b28f0b1c4e408c8558b38a5fb3fac2d18cd29a930c0c6a45029839240a268ecd1d25f92fbe5f78eb299fb188c2d88d911a1e1ec42868cfc9b47150c6d151b19d7a15ec73d4c239b163ca2833d0671f69400e8c28c86a3333f2c7495277a23e49dc560529184e2) (ReplayFast.packedGroup 6 0x28f468487351c9a1cfc99c898b132e26b495090bf0e7a4b744bf933724de29145308f1f19362c3c5918b6d1c12423c7e682ef220e4414847843b0e7a1b3c0698e610d861af415b91d51e2a39fc1f286a90d5a317463b874d09de120c05c91b91dd544165a19283220a299a883c7410e7e3f341778a530e6e2c3c39e8b6d177e346478a813b221a441c9418d4d168608146ec90809e7b32342878e1521e146e607380f69dbb1d0476e8d84a22b1cf439a90890e6242e48784edd9dba44525e0c99713592f5639d86270a96458c751863322c6189c2a58ea30e821cfc5ea82250446448c31b873097ab1d045ea82f10e7a1b3c5878f7f180233dc4ba89831e3226d451e8d090e6a1cfc18993391c9a262c4cb89ad254242fc5298a5f1e3e1cdc8b186270a963a8c56690ff16da480487e873100e62f0423186c70d824b746688b4312fe32542848ce520e24cdc71691230bae49bc9028aa5229e29149358a9125052f062a5862724021cc4038807300d222e43a08bd505e21cf43678b0f05de0bac7bf87190e2e0c4c8b18ea3159a1cd45e08e2d2246346478a8aa5228246e43618f3d15220e1462f914f0a263ecc81351b98e7e1d04189854b0c4e4804398807317aa3dfc17582ef05e21cf45878bc11c5a361417f80711a323c5409d910d22822a94891920522c61b3c39a80691f56228c45c8c0119ee25d44c18f19136a28f468493391c9a262c4cb89ad254242fc5298a5f1e3e1cdc7518e0d0e321c5c56690ff16462db45a191b90e6a43f47268dbf007601ec8dd90d9197223348a18df1246a142467292dd0bae4a148a78a90a37346e41288eb11e6243ec96e838512fe2a4499b928b250546e639f87411b0a0bfc39a90fd0d9e1cdc313854b23720d0c8a18df10a1247642bb9165220e3a0a8dcc6cf0a961cd46be8cf9208a15c45488fc323712f068b186cf0a96189c39a92010e6201a47d588a311721cfc3a08313267243f4751862f1c9a30044ba89831316265c4d687371c1a1c6438b8acd21fe33dc78c89b5192a2f040bd9143203e0d0c8dd8e1519f241142b88dbf15223f0c8dc908f1d2238243848c8d06fe394c1f492611d0231828dccb430e6a39344c58737147a34244ba8b230e7e2db43a08d85154a0bfc8828e8322ca0ac411e91d9258e48d4599865b0cbe4b749428db9241210ec2448ea8a20b28f488285ad0392482486c8f1d25ba46e25eac741180233dc4ba89831e3226d451e8d090e6a1cfc18993391c9a262c4cb89ad254242fc5298a5f1e3e1cdc8b186270a963a8c70687190e2e2b3487f8b6d17aa1cfc3a0831326721c6438b91630c4e152c7518acd21fe1cd46498bbd17722f0408a80cd1b0a2a94389933d240243f462d8f1511724a8c5a186c70d861aec6268741022a324c3139019070a396461d90ca989b2a4479e873d015a397c14d8c4ca5471cfc3a081151b0a0bfc0668f1502760bec09f910d22822a949028c0119ee25d44c18f19136a28f46848735267239344c58997135a4a8485f8a5314be3c7c5b692a31e6202b496e873d161e25fc99b926f148a4a0c54883850e0243ea951c73f0e8204546c282ff019a3c5409d82fb027e443499c90fd154a48146498c0119ee260c78c89b5147a3424726898b132e26b495090bf14a6297c78f87371c1a2db47588243049a094496e897f266e49bc52292a30c4e40641c28e5918764b22951ca9125462ae455d8cb903e200ec8a6874a97ab2a9490090fd203e1cc445c8b4300d201cc89188a31a2e32540bd8ee31cde41ac668812b024e3a4439e816b1eb64b2411e826517aa2c4439e908f0c5e1cdc70686270a9628f439f8b6d0e8226d41a191bb230e36fc74190290d9a4b747f592ef220249bc1cc85db148a39cc55d908b17a62a448ff838522352f56644912b17aa00ec03d8199206e2334533923514ea4b748b79189244249bc9398ef71fd92f5639a8fab0e7a1cfc1328d6d1622423c45188b90e82300467b897513063c644da8a3d1a1239344c58997135a4a8485f8a5314be3c7c39b8b2316da3a0c814834712564b7474792ef17aa49bc8ff90372136445c9108cbf1e52462486292731fa2424460f917aa2571b4435a912aa05341142b88fc3205244045ee8399070a39cc88dd11b07d13a46847873521fa3344313854b0d9e450c7d58343237638548228fc322020e3c6468fc71c1211dc32e91d8a03f1b1c39b91630c4e152c7518e0d240243f4398807300e2448c68b8e61192a407c0bd8f5b1b7e1cf48dd9142989b090c74c4f3d94a628f44da87350e7e4ce47268741180225d44c1898b132e26b495090bf14be04546c282ff019a458c649933d1e2a04ec17d813f221a29d49128ab10a96189c7d58737056e33dc78c8d091e3e48848a088a30ee243f438992051c1a2c8c5b68f3d06fe42846268343237641142b883e51b7e33348838e831a9a05e41208251050e3ac47f880e701d22c3c49580f71d2249a449d92c71d163bfc686924d19153136317854b228631342848ce50aee146497e8c8d220210ec21b84a321264d0433d4f3d980233dc4ba89831e3226d451e8d090e6a1cfc99c8e4d1316265c4d692a1217e294c52f8f1f14ea48849128ab11e5e228c87e87371c1a189c2a590ff16462db492191430a12339449592dd0aee3af42eb897f15764cdc562926f2292)) (q (ReplayFast.packedGroup 6 0x422487e92cd20e24ce47b5822523da1cc46058397228643c47678ed5238237aa838c7351c361cf487e908920e2302c03891231a324a2470d873d0e6a422487e907118162b347f78e910e7e1d0464780711eae2a9476f82ff17b20bbc1758d190ee204dc09d910d00d2228c2308c0119ee25d44c18f191c9a262c4cb89ad136a4a8478d92cd1efe2c3c87f8bd522c62db464d8ff70876134c21b8e0923aa41fc6fd88b9070a2a4487c834320e143e666283570e6e294c96a8f23168624ac96e897f21f249bc8b39283148e46246d78cbf1e0e445c96892c71276322c15180fd19454a261a18fef0e7e1d046478e1b0e7a1cd484490fd181601c47ab8e910ee204dc8a08bd9251201a47bf873d21fa4b348b18461198a0d2438b86270d9e490c38c8c45191a143c2bc92fd0b42168c6378c71194a39d4779874d09423ac427790209843090c59950e1961e1cf41bf838521422a448704c0b98161cc427b90770c6e3082838c7351c361cf487e8bd91efe450c6f890711c361cf439a908921fa4b348a18df11daa1d044ba8fef17b20bbc1758f7f21fe26d470c931f1c361cf439a908921fa4b348a18df11daa3fbc7489163266a1cc403480710ee2346409b91411ca54c7e7e18c8d1b720dfc1c792dd12fe43e4937931f136a1cd47268741180225d44c1898b132e26b495091670e7a24ac67b8f191e362c3c7488bd516461cfc5b6806900e601c43b8912311462b3468c8f57026e3b7c944914102762a9417f8dfb221a3cc47908eb10892090c8498b3309ee22e45eb9189148e43d49108f29218a44d496a8b431fa243748a48ac5156248948488a911ea6366289acb0f0e7a1cdc89a8df315214c7e98f8730a67b43e496e897ea0e31cf43679070a0ff13dc1cb907e9bd7458c3a087310c6e0e5c7678deb1d45394e31386cf0a120d147be85789fdf2f647bf8e1b0e7a2f5439a91630e7e1d0408a90fd1fde1cd408890fd259a423c7049163192a43b48398cd10e6e0d5c95c86dd0c660cfc97a851b1f8632341c78e5322020f742f08ea29fdf38b48918fef191e193499e4bd99c361cf47488bd50e821cd48b1873f1f9a04545ec933b1ed6088c7ab9123191e4cf639884f7211243f431b8fc71cd24b347f78f91191a3b5628c85051da14cee3a08111022a423c39a91631dc61c4c99d90fd22464b3464a90ed19a241cc39b835725721b743198ec3067e146c7e19101071e178c64692e1086e0f7476a4e1ba1fe3a445ea87410e6a458c591873f041e0bc40b982a92672386c8b187410b8a073c99e811522461cc43138d9aa67b1d040e78bdb1a321714107933905e23614763933d041e02b495b8ff0a67b448c398933d1b5613dc24a8fa09c373b8c8938e6f211e04540938e1b222a01a489188a3192a3bb439b86dd0aaa18cc7d891470e6a1d04107933905e2449c737908f0e6e1b742aa9103117218cc87e8acd1dc6445417f8c310e82083c99c84b9071e1efc39b8c0119ee25d44c18f190e6a39344c58997135a26d49508f1b154a0bc40b982a917be35b45b6835706a211a48398b11239a4b2489e8f3104ce4a4c96e8ea9246a4bbc9258c8d231249bc9289167152244d2618cec30bc64c9a8a3d10109aa134c7c94fb18e820bc4893908f1dda1cdc36e8555192a083c87e817305522f7c7e387191f62451c618835706a2322464684411fb24b04703871719ad30c639b86330aaa1b746688eb51d86178c28d92e1191a18a43128c9718622f946628c34a28f1cdc31986dd21fa33442619101088232241ab91472572318c19f8fc2a25718948064c35a0e647fa881c7370c660d641cb84f7220610248808c63186a3f0a88ad1150e614ade121823a9d230c4c3a05115a67a11048b74bd58e820c4c5ea87410e76171439a873f222a083c6d493390e263a4422092b70e7e1d0488a820f26721cd47489089162230044ba89831316265c72689ad17aa1cec2df90fd19a20bc42d88a910b8a39bc08a908f1b521c4c5528d6d0c4e152c87f8acd147a33dc78c916316462db44da8069224605ac8958fab1e7a4b749778f1d168637843619232a56f1cc48b7c4f7072e424a748c741180225d44c1873f222a083c99c898b132e1cd472689ad17aa1cec2df90fd19a20bc42d88a910b8a39bc08a908f1b521c4c5528d6d21fe2b3451e8cf71e32458c5918b6d136a43c499e9245230e01a4891873702d640f45a18e9116224b749778f1d1e7b2aec6dc85d509a6440288ac73d0d9e1cec2a590ff159a2f5439a916321124454034807300e23cf4552916f152232f41a192b6a2df306460d8e190e6a0dfc51e89b51c9a1d04600897513061cfc7ab93391316265c4d692a1217e1cf4367854b0c4e3eac4519089161e171467b8f191a122db48788db9248a42e41a18e150e6e294c45c8fa91ae6297c49592dd1e3e32fc6c5916f23123ca49379273218a426c8488a9915622ab49758ac12292447c8518b4301a640f47168f149e7b458c39e86cf0e76152c313873517aa44540348fab21123cf439f874117aa1cec566911500e601c47ab933922c61cf4367854b0c4e1cd40348fab0ee242242e290ff154a43f42d885bf21e21c5c38c8a9119a249141a191bb1c2a1cdc2b88dbf1ae63b7438982ff05f64cdc7bf90071cde40f4748533794a61cdc3a08c0119ee25d44c18f19136a) (ReplayFast.packedGroup 6 0x43328e2c71b0e7537de78c8df69b3b04f46ce4c4f980226d46278985238a4a844ba90089fab4a848e24df79bee4712701c6dd1c0533f66808f0e9a83262c7268bc0a65b024402c8076a35f0e5c38891ae989f33dc4c28f189b9b02e46e64ef99df2313a96ccb111e5643147f392d89edf0a6c7b7829298873adc621531d82aa081c98e4e45a22e4b447228e189cbf3dbc72f4d7f97de322a641cc831afd2f565ea87409f5f0e5c31b85e69d6f3adc7614f938e6e15047c94d11870613542fd8ec09f0f0d1461683e0a21325344a78bfb091e43626cccd9922124a52874d0e90e7d311e7d38c469def32ac1dc812ea5b74a5496d92031ded32a61618ca8a0231cc48088f87191934fe39f817b1a7d4cae317932a9ecf1bcc7e64d358e6e34cc69a86df06a23d9a863c33f218d3ffe7ff8d11190d418683083e899831c4c3858d84a16b307485a4bd5843e4c8a92cca530e6e3c7c7919259217d30361fc83fb08f549be6b9856e9edb12948804eb58b263ad27bac4f71ee936760698d9c9c0b38b41888eee9eeb0d6431d8f749bef40249504db18d9e14246d84beb8e361d0296ec2ad056a1d2a91ad2351a153c862928ed09fb73f6c65c51b58e6e149c36f91b4a6374c6c55c50d78a4e435a653c13f061e0aac6534f1f9e3e3c849018a5e98f331e445b8d0125ba2fac9774bbf977e3f8c39f864724812fae38f873a9f0325d48044c7998f222e468092dd0e761c7c9774c7998f204448478f810e7d45c636f91709e0f340c7834c7998f21ccc0688beb0e6e31e43998e2d0e76155409692ef25ba340445c8c9508c61cdc36e8359019237dc702863d1ed9411e8238ebe9edb1cdc1ac84f71eea3db25f5cc7917d649bc4958d050e66423c08881171a32034409680c9025604a439a92ef12764b7423189431a02340c606929f1172228c4a6894f0e76038c072849102162f546608faf1a2e2fcc9964fafa2ca3fdc4a784f7192a18dc87e83971f5e0fbc1a9846522863504261873d0e2645a467e4cc19a06228c39d8bd51a0222e427b817b192a1cd46608dbf1faa18dc87e839708122f641ea84d720ee37dc36d871720bd330639d81111a0222e47fb8bc902f633042248ce1018233ac6fa8d170fae4ab26fac1111a0222e427b8d0311461cd43c28117211e4c046fa8dbd2582350439c84c31f861c4c8358e9722d20bac6f74cc18e76340445c817b192a044439a8cc105b64b7c76d4cc199824c0487e8bf117ea0b5485c8ea49983340c451873b1a0222e40bd8cc109ee1cd45df93011bea36f476d8bd90e721c4c7e1854b1a86318c309903a9f5f13dc6fb840907aa41da956cd930e7131e663c87349c370e5c31e840898f331e44958d050e66386c60c8c1d255a1c7c39d52ada5de4ab449d8fae9c3731e439d8bd5022e045470d87371a06228c68088b919fe1ccc954928f1a8e189c8af83ef07e20f546f3871f1d46411487e92ad0b7e1ae46fb9076a2bf4aa463c873b17aa340445c8d0311461ccc09e806922be04444958d05251e189c1cb8df50e3e1ce497792ad127642e44a19313129e4a7a7d7cccd17b530364958d050e664bbc956893b20162f6a954cc790e76386c39b862725514c4e39d83131a0222e4847863724024c4c87e84090b8a16fc83984650e7a130c3898da8a5531cec68088b90e664aa47168d9b2172152c64a8d9321fa17148a1873920921cf267eccfd0e71386e63c8d0111721cec67f87331c364ab485c8627181a43c47d74e1b8e3e1cea63cd2dd25de1c7c39d50479ae63c925ecd08f1a463b6c5ec904699ff24ac6828733211e33fc38f873a99ff4bbc088878525ba340467f88b9127613dc4a1929f129e31e4233846d072e130c384870f1a0222e439d8bd50c6e102482f87170e752f66181811b1db549be399926f17b21cfc1078e1b25de4b747008d010e7622e439a873d2112323c31b90f118f5386e38f873a97b34c045ec52d58e7a143c3498e7c97b322e468092dd25de1c7c39d5085a1e24c9a937d26f1a0222e408b8f5726021cfa937d2dd25de1c7c39d52ef936a4bbc9374e01a51e340468188b711463804842873698f731ec4da926f25de4b745ea86271d454a9e88b92d1254e38625edc943253d471e97791c69cfb39f439e4bd59a020ec445c4bc797962f345e3873d05e247fa748c11121493b2639f8ec90fbe3b327f7cfef0e6541c631985210bcd4c5e0c393169fdf1cec3a08fef0b8a073c838873f1d222f543a08fef039e2f6c68c8bd925aa2d0c7278aa50f2a171470d90ff180233dc4ba89831e321cd48b18b6d136a045411292051dc24ce438982ff05f6262c62d91151c9a265c78a89ad25423c6c99e85c5264d4cf65298f23267a294c09f813b213a228c39a90fd0e7a4b347278acd161e458c39f89b522ce4a0c09f813b213a45047278acd08c23cbc72c8a909e5f297c53a9221161e2c8c9128ab11e5e189c8dd8343230e490c8628dbf07ca438455c8abb197207c4018809f21c54a0e6f8914325061894887850b22fa3a8a941ca912506291c8c486271ec6366c7518ebd1172383491a88cd258e01ec1588e82a0e3448c39886271b3545f62eb917c97b33fbc2e29163264e1cda99ed33d24dd3fbe70d873d17aa1d0439a873f1fde32548768737211243f49228c889fdf3fbc5ec8e1b0e7a3a4439a873f0e82))))) (q (q (q (q (ReplayFast.packedGroup 6 0x359458a90949f1b2c8c39f8aa521323fa48a48cb515322ab47c6531f85e2345c7e650218a4e18cc95f4c6f953245245568c6e9de716c45f84e759c7e3c7a652ce3f232d3e366459121161e4ad46b68f8c99433c248908ca098df44846f550659ada4192651cdaf0e623f243994c8b954a2c8c5568c09229247dc79d8dbd1b3d4a3e51e8f5d15322ab46049149196a3cdc7848d651e16387c59d92b52242394455d9119251e3d127c6cf3721c9328695a8ca09b7b2c8c39f8b3b167a2ccc59a901b164e09c46de4deb962237aa6f7ca910e7244847288ab9157644647a281f31bde3162752c73d05523a9284ad02321293d567aa8f8d191532fe36e8f929b5f1c7c39d50d5a4aa2c447968f45218a39446f54c0b96221cf45568c092292302c8fb8b151e7644847848abb1aca182487bcf0b231a43da6cfcf091b3d42367858d649a0334048468caea60f438c5228f2d14b6431479b8f091aca3c2c70f8b3b23ee45247f48f1715762ab430493069d273a4c05a90d4a1f32cec58a92d99e1a408c6b290959c4e3c2a6f5cb15181535be39c805903ee35ba86acc8b03e64352933cf291fd2431493350e59e12328659d8d9f9b3e3592832d0f71e15367e70f8f0a98172c4439e8c0b204a387c7858d651b3e4a7e79d90dd1ada2c82928cb1518153ce652887371c7e3c8a6c4cac11b11488e4a192229e973d2c59c4cf599ea2cb286ed0dd1e71302e86e8b2c98132acc5634f2d95623cb278bcab1158d341e6838f1699ef33dc78b4f199a0e3c62784cb6d1e113c365b68f0c9e172db47854f219e423222603cc071812302a98bc20d262d2fbe5f7873c97af3bec5eb4ff1819a3fc260bcc1724a1426684c92889df7340c77d51c18e224702657ccaf253d3e9e7d39064a217362c7955115855244526e8ca3d1ba148f691e8736a46f1c447bb9236a23b44748858ca121c93f168788fc51911464638491909a7f1cfc7ab8d3f190d447e6b98c389e5f3cbc39e4e1b869e103470d5193822a373298ec301263936b66d6841f232548ae5888b6d0e822a6c5598ac5229243749158b15223e37ac56052ab8e6e38fc52891e5232e2c8c39e8d6d16222db452292ab240642547258aa525b147fe88b92d123fd311e01e90389d3735cc74d5173947a1cdc5288e3f22e5374652292aa9ed31cf47b487390a261c0431186cf1be237446234dfba3de49ca741c6d71a25480e78f9203212145864678427119947e64c59273252a47e48b08c191d0548161129204a4570c4c915528994a21cdc9139288a0ff49fc8f78bcb948e296c6cc4fdd9c7e3f7285ac9a1216a267a5e6cbcd179646b276fcc13182a375a60ecc1b183a375a5e1cbc3178a46b2944ce3f245937ae5528aac9c4728f47ae8e23212147067bb8bd119653a0e88b92c2a38f41dc7c091c6a4cf45245b692669af735ec39b4c259b72448286bc711072a435a735d0f11cd530ae6158c24a3e716c48f94e6b9cd6322297cd2f917e94216842873aa58f189c39d4cdfa5b62a62956c94325593dde3888f7698a71c7c39d4ecb8e7e149c36a8ecb18a6337a8c4ce55259145f694a9090a377063c82451f9a52a49cc8fc91baa32b1d0417891949da71ce40ff80571da542669139098a21f2ae40fa8abaa1c7291463150e1a5024be28ddce1922c13d2692f8f4898c733ac6315095952242526e8c73d0e0216ec65e8df11ba13cbe10e91c89ec743f47b152839a4a0a4a756c73902e60bc47564ed38e7205cc1788ed2a67b045c08a8e60a4931cf48948ea0a4c7189c3679262a31f37dc8c74ee99bee228c7744dbd9b7a2c528c9d193222610949245225a1fe365a84cd22d2132489288ac1730325316e6cc8f5ca1ff171439d523d8daa48f263dcd4112ee4022670ca4519c1380635f86b50ae13d8e64490f10a4a3d8a98ac21526294c4e7e393249d47045c85b504f81ba413a8afca471c453096612857297e32fc439b528fa4aa182496152a99a1649fc88b8e469ecf3dfc7b34ee98e6222dc774918ea2172ccc3578b34a35b46b48854cffa32e480c910503b9256340a6fbc93b1bed318e91692252407480c52d4d438c4e48028c7c92b1df548be188821505254c462ae931122b13b3639f8ecd1ab248ba681cd03253e488c8c78f069d4b37148de4bf58e6a39348e84bf18c66310a84ec2fd060242726f7d1ef1d1a49fa6ded11f24962b02956d29f211a34026fac74106224ce25fec6330b8617ca86bc5c321ad3e4e39b86331f252fbe74c878b1d3547ae8f58bef17f93406680929f2446463c8ab4df799fa250c911892b22ad37f639c85130e0237f490f4f139e2637da7eacd0720ee3c646a08fd4995f33f4657522594ee4892848ca772121488653b92209e3f29d48485167a2ce3c7a675d16714c142fe85f8f1e99c342fc5304c019802260a82fcc01130933de6008cf69e6b3cd44c150779e6a2612683cf3519ed2f5e5eb8d069a172f5c6854efb97ae2602681cd031df53c3e6818f0e9a03340477d5137a26e1cfa76aced519113d3e7a7873e9fff34647ff5315830e4c5261cd1f518713dd61d88f74a6574cac39d4bd98e2e1cea895d12b0e7541c62df90709fe308747f85251983a49426accd590e7d37360638dcc9a230e3c6884ca783fa329a929c54924a5378e6048de29f6f125c7db50b5982a42d2866c5470b7e) (ReplayFast.packedGroup 6 0xbb46358eb9254242fc8f28d8b195a392c7a4921b0bf21cc47068aa5199a052c7948ca91256431464f8f07245a4be47f48a452292296c93b8deaa31f32b472585b1234e22e44958f07231e390495090bf1b162a9489a892b136a39348e8897511464be494d8bd6a4772f3439d8f7b16221cd43eb8f69151e1ce438c8717159a294c39b8b43136a0c4c51e88a31e1e032491d90a51eb235e48a0813f12ea3d444958f35211a340c6849009254242fc8f28d8b233e1cfc5908dad195a392c39891ed263a086c8db910d154a394a5e6cbcd1ef61cd439c8a8f159a2d0c4da8313181e22e47258aa5125631be5888a3d1316228c7878e4d1a0e342481d90771a824a8485f8d8b1e52431449d8a530e6e3c1c8c78d87148a438c52d8fe923f231ba607ccad0e712f364da8a3d1316228c78787351c9a341c684873b1ef62c4439c87d71ed22a3c38c8717159a294c39b8b43062603248cf873f16422f346568738979b1cc40a68f151dee45044ba8f511e6a24ac6d68d411a064a844bf90bf1b0e362c5529306a33f032439c83850e76189c1078dcd195a16c4398814d1e2a3e9477b91411cb2467c89191ab1ea232549278e769ef737f439a4ca3a2b60e3c8994ccf827e333a89aca8f14a628f452290e32269485690a892b19453e163678f8508c23aba88ed11d214210747bd4fa7871e13548804cb7954a499a65ed1410e72487c1c28e590b7232f49278cb69a7b448c0a68fa49ed3189c39e87391ed20d0c67c4fc5a11243f49228fc4a3bf18ac39e87010a261b3c7ce91df1a7a3e9a8bac0d3053645d491751f9a52a307445191f9252a2f349385281a4ba3ae28c7c8a32076463c940907d919e233488b84211c8d30b61a28c2d20c13dbe15b873d05363dbc0c88e611cbe2fa41218d529ea747bc7a98d0aa0c7418c83e4f7d868a3eac7be8c0e986b47bc7a992349eab053416292d11ea92f967ab93229dd31cfc7e682f1161e322a8f8c8a3207625fc4c991d1148a296c94a8a9922424b2c7ed91f0a5973d1c965519ba33630228aacaa51e594bde98392f724cd4c1e51e90e3260e499a8efc62b0c9a193c64491df22a9340639890a7116e228c4bf8d011dd13e4639886371f214a3e796928e994345247958cb51e6e328266bc71b0e75415634786911f5a4152703cdb119113f669688ea4a5274a5460552af9bce1a849574c3182d2085c98752afa55e379a881d1192319473e8e78a989b3f1b346d150b5a16a37ba661c40d198543de590873f16221cf48a491f71e7643dc6cf519f8e761cdc8b1912325c205ec6e48e0d17f2467a864c8b91a15302e5888f2d218a2c8454c8c0aa26b296c590873f14a61cdc588873d24ce44d45998b35252a09ec86451479972499a846cf351e314cee0dd933aa1931a9c9354ce396462c4439e8a9b155a30248a491f71676338c8118b15224243247284c0b955a302c89f908c9e03228c8908e511fb63c027d8c38d1aed36ae5908b1124063cb493390c5181539c60d381a11ce13d065fd92d11e81302e590873f157244647258ff918154ade49d88a30e6624ac78390f4a67700c488a4f53919e233488b842125853f46123824b1d3144d6588873d0e722a3c84c8a991e5a2ab48628c09229237ac8fb91211e7643de55c8abb22323c2430790f71ac9425e8cb8cff1c9e425a7a4c73b0b62189465692e10e6232ac9794bc3a242372c58a8e27164e43647a58bc31e9143d649592a89ca748b49334d5fa0ae32327a2cfdd1e8947c691a91f0a0d741ac54c51318e623234732838d22c644c46af4ccb99963622954c8a3255249fa6dec8a30e6222e47ed8f10a5533fdc68592a9183638627edd2d122c23f6a70dc3b109ee386a6e5cb3b1b9636f296ecab9157607c40fa92dc9fbb29447ee87369d27437479d8dcb164544466b691109adf1c6c39d4db786a236da6d7cdaf0e821c6c39d519998023502652d2271949452e38d8740a5672ae455d911903e63a34959506b979637427d7c71b0e814ace72692b29f9308a41158fc8a04316c4810508da29247dc6cfcf2b2242431458a8f3b164e2cf46cf50e5968643927e4cddd1c5d462e31b918aa0431c448104ca397ae4742955d2ab0e7d3a465a18e1ea2f30bc48bc4daf9b5e0c4c399813d1d22328c96f8fc8a02f0bc410d8dc89f930c4c7e4529da4d649d27d6c4f109fa1d326a4c5c10b8a35227e4cfc9195a328a983cab922324c1a8e7d1ef1eb93f266d78fc9239e1ce439d871b0e663fbc7184e279c4e3c328e7c0c90e653f267e48cad19453f2639d854b19463f2487f8d429f9336bc3998fc9239e1ce439e82f11946044439d91271f5a301c94e4fad9f5a1ccc09e91cf0e7a405c39c82f1224e334c39f820f211a1cec2a58ca30c6e0b147d7906b1d7a18a40fc914b029e051407a9198a53b45bc22090f09f1f39847c752c7a3ee4cd28e7cdaf0e76473c64a87331f924b1c2e18c0720e54b1e39d854b258e328a8e7c73b1c5a323c8e785c30b7e41ca8e7cca30e76152c96350d9a1b23f6c8e7506b8e721cfc10782f120d63ebc94e8ebd1ade377c7494fad81921cca963d2c7240145ae8b58f0ca11b1cec39b8daf0e663f2484686191f59423639b873b19460ec499350f9a3ee448487c4f0d9e1a4232832cb231e761cfc6458f09161e41946b25335967642565568f0d2242)) (q (ReplayFast.packedGroup 6 0x4c647b18f7d191a490e1bf9242998b33541898cc524761cec069873d1e2a450439a86bb0d8e1b1436187170e323dec5ea873d0e7e44ec6224cc58e6a1cec91d80d30626335478a873d197a04ec09f914112ea26d435d86c70d8a1b0c38b8719198a42245528c450e7e2c8c7f7821f1f4a36147638acd02a20bec88688a31e1e3cd46a092a1147a43f48ef8a91207625fc6c390e30e7a3f145298a4514b64a5454c919b2292423468490bf1b16455458790c3155a39344c5862723ee3cec6e58e27223a1cf45878dcb1c4e3f14529893b21fa477c5488e4d0c4e28f41d883b71172450c8f88509162a3e6449592b7164e43648f78f4b17f636f288ecfab223a2cdc5938b15224247c46dc8bc31171311639e862725aa111c7b18343076e3e8c8308571188a3f0c6e78c771ef2323479386f91c492f0e21d916e9b7b36f45e14cc58e6a1cec91d86c50d861b1c35d80d30626335478a8fe50c4e458c7d5873d197a45047f7913b25aa3d8c1a18cc5188a3234237928699ab1cec91d83130e6233542a591e099ab1cd4398873b07623354313923b06261cf431b8dfd1f6a2f5439f873d0e621aec361931925aa418c3d48e649f6b1cec398873d0e6a43f41cb8fb5219a1c446284fb58e7a1cd46fe873b0e6218dc1d88cd524760c4c39f821f1d8e13dc678916f06a610ec2208fb498a31cf41d88cd50c4e191c367854b25aa3f0c9748c89068641842b8840b0822379c7bc928718a21be437e8c7f1f5a424a7dad0f11f6948ee399873b24761cd487e8e850e6a1cec87e923b0c66189c73590310a860c4c107929126463d2439c5291a5221b542938711257e0bc47b48d851f9a458c30c83b7048a073c7d28db31b9a38cc7e2844717fe472c9648d5118ba30446688482a5232c8c7358d6d0e6a393439d8627206248ec71f8b43136a0c4c51e88a31e1e262c6838d0925220bc47b48fcd07622b3455281cf117225d46e68f35127640ec5e08fc512fe4a845888d8712564adc85f8a4523de33ac7ae8e23232e455493390c515722aec88c8fdb1e6e18247238e1d19c54a464da8a3d0e6a39344518f0f1316341c6848e6b1ada2d0c1898a8f207641dc5e092a1217e362c5668aa52522361c4ba897e9d0b1cfc36a85270e224914973921ca57f1c4429386d521fa18cc31385430e720e142d892bf24a633449228bff1a3a36cc9278f9508663a12674c0c9029a3bdc8064e6ba4761cf439d8fc50e6940c6818873f1cd61cd4398873b07623354313923b06261c4467482f1244a45149088ecb210a1cc431e854306863dc41aa86b9208a44c2674cce90e7140c673587310e7648ec18985430c4e0ec47b4900d0e713da617892251f9939ae39a873b24763f1439e5291947a1ce45478dfd1c96438c5889266a47748ec39950bb829a42ec097523b862648ec9488e6b1ed24bcc0398071225248646c280cd024641e27b4d23b1cd60bc47b4873f0e761c6438b862706261cc46cd85c5228a4c1436b90b921e211046d0903123a6178c9578ece9cd73da439f92910e761f5c31383130e6a1cf43678647219a2f8496a8d791f564c648eb8c8d08ba11847354f69a5220c4c91d9323044608948f687310e76189c39a820f0e7a366c2e185bf2172450a948d23b0e761c6438b8acd14a61cdc5a189b506261cd451e88a31e1e262c7268d071a124a4487e8f690e7e453c93d8dad0e6a0c4c4da873b0fae48ec9488f690e7e453c93d8a3d1316228c7878e4d1a0e342438c87170c4e2b345298737168603240a68f151f4a3bdc773914100e625d48bc8f3521fe35049008aa512564a8445c8d03217e47944bf8d87148a425c52d8dab252a3d4c62d4dada0764b9c96f8cd120ee22e46a092a1217e47945528dad03a2073c68c8f15228225d44bf8d87148a425c52d8c0b1b564a5461a8c5a9b5b1cfc22386d70e220bc41899145202e39bc10e912319463e92605d0fd25ce334439f84470dae1c441db8ef71b66493c71992ff20624a5c9924ca39c66328a6d5c73f240636ac6058dad1ea22a4293dd2df0e61453e7b4873f0e6a1cec87e918e9f0b1cfc388850f227238542228f629ed348ec94882f1136a28f44c588a31e1e1cd47268d071a121cec3eb8627159a294c39b8b43062635b41078fcd1b0a2a944ba90ff03a2073c17d82ff1e6a480468c8d410e6222e478a92a1228204fc09d90bf23ca44348cb8dcd207625fc6c38a4514b64a5490191551ed228f452291e5240625d455290fd1c9a189c5a188a321123e14591914f15223e3455c8fdb24f64a3a7b4cb1125ee431495b8b2323de091492a92c92456075455c514f870a1c047ce914f21f610dc6934dcd9b9a34f2948c73b0e6a1cf4948873f21fa463a948cb0f0e7a26d451e898b11463c3c39a8e4d1a0e342439d87d7159a294c39b8b43062625d479a8d41254242fc87e91df1522362c81d908912fe3e146c38b23148a438c52d9155218a2a9464592f715322ccc59a901b25224a525e6c73b0e62301c8788d9aa31f42247c251df8b62477a91dc73b0c4e2b345a189b506261cd451e88a31e1e1ce454783851ef648ec49d903b20ee3c64684918f136a28f44518f0f247640ec83b8f191a1224ec5e6873b1ef62c4439a8739070a1f5c7b48a8f0e321c5c3138acd14a61cdc5a18313041e0c0c2d891b712ea3b8468f897f2012) (ReplayFast.packedGroup 6 0x1cd466a811111463c3c4ba8f351a824a845488a3d211a342485f8d8b154a1ce48a58b43253a1c6c566873d1ada083c1788b110a96189c5e28a3d2232499c63c90e2978b2f149338c7921c545a639e820f05e2045408b91691c59339e39a8cd5022239344c58975147a034401f8c791eaa339a6dad11917893d5649588a31a164adc88b8f54a5f31cf410782f100e6448c8b4cd1722d205ac97c4bc5a49636e45e2834519d9412639e820f05e2045c8248e2d1a3200fc6da904319db1cf46768ddf0da249bc964529d8e6a335466b811121fa2a444da8a3d11463c3c4ba908d1a123cd46a092a1217e362c8a58b430e72423c38d8fc5231e294c63c8a4521c6296c8aa8acd253a2c3c6d88fc70876134c70484f909de1bf437c8667217a3c9c94a848926363e326d8c2f1147a228c7878cd512ea4234684873502223cd46a092a1217e362c63c90e322aa1b3c2a58627131604548478db1191e0d0c1db84611f46345c8228c8d224e3e9a6d8cacd0e6a42244958fc514a61c6c87e854b0c4e393445191431be243c46d88e191b360d1445c8db91a1637ec7c6529d947a291452d90e316461cfc55292f7218a2ccc59a901b191609c494e4d018e6a335408890fd0a96189c51e88a31e1e25d48468d091e6a350495090bf1b1639344c587311a0240cc60384f707621c6c31b8d8714a63f1c8c58f91148a438c8318db91bae296c8aa892b252a42d454c91ef233649547a390c1196a37c46658dea9be342246f852f9848a4b228e7d1cf1559335e66b873aa297452c3995049839e41228a5d14b19aa045408b8e6102221e1439c8735211e034c97c82150536420c7c78f8b245e1cfc8b282bd088e4b7c97387310e7643f42a5871f19a238dc39d8e610d9e2efa71bce370d6e3d3c92091d31d7a376c8734e3782221cfc96f87310e7643f43138215022a045c73086c325ce334439f84472482474c75e8ddb022a045c6439123191e00fc64490431a7638dc2b752f9a5f21cea873ce330e62321c891803f21ce36d47fe912524ca04fc0748cd91aa608146d24ddb839e3d6a97cc73d0e6a33548a5811721fa4be410f8ddb0e7e323c8669142a5f3452c66a8111022a045c730873d25f21cd487e87390d9e2efe3139089177e323c01f80732086381a5dfcd17190e32545df907d22854be639a90fd19aa423c398839709ee3b3c94b854b217242246f38df19be23b5283ecd731c29420e14d820d2105452e8a5873a99af1c6c3a050b591461cc445b90a71a1541968cd9155229232d459192cb256a41927edc8a3155a44847ed924b1e0642d266accd519ae1d0290ac8a3242a41f497c502d876240b477b4cc399861cc2940d0b92285335666a871f0e7538ee39c8e3b2501335639d871b19a932f66a1873aa6073cc49814e839d061cfa66ac73319aa0c4c65e92f300e648ec662821501a635e46c29213024641e26bcc7350e760c4c91d80d3197a35e4662854b0c4e1aec7d586c319aa4bcc0388073042a3c548a087391ef63d4472487371ffe1cfc929821525e601cc038873901a6152c72487371ffe1cfc2d88f151cb20e1414d91410c4e48fc92790fd1cee33bc6498e6f17e647b27ffc29b01a634b47ff8bf9210132f639d8cc50a9648ec10a8cd50c4e034c18987350d761b0c65e919f1b060bc40e785c5261643f460589b5147a228c787923b19aa25d48468d090e6a3cd46a092a1217e034c1898f150e7633142a58cbd042a467c178892b1a0625fc6c38a4519d633fc8f088b92616360c2e281cf03a22a945668d8516221af4726898b053604ec09f8d6d1b9a371c5e38f6f05f60bfc49d92b723fe1cdc5288dd1221a47bc319920318b23f848aa8a9b24e243148cd8aad1e2245247808b1721ba33d2605c73f1926448c7d28c0b2482111c97085e522b5324e64990cb1ae638547904cf599ea40947a6916aa33f48ec36186c70d761cec2a580d30626335478a86270e6a1ce41c28e59233e1cd491d80d30626335478a873b0e7239641c286bb0a96450431390fd0b62469c97492530e223474927912d1f4e31a464683451f754ba64da8a3d11463c3c91d8975211a342439a8f351a824a8485f8a8f1b164ba481d897f1b0e438c39d8313198a152c39c8aa51e5a32f45888e4b1fd2430c2d886271ada291449d8b231e6e365c51e88a31e1e423468487351e6a350495090bf1b1640ec4bf8d8721c63cb47f490c316463cdc5228e4d13160c4c1d88acd117245248fb8b3b1c4e408c58a9121155a2a6461392b723dd365e4958d97164635b44da8acd23c24c9c8a488b914a647dc52d8b3b23f22a6484a4d979b2e1cda8cfc73f21fa16c48d38c0b25ce1c4468e8fab249e46742198fa719194ba639a923b01a60c4c66a8f150e761ce472c83850d7a1aec662854b0c4e3f948b18fab25d21ce4999919ea5d31cfc87e85b124a61c4468e921d25c248fc2f292e8997b48ec35e86c30d8e1aec39d8cc50a960854069831319aa3c548a086270e6a32f46c182f103a2073c98590fd1f0a1af4361854b01a60c4c78a91410c4e1cd47f28dcd1a7a458c8bf873f19263df422490cd1912490c8744f85a1123e147e28737211243f49858d850536189c06990810322398472f80ad0892094c1218fef04763e946b98e3322b635f470a8483071e0d1c76a91811d113e1639f8c0b1f0a))) (q (q (ReplayFast.packedGroup 6 0x314c66a8d0702222faa683c73b136a28f44c588a31e1e1cd47268d071a12335466b8e7912ea3cd46a092a1217e04543c291531f3a0d148b08edf1c960e143158f9721fa33e48ef854b0e6222e45888d01148a33ac67f871b184e364c90192531e56334449592ff1a1647bc5e28c891b6633b45478a99227e430c9088cd71c9626d439a88a31e1e335473c89751e6a3504950862b070a3e747cb88b90a96340451e8a4519d6262c7268d071a1242fc67f8edf22c2309c9018f2b068a33e45888ced151e2a6489f90c321fa364c9298cd1178a36cc4958d0b23de1b5c38d871723be16c408a878522a64a745a191d90e321b348308617159a48ac92a8f8b14a548469088a5324aa3d1c56690f7168639848ba8d391ae6458c6164d398e6a335c1c2862b01a645d469c8d7322823e1a7c5c52717fd41868d5906109d2109471d4ced99aa335c39a8e7921fa364c7ce854b24a633445e28db3191238ac7988e4d136a458431583851f2e22e44c58975114624ac68591ef0e624bfc7258f0f1e6a35049508d01147a29146758d071a1242fc67f8edf184e480c79586d70e22111c847871b068a33e458891df022a1e148a982f119da487429391d314a6495454d913f21862b345528aad21ee2d0c0698e61042a0a6c7c5922f1bc23e3c15e90e71fad33b61788cd10e62335408a8785068a325c39a8cd7070a18ac1078ced22d24be464780d1007e41046448db31ffa34e466c90351c5604fc103820520964c0a6c9c8a319ae26d44c587351c9a3e748b08cd51cf225d431583851f2e22e451e8d01148a309c38d8f0f1e6a35049508ceb1a0e342485f8cff068a33e458891df022a1e148a98e4b0e7e2c8c6b6929d1686364c39a8cd723be335473c878522a6045439f929d168635b459189b511463c3c4ba8f351a824a8431583851f3a3e5c45c8d01147a2914675898b1c9a341c68490bf19fe0d1467c8b110e62392c5e38aa5159a452c9338e231eaa47ba6c9ca8f18c63cac54c913f21863cdc7848d651e16387c59d91f721822a945564c27947a309c8f7892b1a153e7639d8cd70b621cd487e8e4b136a0e143158cd5211e39e48a991df0a961c5c3c281151f3a2a946c988b92526111c38892530e363e9c668892b247e1cd487e8cd72526494c66a908f0e223e9c36b844723be39e42a58f9d0e2e16c431582f11f3e3354847873525261c447d38cd70e36494c7258aa5136a228c7878e7912ea3cd46a092a10a96477c6c988b91a0228f45228ceb131639346838d09217e33fc79487311f3a2c4408a878522a616c487e929d22d22f1c5a18c8f19ce3d54782920323de2b346938dd7218a48ac6f28dc29f3f3e7c7b586551b6636549068c8f068618d47168e0102d64bf496491010bca3b327cfd08f0e223e9c36b844721fa3e7c9208e83258a32348808f050bca4b8a91fca8f247e3e549608f0509f213bc1a183b7248a4ae423c8acd265631bc71d8b430d36034c730829b245e1b0c71e529399ae392c66a8735154a26d44518f0f1cf225d479a8d412542152c8ef8d01147a2914675898b1c9a341c68490bf19fe423c7ce8b11022a1e148a9873f164635b494e8b4325261cfc4da873511463c3c66a8cd71cf225d479a8d412542152c8ef8d931172340451e8a4519d6262c7268d071a1242fc67f8731154a423c7ce91531c962f1c7aa91ef1c46452c3c281150e7e4a745a18d6d16462c445669266a5272a3c631871b159a499a7aad2b7019201047aa4d938a96364a7cbc3b11f2d340663c8cd4a53b3984841514b8e361cea7cec3850c561c047b28f9d23e52fae5f5873aa3bf152c87e91de99af335c66a8785238a1d0266bcc530e661cec54889b5147a228c7878cd519ae25d48468d090e6a044479a8d41254242fc6c5914b1686423c87e8aa5253a1cf45888d010e7e2c8497387110e363e9c9498c1522262b34782924514a64c1c81d92eea5273354847873519ae0444680873f0e223e9c8a590fd25ce1c6c66884470dae1ce45488b43136a4a7439e82f1154a152c51e88a31e1e25d48468d091e6a350495090bf1b16045c6eb8acd2526323c1db8fa31c5a44a4646816b23113c166688db31e0a3222949c73f1b66300c63c8a53148a438c52d9292978b0edc7d14d0199ae1ce4548914b168626d4680929d0e7a0bc4552873519aa04442a58627147a228c7878975211a342479a8d41254242fc6c58e4d1316045408b908f178e2b3438d8bc519363f1c7fb84d323fe38cc27b88b9195e4bbc87192f70e224be48b48cb32092034401f8ce70732470454c8e71032a2ab48cd8a531eaa299c8a491ef21a9412639c8a9122962d0c4da8cd71a024a745888cd50e6a2b3451e88a31e1e25d48468d0902223cd46a092a1217e362c8aa90c5022e0454552871b25f24c0445c854b0c4e39344c590492232445c7f491491bd624ac63c91211a1629148e752f79c661cf46b6820f05e22c44088908f16463fbc97b926714a62ae488c93211972412401d81a1033a06946c78bd1013a4404389912719523a5c0e98ccf1f952f1666b89b50e6a335408888a31e1e25d479a8d4125422a4451e908d1a1242fc6c58aa50e72452c5a18d01253a1c6c566873d041e2f1c1788b110a96189c5e28b23260222e46da91691e52339c8628a99155a31e489090e31fce37aa5e2ccd7136a) (ReplayFast.packedGroup 6 0x38440698d25261e44940b491411c5a44b464790391aaa3222674ccd50e664bcc39a89b512ea228c4958d0312fe361c39f873d1ada2c445478f0f1e6a35049508f1322ce362c39c8e4b16462b345529266a6171ce43128cd50e7e083c6b68a8f136a228c78789751e6a1cd46a092a11256340c789897f1b0e459c6c5898b0e66392c7268b2318a64c2c674916f154a24ec45c8f29256e47bc5238c631fd2430c79b8e211b322a6455690c09b8b1ce439a8c330e02335439f873d041e3dfc3998c53055237145888e0919ae4bcc4da8975114624ac681897f1b0e3c3c79a8d412542262c36e8d6f070a3914709873b0c4a15543198fdf211e045c08a8f97168638440698d25261e35cc75f8d2706a23ef475b8ec3206a177c7b64f978e722a3c70489b511463c3c4ba8f350e6a335c66a873325e63504950892b1a063c4c4bf8d8722ce362c4c587010e7a1cfc1078f7f18a60aa46e28e451c4e35bc55287391c961cfc39e8d6d16222c8c56692669fbf18cc39c862519aa1cfc1078d6d151e26d44518f0f12ea3cd46818f1322ce362c72587351c9a0e145918c53261633a47ef8aa51276402c70d8f291e0e49fc45c91ef148e318c7cb8fe91532430c5568f37218135566df8d549c4f26d439a8e4d12ea2a3c39c88a318c6291c864ccad219247ba860d0c123ee2cec7138f0d2046387c58a8b431b1238447a24c33951e38244da88a31e1e25d479a87350e72335c66a873325e63504950892b1a063c4c4bf8d8722ce362c4c586dd1c9635bc726838516461cfc619908f1be6134c21d8fc7257a44bc62b8ed71c6613dc39e8b11228240fc62a9041117235b48928e2d256e034c2318c9523de2d0c2408a4706ae318c64490fd159e32da6f9c7350e720e146f98cd51c1230cc08a8117151e26d44518f0f12ea3cd439a873919ae1ccc9798d41254224ac6818f1312fe361c8b38d8b131635bc72683850e7e314c10782a90e76189482d8c6b1a524b9470c8e1b1172342c8f78a4718c62a9490f92831685487e39c873f1ada392c5918acd24ce487c5884df38e7a37cc844873b0c4a43f42aa8d951a52357466890c6a507034c9414c338e72382466b8cd50e664bcc39a8fa51c660534619843b252e125c6c0873d0e721cd43998e0919ae3e94719814d186610ec66a92f3252e125c6c08b11136a25d4451892b1a0625fc6c38a8f1e1e3cd46a092a11c9a24ec783898b1fee49fc8f78a4718c63c4c8b38d8b1ade0e14552913f1686034c91c90fb0d8e315466e513f8e721cfc6b68e4b16462b349334d818dba37cc6c04c339c121ccc39c8cd71f4a053471987350dba0e146198e090e661ce466b8fa5029a24ec4da8cd525e635bc39d8cd50e7e083c6b6892b11463c1c5478f0f12ea3cd439a8d412542340c789897f1b0e459c6c5898b0e661ce47258e4d070a2c8c62986250aaa18cc63590db1a5238646668dd724fe47bc5238c631f2e2a6489f8aa5155a32845a18e1101a633947dc4c338e7a37cc844873b0c4a43f46ca8d2919a230ca672d2392069328639c8e4b159a32827cbc8a3252a3e5c7104e098e3e1cea66bd1630e7615548954ec38bb217747614cd58e821c6c39d4f9da16e4c5a683c35319e13f6688b8fd8a1eb47bc45c90f49c23061c7084c4780e6311a6e3c73d0552371a652c73714a23292629cc530e66341c39b85431f3a335466b81110e6a423c36e843b1f8e13e42778e090a4e1c4465983950e76189c31992451af63c146d985bf19ca1a3479f85630d421c5c6d14e0999aa423c39a8d0719ae04447ce8fc71c122c4439e84f711721cdc8198d6f0a86134c51e8a51136a228c78789751e6a350495091e51c7e42346848f230f0a1cfc107873b159a43f49228d01148a3744955920316860a6c0698fdb0e7643f439b8fc70dba11e42398d55191210cc3618e2a9fb724ec7ed8385266644943619141223d3f6e5918f9d183230548898c9b1a0e1cdc71f8a51136a28f44518f0f19aa335c4ba908d1a123c8c39a81111e6a350495091e5232e262c3c28a9122aa2a6455290c523363f6c79b9149162a4ad481292d89c1313bc27c843b0e6e1b742a184d31c121b3c37e86f91ab6346c6ff84690cca3c9a88fd12d223e33ba60dc43f0e221a5436a864720993e767ce8732a66b1cfc5918d6d1e6e47dc55293349f3b3e7468387370a8638fc52889b5147a228c7878cd519ae25d48468d091e461cd40888f351a824a843c28c1b1a6639e46f68c790e762b346b78d7b0d762d0c9554e799a0e1cdc60d8d331f3a2c442a18e791c7e29444da8a3d11463c3c66a8cd712ea42346848f230e6a044479a8d41254247948cb87850e722a44178917322aa1cec5668d6f0c4e35ec862873f164631e46b6820f1b6a3cdc6e88aa521f32a645568fe9218243e260dcd070e6e150c66a8735211e306c1bf838f258e18ac2fd8d11083e107439d912b0e2e1c647e083c7230632146cf52c7982636e47ce8e791a0e1cdc71f8a51136a28f44518f0f19aa335c4ba908d1a123c8c39a81111e6a350495091e5232e2a448b9915516221e148478d6f159a431463c8fa71ba21c4454c873f1646466c5528d6d1e6e45249634f9d8e6a341c39b8fc50e7539e639d8d070e6e1cd47e2873ca1670dfc8594f979f2e22e291bc4ef246d335e6b7874097d744648904d078e66)) (q (ReplayFast.packedGroup 6 0x3c246b28f0b1e5a3a448688beb201d3dd67ba8736a55b37dc67e92ac9d232cf47484f2d96763a42675ca4719d53c265a18f08a32f465c7965221a4423cb26c5cd8b1e593ca68cb8f289c8348847944f2ba4423caa77dcefb1c814b6e96d9090a52b4a5454d4e9b9efe19b474d51f5a3ea3b5282ad0550e6137c69668df0a21f443c9045075a0ea445a5f2cbe50e813f263ce8fc8a43348643a05179a2f21d0298fd31f0e8130ce1888c32a16742cc39a518ba3161cc27f0cd6f1fc1321e39e8d6b05523cbc6434fe19fc2457466a873f18a61ccc82990710e6a39344518f0f19aa3f844958d03238e457439f8c530e6625d463c8dc50e7a083c99c873b25e2262c87e871f14a226d49138f071fc2335463c90710e6a39344518f0f1256340c8e38c530e7e457439992f114a2489c39d871f136a41dc7c08975211a3c6c8b38ca50e7a083c6e293391316045c15491cd1e6205cc17892c904ce3cbc6e38fd9154a35b45888b23209e2b345a192670876134c8d05267a496499c9448e75152243245e54f0792763c1c7ba88b9255245548f790baa2ab2c8c39f90710e7a35b45888c5319aa45746e28733041e05cc17882a91e5e3f8408b8fef159a228c787892b1a06471c63c90771f0225d48468f1b22ce4bc46529155218a3cdc49d8f07136a294499c898b194e3f6455292a923de2f2c6718b4301a64a0c7fe92dd242e4b9468b8a9121f1338e39f873d1ada2c44591926719c62ae455d91191c8e3f72829d2f10e6d3dd62aa86331eea13dc8294e478c12391a85dcbcb1ce93f868ae8dc50e7e41c439e8cd518a60bc47e68fe11c121cca7f0c73322ba371439f90710e7a33541078d850e260bc47e690ff0e761cdc2aa86330dba3f84991873511463c3c38f89b5039e07447f790bb20763f5483b8c7b25423ce4528893b1c9a2b3417f898b154a35b4629817316222c8c5e38ca7055244f49648d19254a25d493892d31e5e08f44bf93212506361c5a1892b194a489c9338f0720fe39d2838c73312563714629873f19aa4574838873725e235ac98581d11eae3b1c8768d191a2e481487f873b0e6a1c7c7f78aa5136a433c4518ff9029a40ec4ba897f1b0e393c5298f0f1faa3c8c83b8c7b2542489c84b893b131643f49668e4d18662d0c5668f071a86361439d871f1fde48e466a87950e7e314c39b8975136a39345668e4f1646392c65683850e02076445c90fb25523cc48f78eb124e6090c78f8b331b82499a6a1ca91213245546a18f8d1532492c65c906508763ba47a04d438e7649cc6a190f4a6171cfc66a915d1b8a41c439b8c5325e235ac39d87350e3e3fbc4da90ed219e228c7fc814d207625d44bf8d871c9e294c7878fd51e4641dc63d92a1244e425c49d898b18662d0c985915d19aa1cfc6e28c5320e21cdc97887351ad61cec38f8fef136a43b486788a31ff240ec4ba897f1b0e393c5298f0f1faa3c8c83b8c7b2542489c84b898b1c9a24ac8ae8cd50e7e371462990710e6e4bc47e682f1161e2a945299227029a24ec6198b43159a2c8c4518f071916053449d88a31e0e457466a873f1b8a314c838873725e23f341788b0f05d605440a38c331686329c5668a53195a07840f281df11723a9c954808300fe47bc7558c372405322e548909922aa43146458a9924e647bc93f8bfb1792451a985cd191eae321c495873f19aa48147e682f1161e2a9452992270e761c7c4ba89b51c9a2b3459188a31e0e4c2c6c2873b0e3e3fbc91c8cd50e7e3f341788b0f1ece25d44da8e4d159a314c6568385117243ec9548f3123de3ac46109202a6172a4484c9155218a322c54c927323de49fc5fd91469dd345bc45c5147a212451a838c73b1f8a1cd276aced5191232341c790709ff33fbc7d252039646291c5e5920322aa499c8628e4b1ff23ba2704c73d02e60bc41548f2f1ad6345a952c13b254937161898cd4a2bb1ccc8ae87390e6a0e146e28e4b154a314c70487371c9e294c5478cd516461cfc4518f0f261626d46198b430e762b3465686250b6222e490a87390e7616c43128acd18a61cfc66a8e090e6e37149858c33168635ac4da87351c962a945298a8f1646228c78780c9029a3b9c4ba8f35211a464c9858cd51b8a053477380c90e721cec2d8862518a6382439b8d6b0e6a0e1439f87012462375482b8e9f1ea24b8408a8e2d1c1a351c99451938e7a2c446b691931a7e351c6438d4126524a847068f1b24b24b846c5902d2076499c9779098a42b24ec81d90771bfa1cf45888d6d041e25d44bf90091e264a847918d8b24ce42649778d8725e648547a492991a5a47b48d38f031c1a2fe488bcc53119a445c9688e1900f6326c68a530b8e3e1cea6e2c31319a94ae619f8349257130ce10f8e10a4631ce438085b92461382666a83131c11355e4ba88a31256340c4bf8733242a1cd287ccb230e7e1cf46b68b1111463c3c79a903b20124a8478991671b163ca48628f3719aa083c6298fd91ad648d4528928923de2f2c87c4f519dee3c548a086250e6a0e1487d8f512356355a827c2991a4a413a704c7391c1216c439d4e099c1226d44518f0f12ea3cd439a873919ae335439992f31a824a844958d0312fe361c4c586dd1ade0e1439f8c5318663dfc380873d1622083c6e2843b1fee1cec87e85551fb24c2c713908f022e04547e38ce91686) (ReplayFast.packedGroup 6 0x3b2e293933919823b2c6215017839e405a881cb1124a22fac88191209f631cc42058fb099bf457c66f4f2b9c963caa823c7391a52349c8234d1f9ade1d0418987391c962a943998c531bfa1cf4154873b1a3e1cc46b7874121a238446b588a31e1e24ac68190771172482436b8a8f136a343c8478111022a045c9778e2d13163f5463d91291a8e25d464a8169088e393438890fd25424b947d38cd122ce308c7768f7f0dfe3c947508f3126224adc3a0873d18a635ac08b91291c5a05a41548ea1136a228c6818f0f20ee044463d92a124121c4464a897513164bbc39c8e4b1622393c5478fd904ce2b3468590c523de33ac9168fe9229249448908aad24ea49f4529912b1f16413295bd2b7076e36546d98d3aa56f1c6487e8e4d192a1ce42d892b700823b248d892e09d93482438884470dae1ce41c28ec9243a3b3434e833f20c14ade39c8e4b1622314c7278a8f256e47bc675922d1fd2430c7594eed9ade1d043998c531a3e1cc48688d6b1a1e38b464a873b21fa334490487111bfa1cf40b48115022e351c89482a90dae3bb463583b71b2a36cc90e8be724163f8a635ceed1a3e1cc46b787410e724344708873b0b62343c3998c531ad638b408890fd211e48243888fa7070a31ac5478e4b154a228c78789b51256340c7ea92ef20ee31ec9509167184637f439e816925ca39344ba8115022e351c894898b05522c4472788b9261a482438884470e7a314c0b48c950e7216c436b82d917ee3a8497092d71d9a3834319921d1dea39ea986d30d1fc64a9c6d08d0b22b247bc675922d1fd2430c75953138e22111c8478e3325fe4c4a7c5c6551b293ace566900d2292294c928927d24ed3bb639c83850e7616c468f87311ade1d048688e1118d62a3c7258aa511463c3c4da892b1a06343c0888fd525de41dc63d92a122ce308c3998c531ad638b464a90fd19a239346fe873d02d225d408b91291316423c1548b111c9e22e490486d71dda2b3416c90c51d663f647988d0b1dae4c448f78fc319d648b47f4914924a24484556927524fa294c3198f8a9a1f1cec39c85b11c962a943998c531bfa1cf41548b111a3e1cc46b7874121a238446b58e4f11463c3c4958d0320ee22e454789b52412343c75c8fa51dce458c66b91232252351c99592e1159a294c0b48e0d0c6a25d478990091e464a8461190c520b23dfc37f86fb1b1a39bc99891bf17ee39ec020807b1276233477c8cf324fa426485350599bfa2c4468f87310e663ae47d28acd151e1ce47258aa519ae294c62990d11c9e26d44518f0f1256340c83b8d6f0e82343c89189751e263c8c61190c520124a84708873b0b62458c9708e0d1dce351c45c838520b231ac86d8ccd20ea33ec6ab90991fd245249289121155a49d493e8ef90ad224ec7d480c91e29429e93a90a69d731cec39c85b10e66314c6fe873d0552347c3988d6f0e82384490486d7070a38cc0a684470e2243f438c915b071e3ae47bf86ff0df63a746b98d8d25ce334489b8f6b0caa3a846ca8e5526563b6275cc7391a3e1cc490484470e22456c1c2873b0b62384475c85db25c2494c61e4d8d9efe1cf46c6820f048a3a8274ec38f0e321ce42d886d71d7e17dc2fa85df1db2118422e8db322b23b42687c73b0e7216c43998c531bfa1cf41548d1f0e6235bc3a08e1124121b5c1c280cd043a3fc40568f152282343c22487390b62482436b838518a638cc0a6871121fa1c648ad838f1d3a3dfc37f86fb1e4a3f445f78d7325ce395475f8cd120753a7622492090e22456c1c786d70e720e1475c905b0bbe3a741238ecd25ce334497f4d0f9dee3ea48d592e10ad2343c8ed8dd30bae17647e88d5917dd40ee2fa8ed8987b052c7198739070a31ac1db9209076a36cc2238d9519a2493c7f092ff187a323293cd1d124f1429e7f48aad2292429a923c68f248d43466b7874106261cec39c85b121a2423c81d92090e6e1cec38c84470aaa1ce431286d7070a435c388852725ea35ec6d98de51de61c5c82685f51eee31f42778e3aa1a340ec90487370e76155439c87330dae435c66b87110a4e4bd47d28ef31c663e8424a8d1ca31b4634868503b8e6e1ce46b787410e66347c3988cd725e5429e8909250a0d7294483552518e7a2c449284e118c4a1cea7f0c43317cd4946928929f1e1235947858f2d1d2235b4590900e9a3f32b439c4d8d8e02363468f50e59a5e3fba848d15f19be2ab28cbd1e5203a45f48cb8beb218a2a4479b8e4b21212fae93a922123362faa65accb521c9445e5489274a4131cec38d920899ab3f0c646843b099d482662992090e7e335488b8fe1043e38443995221954a48827f0c73b11463c3c7f08731214e22dc81d907712563bec67d8c5324121cfc66a915d222e393c78c8b23159a32b454887351c9a40cc38f8a53136a4a8478d9259246a1cc41cb8ecf081e0ec427b8e6d0e32301c73490fd0c6e42246f88bcd17b2379c7e18d711ac210ec21b933f1d52389437c90faa46b1cf45888d6d041e25d46ab8aa5267242646c5898b218a48d479b91ef1e1249f46b292751e16466c86f4beba18a3cdc5f5515d8e723f8465687309dab48b476a4e93a18a3a4a872cf3b21c9445e1898cd4a1bf437c79652098e6e3f848194ed59e6e42467f48beb9e1245246b291f721a33cb47854e93955a30248a491f71d26)))) (q (q (q (ReplayFast.packedGroup 6 0x49048f1c3150e3e1c6c3a091e305e2085408881cf03a23b8485b90eb023a1ccc7f88ff2a6134c2466f5241a482294439b8e3f147a39344c58cf70e761c7c4da8d091e461b0c38c87170a8235a43a0831515221ce4588873d159a404c5528d4f1fde1ccc09e80d31c6244944ba8fc7180236e46a08c23254243148b98fe922924cd493a8c792039353e39b86330a821c446a78d350e62423c0348eef0e65490639e8d690e82085439c82f1062a1cec38f86bd0d8e1b0c92091271d8e1c440e881150e7e4a7439952418e721cf46d792410e821ce439e91bb1eb61cf439c91bb0e824b7c39880690e6646148b48e309eb7439439990830322063c71752418e7e490496f8ebd0e6201a47ad8cb10e6640bc8994ee5997a22e27adc741042a038406f82911a2e3d6c7724cb1a5be1cc426a838f1f4e32c477e51bb8e82038406f8d1723763b926b4c71b0e7534d67d38737088e1b7c2938d35209a35a435092371ab539760498e5ca3d31cec0348cab23d21cc2965d2cb22424acc92a4ed19da232d41888faf0e7532d665a8faf0e7532d63998cb519e20bc46298ed10e6a472c90491e125be1cc439d9317227243f49738cd102e6085414c8ea1030e1b5c22387111ad638248a88fa70e363b947f18da1243a3b346ca92b8a62f3b446298cb519e2472c39d821505e243b498b8f9d1d4607446e451cb8e6a1cec904873719e232d438891b521fa48242938c5302e63b4414c8db323963ccc3359089187147868f087329b071cdc10a82f11b064c142e291b317e147866298cb51da20444678821524121c448f0873b1a92061c84186d71ad635bc7048d170c8e38e26b7ced1042a0bc46e44d499da2314c65a873b19e2044410a817305e23524768873b022233c410a8d6e9a934b2490487370dbe149c8da871118a605cc76882990aaa35245f8843d0d4e46cc3468651267147860888cf10e621cec768871b0a964782678c73d19e21cec39a8c531da2479c89c8c330e6544e684492090dae1c6422387170c8e43f438892e71d8a44e46ca914319a21a3c6e792b921d23f0c1bf838f098a3b042778d6699e33b449048cf1088e044439d873521fa1c4439e8cb50c8e1c6c38b8bd50e321b5c84492e71d8a36548a18cd11b9e1ccc95c80d321d245041bf8c4899e31cec39e87350e2e33c2966d08f1f4d479e39991e70e761cd4966873ca3cf1cd439d873d0a9643f439b871723cd35be39b85552412191c76886d5196a33043198527236a35bc5ea8ecb1b4243c28a0d14109ce3c5265accb51f5e1cea65accb50e6a1ce41c28ed12412314c18892e101ba1c4481093151c22111c39e87010e6638d46198647200244e427384e5092645da810d2e1196a1cd4399873b24121cdc39c90210c6616c47688c53188e149c0a680dd0622335c2aa86d50e3e3adc7f28ee71a62306c7168d2518621cf2970c7330e7232d49708e1118a63b440c392090dae0c4439a838501a635ac619873b0b621c44973871f21fa1c6466891750e6a1cec9738e9f265545d639e9175186235cc82d8e2d1d7e4bec6e986ff0df617d42fb8ed91c663bdc7d28bf50bae3b4439e821501a6314c14f83111a5e45fc891813708922fa48a08e9923563b32995c73b0e722fd431a85b126560e1490487010c8e375490792d70bf217648d5924721a5483e90486d70e720e1490752e18e661ce439b8cd72412149c36b8ed106221cd462980d30e7618942d8923d0e3e15548da86330d8e1b0c9708dbf06a235ec1da90390e22111c81091cb18e232347f08c5d1912120c64a8e3318c932d63988cad0e7142468f7909098633b446188c52a0033b4411582290622314c6239000a55b4ab482f4ed19da21cd25fac6250b624b82870d0e117e94ad68a492b51969445e7f4919b1c96445a768ced10e3e1cea60dc73924121c0460d8d5ea41f191c39c8701241e34a271ccc53055248240568ff11c724aea768ced11a3e1cca768ced10e7643f48c792089da33b4464387329a3f1cec87e92091b66194c66886551b2a4ae46298faf1a3e330c8da86470e7a0bc40b98c8f0ca23dac22386d70e220aa48e48e0925923b8c3908dc925da423c08b8e2d1f4e351c7f18ecc990f1cec9048faf1a3e1cf41788c5302e6111c36b90fd0e22330c1548f2f1e661cdc7048d6b1dc649049738cd1190e045c71691291a8e3f8a643c7210e7a05cc17882a91e5e405c6438d3d19453cce39e84470dae1c446018f3320993b4638d873aa36b1cdc31991b4a59b43f496690892412191c22386d71f5e1c4439b923d0a4e0c4c826835106ae3b443498f5f0cc619943348fc306fe2f8487d91d51dad321e7738c869bc743b48034cc38e621cec9048faf1a3e314c3998cc302e60aa46f1871b0fae43fc7718fb0a1ff43fc65e4ee385e2083c8e182451dc53ec639883970c6e43f4904871107621b5c60384f71f6237a49738db3249e344c66a4de38e761c5c6784cc38e761cf438b8cf0a3cf48243888731072e149c8f38c1b076218dc66186d50c8e378c7e791f518ea4152678d2090c8e1cc41cb863721fa1c4438c83b119e23b3c7d8852519b6472a82ac44520aa4132683cd070e6133c63988cf106a6450a868cf3722924342681caa5232d3c3e8e89196a1a347dc7848f2d1e16310e3908d64a60b083c9914d49a1fe352487893051b41) (ReplayFast.packedGroup 6 0x332460c8c1522263fdc8f28cf7136a342485f926d23a240748718f2b218a3cdc7848d651e163cb48fb9149154a3fa2664c93b1256390e7219156a61336bc76f843b1fee306451e8e4d131633dc39d8f4f0e3e26d4684854b248216c4772905f18f64a8485f862323d2392c399813d0e361d043908b11159a1b5c96f871124a61cc46028aa526122a946d78f4f0e761c7c38d87410e6604f492086230a9616c48f48edf08761c4492992df0e62301436b8ff714a628f44da8ee520be31ec95091e51c9a262c67b8d09217e392c5888acd1256332493691d1203a390486289750e7a306460a91131fee1cec38d87410e3e26d43908e4d16222b3493f91ef25b63fa48a490dd1e1235947858f2d23ee43f45908fcd22d2323c7825309951e308c862892b199249b48e890e3261225d493f4edf947a36bc726898b19ee1cec7a7871f136a34242a592410b623b9482f8c7b254242fc31191e90e6604f476f86d70e7649043118f4f0a9616c48f48e4b0e66294c51e8daf127639344c58cf70e3e26d4684871b0e422c4456692df117237dc9568c7b254242fc8f2915b1bae2a9479490c524ae2c445668a53147a1cec7a7871f136a36bc49d92df11724ab46fb8c7b254247949208e4b0e421ccc311854b0b6247a48ad8dd71c9a262c67b8d09217e1c6c3a0813d088e1c449298731180a2a9479490c512564a3438f871b0e8204f4223871124a630142d887170e42152c311873d1f9a423c8a99169177603448fd8ff526264bfc26884d70a1a4174695528d964225d47df928d253d495e5479257245a24ac7f49157229249b493c92509dbf294c51e91e51c961cec2d887370e361d04390862316221cf4566873f1646083c6b68aa51dbe1cf46b6873b0e361d041078a530e6e1c6438b871f0e422c4451e8acd1f9a423c977919714d2375c93592fd071e3e9c1328e9523213b7e5478c23218a3cdc7848d651e163cb48fb91491fd248b476f8c1d24d63e0c6c880af04ca3a6a772cee51bed34ae69591a2980b118c6025257a016495c666515ba5be1cc43888447071e3e9c8ad92ce999310ec39d893b22ae22e445b8cc9210e30341d88fe1265d4c2651e8a530e6e47bc9848aad1e2e452492891211ca24464961925e9dab2c4439e8dd722263b52843d087199236ca94fcb110e7a24ec6eb917d1fd2452492891f722424a7c5568f09252a359492a8f0b23de3cb4889900b185249fc27b8ffaa323423c8c884ef258146465298741147a423c9779191217a465a7a7c73b2482188c39e83150a961c7c35e871b0d8e1aec38b87190d861d0410a8733027a034c14d8f4f0e6e16c48f48c0320263bbc892908f1f8e3e4c8b88d27193213541c792c11a4611247148ebd198e3b6c6ef92e5045a2f3a8b8c0d3027a152c3118daf088e45c4778873100d248a497f8f151ee64494707908f06ae337426a8c411ec21c1c1c48c891c563cc48588e871cae12346d14f4f81a604f43a0873b0a96188c6d785b123d23bbc892908f22a6045494e8f4ea02f3f1c0984cb39966349a920c73d0e761ce4390871f0e361d0417892410222405c3998fa500da01bc6ee91291a323fc4770811d21d5490639d92410e361d0438f89b50e422a4439c8b110e7a28f45668daf1316393467b8d0921ca1cdc5288e3f1e46386c872873b0e7a1ccc6d7854b0e2e1c64705873100d204f439b87390e2246d431990d71b66300c69a908f1f99386e39f8b231fde35b45528733027a3f3470d88b919fa37dc8e392ef232d3e963a08fa5240e2edc0e8811f23b94c163a0813d213e1cc431b8111260a1cfc9738711072e13dc603924f235e134c856806d195601bc83385c5232942b67d2920702422eda705c4470e6e1b7427b91710c76382c8568391092e1332872c73d0e721cec920871b0e3e1c845488b11147a2b346d790e525be1cc445c8733147a1cec920871f136a36bc49d8e4d131633dc68492ad1bee31ec95090bf088e1b5c39e87390e361d04178872115222b343888aa51c6203440668d171256455c8bc908f022e45a47168fa722522c840b592c91caa33344ba8b110e7a28f47df91d121c633846c590c524fe47bc8af8cdf23362ab48a492512206448488c92c29c631cec39e924125be1cc445c8733154a1c4409e8a3d0e3e26d46d7893b1c9a262c67b8d09255a37dc63d92a1217e01a422386d70e361d0438c87170e42152c548873916222b347188cb1224a25d484792ef1f42130c7fa90e31bae0e641ca92fd1b16431449591572596294c31985270b122ffc6df8357264a36cc64e8c0322d200a48368e8f0e321c5c3888daf088e1c8438f873100d23fd497e91250dae152c3198527034241346db8e731aa24c940488bed0c2631b43688576a597407493a9117155a45249659250a1cb1cfc59190e51ada2a94399813d1f9a25d470d88b9136a24ec726898b19ee34246008d41254242fc3a08df725de438c6c590c51e6e3c246b28f0b1e5a47dc8a48fe92336337c959892b22ad386e51e89b51c9a262c67b8d090e8225d46008d41254242fc588873d1ada2a94566873b072e13dc6ba8e1b18f21d0270dd0e31b16431479b8f091aca3c2c79691f722923fa46dc8edf232e386c5294fcd8e361d04178871f0e423f3480b813103a234628bcc0690e823e948bc901522b5490639c873d0e76)) (q (ReplayFast.packedGroup 6 0x308c8628fbea5031cec2a5893b22ae4a0445c85bf19794c7e3a08d1705e24c7c89392cc9f7f3efc8e890e31d214a0649d92809ae71cec38f89b51b5e1ccc884924108c61b3c0698eaf12ea30046a092a1164642242a58e4d131635cc8888b0f17d644445878dd7147a36bc49d8e4d131633dc39d871f136a34248e2871b0e66442492084630d9e034c75789751802350495090bf1646152c4958d05159a188c7218f9b1c1e488c8508a53154a3efc7874beb95222fac8e88fbf1dca385487851119ae628f4726898b19ee1cec38f89b51a12471438d8733221203343a080d11a2e490423186cf01a63abc39f89751802350495090bf164642242a58acd22220bc498f9007154a423c63c8c9502d640ac3678fb70e7540ae54890e31b1640ac30a907b197643bc81e8c8923362ab48c38c25256935ce51e8daf127639344c58cf70e761c7c4da8d09238a1c6c39991092482118c36780d31d5e25d46008d41254242fc591892b1a0a2b3428785131ae633345488b0f17b63efc55291d121c640f47494d73947a39344c58cf70e761c7c4da8d09217e49042898a910a1235cc88484630d9e1ccc0698eaf16461cfc066871b0e82034438c8717238a334c98f8661154a31e48718d8b1d01442639d871f0e361d049208733027a47146b18fef0262423c88490b3221235f4587873b0e3e1c6c3a091c50e6636bc920813d1ac63fbc0988c79147a39344c58cf7136a34248cc90bf224a2c8c367854b159a375c68186cf0a961af436386c31cfa32346388c6718e615dc30986111b4d32366468c2b1bf211fc61785729a072fac54886231f36383c8508a531a052fae51e8ce119ee1cec38f89b51a1242fc38d86cf0a9647148718beb0c4e3e625f5cdd70e7628f456690a117d640749318a52a21335f4587873b0e3e1c6c3a091c50e6636bc920813d1ac63fbc4ba813118f228f449d8e4d131633dc4da8d09233242fc591892b159a144c2848a9121c6442439d871b0e82471438f8733027a49046b18fef0262142408a91250e7e152c35e8f932582345c64790fd20e54b0639d871f238a1c6c3a08fef027a04c4847912509aa4b04224873f071e348c35e8d731c5e43f48394f938a12143c6b98c8d1f2635d408b81151c5a400c647873123160ef48395109a212304c6dc910b218a2a949408e90a2132a4439d8acd207a2a947495281a2ae22e487e92809d233fa48a491f71e763c246b28f0b1e5a3a448849091201d3a4e6c58e92a07b375c51e9275203a498c5294e2f8e7e087c6478e2f207a1cdc97a863306ae3af4834828d1db535f639d871f0e361d048e28733248204f46b18fef026231e48478e4d13164664591873f2222334c5528d7d0e761c6c55287410e3e4714399813118f228f4726898b19ee26d46849199217e1c6438b8d730cc2144c2848a9121c6362c93b871b0e82471438f8131022e0454399929d1f8a1cda93bce8121fa33426becd7d21121b3c7db4d7d952235f438d8741238a1ccc09e871f1ac61cfc7f78131022e045494e8fc50e6d35f68598a3d19ee1cec38f89b51a1242fc8718d8b0e361b3c2a591c5159a189c81550b38c4e42cc1ef8d7ca057375c51e8f99205636e45298fe9203a49dc95a4e81954a1d048888115211e28f4566873b1d02380c529901d1b521d0410782f10e260bfc7d38dd724ea445c55692b52242492c88782a117bd36a66d48d17191e43f48394d639b5e1b5c323844725be4334388873100d23c546029125211e358a848d12124fe42427dbcfb723e535d60e7903c9f8f04f40698eef224a3f1a8b7c43b22de13dc1cb8d751d8d3ede3118f9b0c363edc6dd4e178e02188c2898e16a33326d49508975233149068e2873b2482188c7a785b10e66152c38f871b23d21d049798cad0e61471618991c50e813b7e39d85b10c463b7c38f873a9dbf36742a591e89e9f1cec9208b110e7a28f45668daf1316393467b8f4f0a961c8438f871b136a342476f8e3f2612305460c8ff7222616c47258cc91dca417c63d926d2542474485f8ce11e521cec2a58edf2482188c80685b123d24c2421d871b0e821c7c96f871124a61cc4399813d180a3652794cb23154a3ca48628f371e1235947858f2d23ee45247f4917d22be47bc4ba927e9b2b43f49228d951b66493c219919ca6133b7c51e8daf1c9a262c67b873b1e9e1c7c4da8d090e361c842a5924116221cf456685b11c963b9482f8c7b254242fc984873f164635b455291e51dbe490439d898b1e9e1c8438d871f136a36bc49d854b0b623b9482f8c7b2542188c8f493090e7e2c8c60b8aa50e6604f439e8d6d147a393467b8d09217e392c71f874116222b345e38fcd24e24bbc4ba8ce11e52431479b8f091aca3c2c79691f722923fa48be915f23de49fc4958e42a3cb2a3c61190c51e6e3c246b28f0b1e5a47dc8a48fe921c647444ba8fbea61318cc2d886dd0a961c442938bff23453b7e39d8f4f0e361c7c4da87210a9639344c5924116221cf451e8acd1b5e294c2d88e4b1dca417c63d92a11dbe4c2459191e526122c8c39f873d1dbe306460a91131b5e10ec2698c9b147a39344c58cf70e763d3c38f89b51a12152c92085b11dca417c63d92a1217e188c8f48733027a1cdc38d87410e321c5c3908b11159a2f1c7e68aa51f8e464471984f70732348439851e5951e) (ReplayFast.packedGroup 6 0x2a944ba91ad1d1a3cc41338c971e26402487092a11e462ae455d8db90c02181c21d84d31d521c5c71251b58e6e1cf40b991b521ae36cc72d8f32995b1ccc65691c50e821cf492082a91bfa0bc40b98f2f006604f40ff8069265a427c7048d6b224e378c39f844722f2045c7168d4722523aec99d8d7ea13f49046fe81ff006604f4034932d070a1d048e2909f0e761f5c39e82a905e205cc39b924f1f9a083c8478c171d4a325c7e1912b07a233ba656ccad0e6143ae87580cd17c537f66fe8e4ca47b191c36b8737247a41341a88f5ea563118c9588cd09e472b3439d8f232132362a726ce4d195a1ce26c5cd8b1fd24342726d1c50e721cec2d88daf0e3224ec49588b922ae37dc398873324821cf4154813d1c9a26d43a0909f131635048e88c7924da3c544a68ff72016468c0718625070a1cfc10790469a8326d46d7893b11724ab43a08733027a1cc484f8d412542262c6fb8c4f24823ce47278aa50e72392c39e8b1112562a3c6fa8acd22ce308c86292e71ada49fc39e874125ce083c5888acd0e72392c5478aa50e6236bc45c8df7189e26d449d92ad0e6604f484f8d412542459c61190c50e7616c46fa871924820aa45fd8bc91fee402c69391a31646333464c8383237a3dfc857527f92ea2a9439c873b0b62392c49d9157162239345478acd24fe47bc675922d1fd2452492890dd22423c245568c4324ea3c2c93e8f2d0a96294c8fb86dd0c6643f49228b231b66347422387110a4e413422e8fe117fe35428d1c73920163fdc693894d129e124424685b10e22468c317925d070a47f2973cb11159a1ce47258a8f154a1cc46d788b91bee313c4da893b255a1d04399813d213e35049509167184643144c592411e72393c034892b1c9a37d439f8b2122b633344ba92e70e7e24ec8ab8a8f0e721cec93f87d723de33ac9168c0924ea49f43118a53201a3e2c6014ccd954a2a3c39c8acd0e763fdc8058ccd1daa305c52992269e73471455287390e7616c47258daf127624ac45c9157255a37dc39880690e66490439e82a9162204f47268a8f1bea26d43a08acd213e313c4c58d41249e4a841078f391846431494491d118f249b46598f14a5131cf439d8739249e35b44c58737182e2a947258b111c9a2a3c4da8acd25123fa48a4925121ba44847848aad188641ac78591ef1e5a47dc591915b199a25d493f4cb3929a3fdc8058625070a038c823524f8e7e1c449738737236a48f460185271b66493c1a8839519662ff2604cb210e7e2c4439e8acd0e762ab4604914924a247dc8908f3b15722aec88c8f090c1e4634621516d80d235ac8b650d1a18a43426fac73b0a961d0418892410e66034c6fa8c330e7e4694114822b1f923fcc6b59184a34b49048d28df50e661d04619873f030e1ce465380d3006607fc188873b1ac604448d48d85213a44548f1873ca30b4c043984d6381a604f41888d63230a1cf26facdf50e7a1cdc7e2873a9beb1cdc92087330066469439c81ff0e820c4439d8df51cc61b743198fd30e7e3fbc7778fc7022e4c7c6929005222a36fc75a4df59bea1cfc39b86df0e8204441888299042a05cc6c287130a4e360a8d2d1a524821ccc14f803321623cc4361925aa34b1d0418891a51dbe1cca8d2c73b0b62469439d86230e8238148f492df0e7e420c3994e05a48246943a0873100d238128d2c73b0b621b0c39b8c03234a1cec31190f30e821ccc39d8fc707923442702c187042a0a64188873301a63814149816925c938166b58e049f8f0c448418fc7197e1cda982c74102224c148548bbb0436484a7e9d2df0e6201a41888fc722b63f4a8c2c13d1b5e1b5c96f873100d21c4422382f10622420c8c2922905363bbc7e38c0125ce3814719908f022e30140b58c81264a395492450838622420c99e8eee9beb1d0410f8df4a48349046fe873b0e3e1ccc8e28cf70e361d0408887190e2e49048f190cd0e7e3fbc99182232159433609e8741213e1cc439d863702221b3c2a586d70c8e43348eb8be119a211747c490eb1922170c1c983bd00de38cc8378d771cce2f9430f84711906474a8f1c13d238a1c7c38d8741213e1cc431b81110e321c5c3678daf0d7a1b1c36191e301a636745ea90eb195601bc7f78e331f924b546609011071a30fc6bb83531896105c69b8c8321e2110c7624bd58e8204445ea4cf7a48237f439d91c524821ccc38f871b0e8230045918a3d1b5e24ec726898b19ee26d4684892b1a0a4a04911905f18f64a8485f8acd2212406c7fb926d23a23384757897524fe47bc8af92db24423cdc51e8daf127639344c58cf70e761c7c4da8d091256341492092812446417c63d92a1217e44247fb926d23a233848e2871b0e661d04600873f027a3fbc89280cd01a2345c4ba927f23de457c96d92211d5e134c80d8c9b16462b34178820f1f9a449c552916f211e04a439891010732337c38083851ec9337e5488cdf23362ab495a91211bde397465c4f37961e431479b8f091aca3c2c79691f72292466c66f8a911c962a947f45125a24a405a600c6cf027a191c5f08d629d5f1d0409e80d31f8e358c7f751099b5e24ec4958d0524824a049118a3d1c9a262c67b873b0e3e26d4684871b0d9e1ccc8e28acd2212118c06980cd01a23abc39f8b2312ea30046a092a1217e35cc6098e171b722a4498f8b0f154a))) (q (q (ReplayFast.packedGroup 3 0x456c91e516da2da43ac02b8bb700fe01da656d2411bfa1d0439d873d05e232b427b932d0e66398c09e854b072e48648768ddd197a42e48e28fcd0b8a43c4982908f224e11042615219995a1cec9208dfd0e7a1ccc731873f25be4714982806d00de4862996cdaf195a1cec87e8f74995b32b46fe87410e7a0bc4920817303fe1cc403487331cc604f401982a9265a455c6b58e091da63ab46a39129267647aa8abd2411bfa07fc39880690e6604f4019932d1b5e24ec45c892b22ae1cf415487411bea1cec38c92ad1bee32b454882f102e62c444da8a511ada46d43a04d6d8e7e2c8c6b6820f1b8e2f1c8e691c31a8a) (ReplayFast.packedGroup 2 0x4ce487682251bba42b2683c73f21da341c978916c9a0f1cec31b83970762341c76790f107b2366a7e2d2411bfa32b439987310e8237d439d90fd25e63f1439f92f121da47148b6c069006604f40ff916c9f8b32b439d8fc50e6d4bce39d806924821b5c32391c525e6456c6b592b10d9e47628adc4470e22)) (q (ReplayFast.packedGroup 1 0x1d04920873b1b5e32b484487331f8a43f47ba91c51a0e32b47e28daf1bea471439d90fd1eea0ec427b87331bfa1d0492086d70c8e4b7c98092f320a2) (ReplayFast.packedGroup 0 0x39a8ed11bfa1c6c39d4dfd9bfa1c7c39d4dfd9bfa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800080000802000008090002000000000000000044000000810000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800080000802000008090002000000000000000044000000810000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800080000802000008090002000000000000000044000000810000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 59, 86, 90, 157, 172, 175, 183, 205, 215, 235, 251] 0x800080000802000008090002000000000000000044000000810000000000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 86 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
