import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xcce4198320865f252c620894e86572c1c585839c864f28cc51a81ae864325644a981cc8633274418c431f82ee269c18cc9d303990c1e18381aa862b1c3c51a86e285fb04f409f81ca85f725e44be81ae85f325345bf41779702268c0bb89a685ef0dc41b681aa85eb407c817425384a63a22179c2531d0d0bc61298e8485df094c74142ed84a63a020f7c1ef1b250ba60f78d9085cf07bc6c742e583de363216cc1ef1b1507ce0f98d8485ab07cc6c142cf83e63602166c1f31afd0b160f98d7c83eb07d46b142c383ea358215ec1f51abd0ade0fa8d5c856707d46ad42b18016354a157c23919f50ab611c8cf8855708e467b42a9847233d2153c1fb19a9089e1138cc4854b089c6614229845232da11dc229196907de653823b03ee3262150c23b19290a7e5b586fc853b2dbc2ed429396da0ba2050cb690141019e5b6806685132c9446d8a6e850f02d4142c433025d0a0e1bc81aa85031e64378876a84ff231c54088f684d33a7c750826191ba0b945bf42539cfa000473f42459aca1be46b3422d84022dda112c12f004e04d20ffcccd199e07e63098b7883eb355c0ea8d5883e735e46bd818f8e2e2ddc0c78b7b0e3107c66b28bcd1acd07166ca8d97037706ec0e28b750e7a2dda0f7cd8703b63622076c64f01da2df208fcd431a8234545e340df823e34b2005c00b1a7a34b4091800b046208e469e80df19d633ec686800b047207ec69e80df1a7e348c6928d151a1233e41228ce6824733fc5e18d0081bf34b466e8bb919bd002e12980df047233f41188cef045a336c1138ccb024607c40f981f503f207bc005902d2056316a005c00b18d107be0f78c7683f307fc64041f583f2323a0f9c1f5193d07c60f88cae8247089465e40df847208c40fd8227045234446898cff1a0233ec6758ced19ba335c6628cb7024607dc0f98c971932324c64380df1909048e6538ca10245094e11c823103f6349c6948d150486343467d8ced048b33546668bb3199d090e68a8cff1782340211dc23b1906073c642423b83e6321a11cccf103b233ca118c1fb045a33620fdc231047207ec0fb81f3195232ac6518c971932324c64380dd190908e61148cb88463089c663422d845a08a41128cba845b089c66442299962000c6594227997e0744660422583e207ec65641f183ea07c464e41f583f207d464641f983fe07e463f41ff83fe0894815902918b108960058c6683ff07bc63a41fb83e207dc64d41f183ea07c464541f583f207d463e41f983f207ec814902718ad07ee0058c6483f307bc63941f783e207cc64441f183ea07c463d41f583ea07dc813902518a907de0058c6283eb07bc63841f383e231e40f981f52046408462841f58016317a0f9c1ef18d907c60f881f3204a408c62941f3801631820f8cc6f03df2db4635400b96d23172004c0091802002a0f5c00917fe002a0f1c00917fa002a0f0c00917f6002a0efc00917ea002a003c00917be002a002c005174a001a0edc0051746001a0ecc0051742001a001c005173e001a000c001173a000a0eac0011736000a0e8c0011732000a0e7c001172e000a0e6cb6f16d62e420e5cb6d16d22e3a0d7cb6b16de2e320d5cb6916da2e2a0d4c00b16ce00220d3c00b16ca00220d2c00b16c600220d1c00b16ba00220d0c00b16b600220cfcb55001506765a9800a83372cfc0054199967a002a0cbcacf00150656510800a83272874005419191ea001a0bfc8ef000d05de476800682e723a40034171916e000a0b7c8b3000505b6457800282d722b400141699156000a0b3c8a500150596450800a82c7227c0054161913a002a0afc735000d0576399800682b71cbc00341598e5a001a0abc729000d0526392800682871c8c00341418dbe000a095c6db000504a636c8002824f1b5c00141218daa000a08cc641000d045e31e8006822b18e400341138c6e001a088c633000d043e2ff8002821b17ec00141078be2001a080c5ed000d03f62f5800681eb179c00340f38bca001a078c5e3000d03be2d6800281cf16ac00140e38b4e000a070c5a50005037e2cf800281bb167400140d7800e166c00240d5800e166400240d3800e165c00240d1800e165400240cf800e164c00240cd800e164400240cb8006163c00040c98006163400040c78006162c00040c58006162400040c38006161c00040c18006161400040bf8af2002205ec575001102ee2af80088173156400440b38a3e0022051c4430011027e21f8008813b10f4004409b8876002204cc2f90009024e178800481230bbc002408f85560022046c1ab0009022e0d480048113069c0024087834a0012042c1a30009020e0cf800481030674002407f8336001203ec199000901ee0b9800080f305c4000407782de000203ac16d000101ce0b3800080e30344002406d819e0012035c0cd000901a6065800480cb03240024055818e0012028c0c50009012e0618004809303040024045817e0012021c08f000100fe0448000807b0214002403181020012017c07f000900b603e8004805701ec002402980ee0012013c075000900960168000804700ac00040218052000200fc027000100760028025000d006e0028023000d00660028021000d005e002801f000d0056002801d000d004e002801b000d004600080170005003e00080150005003600080110005) (q (ReplayFast.packedGroup 6 0x6ec3a18b7c88472c545bc418b8d5a0732030c18b04b900ee01d806116ed104e5c184f108a211fa1fec4b70972072a1ddc46108be06aa1d5c4eb09ea2e4a1c8c96d12ee07321b0c9a317010a5e5238b8284eb1b2c3668b9483332a0c53f8a7d1502073436286c7172905ae7d58a851f59059e4f289eb039905762798b86828705ec1be410d8f162dda05fcb83097205ec241406396f60614137825e8077018c2eb8b7e8073389413a8e26806f1b443698b94806b1824338402f8f6e1eec5ca402d96ee2dfc1fd850d07720cc4100809100fe072a012cb7d0e7e1f7442a4015802a2e242b38b86802b2e1c01b8b7502ce00542b7801e80470fac53c40219fee153c7fc401f96fa21bc2354015970e2ddc0b3842f006e2dd401c8035005e00b401d8003002a008c012801f0042073c1fd856f16fa21bc3238b4707562dec209842308d2050c5518aaf017e2abc55188f91466235c1b983dd088e066422640bf8752216442a8297110622443a987570e7e082c19c8373035e063c05f84fd07220f74301810d0d621a1c3428447172a118c0b583790ace05740e6414396ea2ddc1fd856f16fa21bc1d58b7b082611a45a3864706c22dd44378a3311ae050c1dd86ab06e60f721b0c3a910aa1cfc0d783730722181c5bc41678042007c015842f006e2dd409b816702662ed45bd83fd06c22e1a1d9cfef1fe20ecc5848b8088e70c840e688bb125d0cf6282833c83330664537447196fa221c3eb885888df21bc42a446d93b627640e6446b96fa1cec323888b072d11a65bb833b0a22119e5e782068757191c5a388870fae0eac42c42798c8e2d1c13c885888cb20c45ca446391a60f3422eca8715162e5222bc38f15d50cd619a8b7e889f374c6f4444d8d56111c0e6832111a624bc0bf8a78888f1abc222c6b107d50cf6171833c887b1c4421e444382d205bc4944117822e0454337444189a62e4a21fcb7704162f4419c443d964e0c9c21dca73188229da21ac73f085b1bb4371441592d21052214cb25064e29ca213cfdb03c23f72211cb7708462f3c103850d170d108e1dc8b86883b3cd41eb8f36882f3eac7d68a911526073220ac6b11449104e5bb818d040e141c5c343ff839a23144d543fd912a225c09943e5963a2c8c1c143ad976a04ca1cdcaef186e2bd21c6cf111e410d767b781df1ee10bae7fd83e482cf2e1c0b385671711066e40e8b7a82cf2ddc5db802f004a007c0b383fb170d059e5c3802d006e008c01580350042007c01d81cf004a00bc01c8bb716ee059c5ba856f16fa21bc3238b4703360dcc1ee82eb0d0e1a1414b8339077214441bc88d70752215439f81af0c0e2de2175cb750ade2df45a3864710de21643eb8b7b0169066e5db803716ea00ec01a802500420eb20aeca5515e2066c39b414382ba050c53a419982ae29e20c9c51905d505ae1ee86b10d5e0f7c1cd416796ee2dd409980b7176a0a541518b7b16fa1f5c4378b8707f60ffc5a3856710b2216c325873f035e0dcc0b58aaf02ce23e45bd87d7164e0d6c385832710322bac08a816907f9059e5bb829516fa0a8c4378b7b0fae2d1c42d873f10b2192c0d788f9072a2e1c1ae866f071a064c0b3819887ff2ddc5ba829516fa21bc1518bb516f61f5c5c383fb016e2d1c42c885b0c961cfc0d783ff082623e45bd87d70a1a1444593835b11ae20643858951022a0c82209c207031e0d6a1ffcb7516ee0a545be82a3170e0d741ad43fd864224ba0b5c3af02d205ac5758b2687f72dfc286833483c7078c80243e583c6400a1cdc39b07c90e861d08b8087ef29fc53e8b94852f224c14b8b7c87e71ce4387834687d72c7c58c8b9487bb21bc323867285970b2c1ee43e590de191c1ef867302261abc35881cd172a234c58c8a8b14f10f7e5a28b1f11222d5a1cdc3df172a0e6c5468a7687bf0f345378a8d163e2e521eec8cf170505760ae8b7487b3234c0bf83cd94e2313c53a414382862dd21ccc39916f50efe322860082bb05740ad8762877b1f1c37143a187422f841d143bb839a0c8447c88bb12590ee65bb850d06710ede3cd879f17290ed67d584bb1f590ece7f785391fe10ec64a88c0b129d0ebe4948c43124d078e7ff81e320010eb61b9839082931c4c5374143828605243b143ab8ade2e1a1d4c7df0fba06ba1d3c32715d50e6e58c8a5f07062e5455187b315b50e66593871310250e3e4c2838e872f215c61b885c872b255c551892a83332dec1c6881303322c8c5ca439190de191c338410f821e06ba1b0c56f0ae22df4437873b06c10d765bd856717122ddc14a82a316fa21bc5a387d70e223094385885906ba20621c7c983035d082e1058b76871b2dec40e8c3510290e1608b815903990e0e4aa895717290e065ba8765184e1d8a1bec48317c21212135ce2504d6389a1bccb7f1292310c4a3434d95522ac41a68b8286e727d44fe8b8106e30d94201431f863e2e021b1c32705110d863eb885a86bb192c19381af15d623e40b48987080627f4337892f022e0c821adcb7b0fae2c9c40943578fae2e221aac1e30ac10d3e227845505122e221a6c44909cd0d2e5c1847f090e021c25b81ca861b2ddc0c6850704590c1e1868306868f07543e786eb0dc50d165bb870f0f150cfe1ea83d103950cee5608ac3067308145bb433796f225544ab87ed0fea2bfc57c8b95106a) (ReplayFast.packedGroup 6 0xbbc2638f6685df0d747b942e785ce0bbc1348eaa85df132c75c42e789923b1a172c2e505ce09a475442e789963ada172c4c91d890b3e16782e504d23a9a172c4cb1d690b3e2648ec2859b0b3416782691d490b3e2658eb2859b1324760425384a60b3427a8e6c859b133473d42b785e60adc27a8e6a856f133473c42a985e20aa427a8e688553133473b42a585de0a9427a8e66854b133473a42a185420b9c06d8d6f059d0a860df8d9c847708ec17282cd056e35aa11dc1bf1b3507fe15484af03fe0a9411d82a109b516ae37d8b7888ab11545168b828b533f4424b8fd2891728c437787cf0af111a6560846884f308c413c417583aa07040c3817486230004188429996060a62216c1d1091509d60ea842c82872e0c25c8142833329f453f8275033100d6325803487bf07441df434f88920d3a004c00907bd0a061408b7484ff001413f431583aa0c522d3c3c717ce0f222d2c3cb176e0f121d6c3ad026d0df61be8b8287e728d41f943b187622dfa1cbc39716f9168e40d8b7a8b43205c5bd459f8fe22de22cec7f516f1166e40c8b7a8b3320545bd45978f222dda2cac79316ed164e3b68b74873b0e745c04591800222e20f0c1e115b5163e5248b828b1b251c5bf458b90b22df22c4c85516f9161e0ec86428b0b26945c042b580020ad22c1c9a71701160600185f68aff077c512432f865e2dfa2bec95116fd15ee4a78b7e88ff252c5bf43a588fe2e0a1cfc39f17010e8e1d28b80839f0e8c5c0409583a20252019c1cf0065081e1038b7685ff001417f4487890e2e0a23ec47d1705120e2418b82890312045c14485890a2e0a0d6c1db0359148e0f085228407080c5bb41ed83da2dd20f3c1e716e907a60f48b7489cf139c5c3457983aa1b8a131c26316f5097e12f8b7a84cb09945bd4577949a2e0a2bac76316e915ce3b58b748ad71d945ba4569949e2e0a0f5c1eb169d0cc61988b7e8ac32bbc5c4455f95e62e222aec00916ad156e5758b888ab3216c5be45578fda2de22aaca451705154e57a8b888aa32bc45c4451595da2e2215ec1d10c010aae42e8b7c8453215c5be412390a62df206dc2bd01b6352c08f8d411a8635343598d2d1a62346c1148cff01da340206dc515055634b4091851501b608a468e8d03055212bc0ff82a50476136c1508c911752324a091cd151a36048c11440db99fe036c680446d9e6a11b479b454996fa215461588588a872df4437802483cb07945ba453d97122c9c3eb845e8a6f03a407281aa8a6721a430886748a572ddc0e0818704590f762df83dc8a532ddc0c0820f0415148614d8059025d147e6e687a11b9d147622981aa8a372e1c5f584e689b7136c65242ab855634d21d9c3b31fe9145e1d98ff28a2b0aac69b41ff83fe3342257c4af19c114465bd80b505360972287c78d16ed0d0e77983431de9142671288291c4d140e79a89d51e6d140649785c289ff1ebc11981cd09f700140e544f59cc608c473044f39c6638d47128e271c322f7470844eb9de6256c77a44e390262dea26ec86710a9125e2878b7f15850fbe5c0833f06a72e041b2840b07490ac61908497039908261048b76854f08c44428b770a26017c11642a395fe2be45ca429997062c1c5858b81059211fa121cb83059214c423f423996f602d42a5825c846308c4151888f16ed08c65be8298821b2ddc389810c83f70fbc4ea8b8083eb073c2d741f396f21fd460f87f083e31bbc3f641ef96f61c2c4118816827304cc5db8138838b0f4c1e78b9281bf3bcc1a98ef4801707c426e81ef03e6089c6bb81f5054e071400581fb046208e46a98d411aaa33fc12180df1a02350c667865a81bf335467680df19fe350466e811a81bf33ec6738cf91a1e348c06f8d38838b071468482b1023e347a153c2b1023e0a9c6918d3b0016355226ec1bf1b4107c66db8db509ba368c0f88da489bb089c6b982d505d20b0e0df8d9e844f0b0c26e82ab1a76089c1538d2489bb35441558d351a5a353c6a18bc91a810aae1138d211a3e090c114c1f71a09089e0fb81c51a1507de15584dd09c6089c11484db03ed138e0ff8cd289bb12bc67144db994200ec65144cd9cde001c73844cb9d5a001475744c99d76132475d83171d7913265bf88fd1d79131e7b284371ec511362268b831f922aac7e3444d9f8e05747e443b387663fc42118fee87672e0c1d98ff1089a3fba1d9c3b317110abe80781eb20210ab680b800920310a9e0e28d0f055e12bc1188cea838b0ab40e281ff054d07162578ce6837f36540df8d95038a2df43a18d96837f2dd46cb81bf170d097612e8b7a898b2de458184c38dee1fb2260cb7b0e26221440d44bf8306083c10444bd96ee084c0298338895f337405b8cde895b35046a186cf0d920732255ceed1dfe3c047798ef51dce2fb476e420596f61c4c442835a84032ddc100807f040912a60e684a783b2072a252cb8916061f0c579431185ba0c4415a4497918a24c224ac9f313da2e52182c82510460c8215fc001060a0afc15a44938fe62de2247c6f70fe512367d584cd1f59122e4c086090c0111ee341867488f32e0423a8c47135111de2318835070511d64d08b8088d71fac5bc4463906e20ec1904461815a072a22fcb8915d6311c579428386ea0a0a133c26716f5113629984231705024e1e08093078d111e3b38b748377))) (q (ReplayFast.packedGroup 6 0x16a65c38f7b08aa3df2122cd650b5235946b3867f048a2de233fc17d16e916a65c185ab1acd0abe2d48b8683ff07fc2e182ae896b12d433f8b808d873d647ab89fc8d83403415646bf844e036a04ec51f1b49026e04e809b078d1af616d83d10b4905ce0b98a768d7722fc14b46b985c610ac1e546b783f218440e746618d5a16ec33086b5981a19ca354c6af0d622e52353c1f90c220e82027c015009e00ca352c8db14f50576555815c87032dd455486f7070105760ae8b8285bf0b0416f41598aae05642cf42df85be0ad20b9c17314dd1a8e0e2853507451a7e34f8b7a8d43289c2b0469f964e1922336c66d12610d261a481ca85032dd43cc86f1050230142c944e989d22e4a34ecfb31f6a0ed47cc8f9e844737341118dce8d2f147c6dd82ec847714d41aa41f79e323ca479d411f83ee047c11d46939da23b9a348cdcd0f6a373a10bcdcd042e373a347cf3507ce3cda346c4b3090d1a2e05a812e8b2b2ddc08687130b291a166e687af1b9d059e6fd8e0282333cd40b38f36822b046408a85828b2322f42c8468396fe11fc61f82f88d0337343d38dce8cff3a2c1658e8c896b3a2c4668e8c896712d4259467d8dca15e22cac0f50b2919b6602892e8c932dec41186488cd715e40d7415b82b6124a334c295025d199e7968f3e83f707ec0e544b389662e4a331c8250399183e7018e188c1724ac61c892c87ff182c15e431f8c0e0af20abc15f02ae168a18ccb81063e0c6430783fe8cc316ec35686768cb32e044658b1306c1195e2df8aa91251194e4fa85bf0ca5195635683848ca7184443a86708c6b21bc31a451196f6152c0c685108ca303ac148812e88472c5c2118b808c9f155c08a84928c6f2e0c14786368c931c2c2d146358e76217a0f6c5310c69079e5ba81e7179607b2322cb81058e0f441d14625864220bc312447b8e9206e409143df8c1211ec1ef4643824630a42c546418b6a07d231fc7470e8a06ba31ec1b7035518ee3a0873f035d18e65c18b131196163a31bcb830ad215dc46386f50399087e5148a2b035d066e0cd8c250b35086610c821f067d0a3e5408a830399070e0e181b316ea06ec237426784620a3c2c5426596f609945dd826688cf2ddc23383388c6b108c28a451d88a21472319cb2716f518c616082b48c5f220c430858a8c5b083c109833e8a73083c10981ca8847108c29c8b828c572dd4023821303d1106620c89f7170118a618d831d0355189e5178a31035d18961c1882b064105c60b8816d14dd188679f8f41083a3ca47898f188c3f2df439d88670ab1186e3b0875d0ab11866277830309cd185e7c58fa08c2b3e2c7ce42ef9efe3d6c17746139e723d22302cf171e55177e78b8f268b833bdc785426984d23b8a2dececd1dc513367668ee88993133426445b99c5639022d8ce2b1c8d16be20a8e148b5b37fc70a45199bfe386a16cc2d91bd106fe0df8dc489eb36a46e244cb837e36fa176cda91b7d0b3615284f51df10a9613484cb1dc909a613482a5059a0bb4749426984d23b3a152c4ff054a170472c44ff89ba16f472144dd895216e471644a9882a16c470b4415882a16bc700441585b216b46f542d9858a0b646ea42c5837e0b146e041bf856606fc6d5435f83862df40d981c909ba2dd20efc9f103be10521a6c34d170d0d661af896112ce0d64254444d8f4e08ac27f443d96fa1d1c445865310a50ef63a28a2b03aa1c3c37783bc877f261430381d10fa218841df4439818e030c21e443583aa28c43ee8434884f2cd44c542f59696177a16acb490dfd029621c80a480df146403741f783ee0b5211dc1f71a6208ec2268d48856707dc15982f51a650ece21383b28b93109c2e445c58b8a1722301cfa91f7118067d38fb88bff3ea47db45fd9f4e3eda2fdcf851f2d17e67c28f948bef3d4c17945f59e663d122f9cf311e8917c67998f428bdf3cc47a145ed9e223c8a2f5ceef1e0517a67788f028bcf3bc478245e585ce3b62129ce4d04a5178e72782528bb7388c71b45d79c4238da2eace231c71174e6fa8e0a8017002c6f042e98016377a16acd31056507de16a81f71a0d0b566818d1c855b401c15642c3a00e402a06dc0db1b910a8606d8dc68017036c0058dca844f0a846d640db8ba60b0c17482d501b6089c6ba45d3854236ca2e6c2a11b5d0ab680482ac83c73ff40f143b39fda0eca2e4cfeb0765145e7f485168b8f3f9c28b44279f8a109a2e2cfc3084d136e7e084da898f3efc26d44af9f7a12ba179cf6105e50bc67af82f086bb3d741ae84c71ed10d761ae8f7489eb3b84265c2691d950b9e74d82e685cb3a5c17242cf9d2a0b3a264ce91059909a617684c909963a3c1348ea28997132c75844c989923afa129ce5f04a50ade72e82b68553396c15444cd9cae0a92176c5c105da133472a84f51cc913362668e728b8338fc2dece290b73384c2d8cdfd0b5f379c2d6cdd105b336f4162c1bf1b4d0ace6a3823a837f11340df82d9058a35a46a282b2837f06fc6cc444d9a5e0bd66818d1883ff324c0ff42af992207fa156c2f5055a0abc80a42ad855a407217ac2f5089a0abc809444d855a406a213c4271fb211347e74427884e3f8a26dc4db1fae11347e644db884e3f82257c4af1faa11347e544af884e3f7a179c2f3098e3db2179c35d1ef10bc617884c71ed50bc61ae8f7685df) (q (ReplayFast.packedGroup 6 0x2de210acb7f00be10c41984211842a08445c947b38c120af2390c42f0449195e5bc8b0710ea1f3c3d54027804e00c410145db9b4a13d45ba8dd71bb2085c6dc82ec8bab2dec59387c30c92198c2d1456d9e763cf42818f250bbd0e5e45f865684433ebc26d421b8436088419f42838bb617547128e271c3a38445ee8e0e84532e0c5818296822719cc089867080230e5c114856d17110036006801105060b7421583c08bf303b42c444b59de625d477a42f385e612d2167c2f30bf10aa615482ce85430a846ed45fb81b6377225ac7210bf50d763908f9285cf0d7479c8f4c85cb0b9425a82e71db51e861728ed68e470b9476a435d86ba1c8a178cf5105e11bce5bc887a805b0cd4016436d819e1e8217dc0c705f50c3e3798b8285bf0c3c1b682de8e5f27d43d946198c322e1a0bac2950e5d01d603a8174848b2df444582448b0b23e42c2418983820622350c6a1171118be3178b7c8e7b112c17086308e0f135c39e431188a20d9c16083108b07160c5c043758e0e2dda15fc44b06ea0b8415f46438c862df23e2c7c70dd61cfc2bc40a183f2028227ac4dd09e91f0605481348f772c942a947b7960e154222dcb290aa1116622c845b03551ed63e585148f6718443d647b18b7624ba3d6c8cb162626b23d5c6eb0aad131643a84c48f533d3c17847a18f422e0a3d2c05d00651e8e4bd8b888f430a3c37a858e88d72de42358556826f04d45d58136895f12bc2fc479f858a0b6422782171b711e7679d879b8e463d2c1ae402f9b9a00bc6e746f19a8635040a546c197063e1c7c68fa50c0617140f186c105d6171c37884c68f3308a461985888f2f3b7c1948edc8f2b13ac5bf46139de62fb477a435192b60d445bf42ef8c260bba3c9cb7d0e7622142ac412396fa048c60b85588847108c5bc43ff8f82188c18f42fb85f60ffa235cc2d08d50c5e18b88fd16fd1e4604c81ca8f1f2dec70785090f1b386471746e996ea16fc37444ab89561b7a25fc4bf16ed09ae01c826b172513a627684e889e738d42798e0f1c3116ce513828f14ed07d62d981f480c32dec2a580608f1738f413e8e3a88833eac7d6848d08811be671287151c4d043e08786f916e91cf626a81cb15221cf23c2cf3f1f663d3c7d182f10ef71c847c84779816a0f123bac50d04591db64358aa503d5186628686188ed704bc5de8130878b0f1c5f183c48ed32e041d18bb1073d11be5be863b08dd1d7e06280c10ebe2df23b3c05f07f51d5e3ab8b828ecb29e46118a728ec702d41e3473596ee1cd419acb7f16ee015c2868335007a0ee23b0c8690c2219c23afc8670eb718ec2c447578b1e30742b4475180060f840e54743960e155a102c0b7016a081239cc4330e711cf600181cc8e730e9c1e080b704091cde0298706840f2ddc1038bab04111cd602f802c8e6706ec273473196fa1f2c43385488c6708c4442863316f51cbe5be823105361c04321472d95820a2235dcb83035e189c35d46c38d862df2319c0b504b905d603981750c651cae14d822c805700c401581e88e5315242c5823104151b0e442861e8bef2dd408781e88b9b02d409845ab82f612e4244417d82660124097410f82fa16ac5c140e781ce05bc08742e996fe13ac77d423785d208dc5bd4233964e156a115cdcd1b9e08ac11981ca874f10cc195c0b50781062e355818a85272c0c19582c91705064e5c48b27074d01be0ed81cc80cf01bc0c98067001a0a4a2d4cbeb06e10aae4f889fb1729091632382aa844f09146dd8b7716ea369410b82271b86375a257c6c30bed0bbe2d486c305dd0abe15784ae86bb1b0c1ae44dd848a1732264c4b509910b3e25a82ce83ff09140ff84dd1c8d0b9625a82e48bcb12d42f242a1848a0a82393c245044d06fe0ff8245037d036e12280da854b091425a81ff054909a60ff8245096a09a22d7c24503fe16ba254c24503fe12a2166c1ff048a12d41668f0a899707fc12284ca89ff09140ff84fe8e4b07fc12284dd1c810b6612281ff05b10b1612281ff05890ace12281ff0565047e12281ff023d105612281ff082a386a2e9c00b0ba5171615785c487670abc1d945c9855e172226dc2af09b5131e15784c68bf716a42fd45f98b5217e2178c6c305e10bce3618f5505e51c8e2d48f808e4316a47c1471f8c9619340d7471d93f607aa165c8cd05962e0238dc1ab05060b841e04719970206bc38688bd06c11c5e2798df91c051c5641e8839039916460e6828f11a629d22c2c8d70b21160e2c28c390b051c364bf8981035d0626283818904591a8658086a08e0f080c5eb820a87c72e041b2833f07410d6677983591de90f6e1ed83e317251c0e5c487d71652156a380c7d716f51bfe5bd8b270e26168a37ecd430d6635020fbcb811e2a10740fb46fb96f6152c0c6825e8de7289c14785768de33ecc0b546e990ea15aa372c1ff048a0b1422782d90a3e36ea371cb8709ee06cc27346e1831a082236fcedf16fe3bfc78086dd86863b9c7648ed086e3103c1b846db8b521b0c7c48b831dbe2dfc7698ee71e023c3c78e8f2d1e7e3d3c1788f831f221b5c7c68f8106ba3d2c79d8f291e323c3436ccefb1dfa0d0c76485bc8daf0abc7d2869d0c06172426386d583c6171c17586c08d7f23e447d81ae85d31f145bc400b848a0ba436a8db90cfe1afc00546d58542002a33fc2171b45) (ReplayFast.packedGroup 6 0xa723cfcd151b4a237422780050f3d238e342844e81fb03f433848e184c20f0a309cda516ea2ddc6dd821711690ba644e861305d11e4677388d087cf392415b406f8f7a21a42c5405187ce01ba01ec051007a1e4246fcdd71131237668a8da516ea113c3608681095923562268dce91a33bec44e48cf85360a1a45ac2ed089d1b7e78c8f288db33e2436f86591e3a3c9479685f5095e3e6436c86db113a3cd479b868f116a27ac1a448cd91563eb2464c44f1c09231629c820a9187113c2d648c1867e118225acef31dea12d44b88b948e173cd479b868f00dd10ee3858a93087522f628b82ea80df27ac03748bb9df6227478c48b98db222723d7cb010f5d1e9e6e68dcf045607643d348b7800a12b245acf251e3e22ba230c3cb078e0b5c23048b39c8a0aa2458c44f1c0a3862400c0b5100122be79685f50c4212bc3d485fd0ef63e8c456cfb3098e151a0aac155172513fe27f84c881630394058812e9157135426b81ca8fc33c6c794856d0fc23cea231c0ab026d0136231804c8ed702d43b5426984d20a942e088a986863b22414c5bd0b811ed65c48b070f69130e5bc8b1309851f5671288291c4d1576446855c8f27041c33746d596fa1f5c3c94483890e120c21186d488eb232c23a46238faa188a452cdb9114a2dda07ec0fd0ce91ece30881f1962607c2311c6230f65229e085810903c9229626588a489b7136c2a343338c220cca07cc829039503de07c80f687c33cd41f08f36914b113c04e86c08db33b7c5bf8ed31dce1b6207bc0f703c908867d98f9f0442151a3a8cf351e6e1a3c3a881188f5f232c1b0430f9706033c06986f5061d1e9e3d387af0399228e7128e2e914310bc345489f83b207320bbcb0716f104560bb8115039900ce4fa8718802b0054019487b84d2170242cc0f30cdd210e5448a8f172915f65bf82f9181215f23f0c41d1e2518567cc8f9f0c29171e2e382ea8f3f21ec42c46c190f6210c3cf402180421b0236bc0210dad1b6e01087e10db51b9643d88430dc917063f085c083ff210c43d81fe8bdb1f842f6438d8fc20e320dfc843037d09a6421887b04d116be421887b0b5d12a6421887b0951132e42184ca89ff210c43d84fe8e4b210c43d872485b3210c43d82d8858b210c162411f9086047a227c87b089d105643d88430829174e43d85d2801721ec0058df51c19078e01081e285d70084175489d8fc23c3244dc87b1be1226643d8dec8cb31f84787447793ea170c338433393ea1962026c47706660e0a019c04d0065208e323818b0cf5198e4118662912f02a4098489581da03ac2c540418082205236ac10f0aad0b3614581470f810a9643d87e110860a942e087670599151e01085c90da914ee29d8547042116c62d882a891272e2458187b4911f00c410647679dba184c76f402180423fdc5988ff8804300845bd44f39c3e13ca1c2c38502bd09de3b38b7e843708c413b858a8433086410d81c483db14c45c4842303da313c2a8415f8cea300c33c415b82be056a414c82904e62dea1c2c557070a167a441cb81118a20fa43dcde3046e379243ccb7b1c22387438b48779de625b477a486d82a204c2435c77b1f4518f60de863c90cb16e4264485d8b9e0be23abcb8315021d5a42dc8d305f10f261e48bbb07952166421851f16ea08ac378879e90af38941378e268f1b09cc6fc8e271c061e3242acbeb080505ee0bd81e890a710c4428c0d9080521162b38b8686632dfc286831306610ace159884399fe340407647cd9c0a38643834237846e1f345be48418e463baa41fcb8113ea184423a46fd8f8e1f240d742b38566047c37e8d2c907723fc481867080df0f844f2806e90730a4440c434b9706072c163834a8657152c195483785c6152c1d3483587aa02ac2d3483396fa21a42a44831821e11aa417cb7d0f961522415c10f0b39209e05a83c290430aa47178e4484bb01dc12e481f8f363e321e1c3c30781207605a8edd0f2e0e9c1e1cbef0785154e2a9855a903707dc3cd45fb867e1af41e380ab039505e60bc83a480d30e7403483a2855317ec15444c98bf6132215bc5fb056d178e2fd85e284a717ec12942a58bf60a92134c5fb04d10b362fd82cc903310bc1b280b50b4e089419f481782f200aa2a9cc310aa501be03781ca85a70d9c16982b48caf2de43088656902b03a402c803290272e1c224881189e2139a12ac25904aa08b2407c18d0961020604081ca80a30f2c02883c08a9b15042a6855e901b16fc5ba480597122c1c4bd856089573bb425545038a063c920b3ce3309e614240b3445588aa2e1a38ac71516f11ee66e687b91b9d200e77989671de91c1e7188df90b5918567d78fb102d63e2430a43499f563eb4549870681bf3bcc77a80df069115ce2c98c050ae5043e0878b7890032dec148826301020972043c087090d1fd6379855684eb28c413a47f390c222042ac47d18f9e1f440d743919de60e4477a47f196fe144c02f83308fdf1c442bc47eb86f6156a3f2c0b5085e0f02365c6c50d96105a2fdce530de6394206dc5fb01b61f8c6e140db81b6376a3f1cdcd1b9e36ec5ed8db88fc33c241bd8f068e0f3eac3838fac8c83193432047db96f21f2c5838611021e21a42ab47d997061bdc46585558aaa312c14b447d858e11f2292c4230a4a157a2c7cb830b1e30ec2bb47cd8f9a)))) (q (q (ReplayFast.packedGroup 6 0x268c4c0897f0c761f2c43380ed0ade25a42ac823100be0a1c5bd8b27132d1d6e4bf856f13021d6a4e0c63b12d126e64fa85bf0cdd26de5c48b01136d18d64458634936f189c28a499f97120c9c4cf4087810e0e92480c3270fdd19a63348900931708c44c549b3875214524d6c0ab026126ae0a38b92932306040e5420d836614e4106487190e22642295c29b0a550c6658383189353098446d82148fb32c4c3ec49a78e221f12261c61109851f665c18aa90fb12696215805f016a0a6c29b813a93472e243e58b0712cd26860a58962933f2c9422f499d93ea16fc1d7499b90de266a22dcb890fae116a4cdc71f0b11266610e81ca932327cc4c849979712162422f864d064d265629b84028f6f2e243e587b6932706cc409499196862bf40f54901920204ba4c7c3b51f5d204614d830c8f8f06cc40847ab8f8e1eaa4b5c1c712d526360ae84e68117020c04582069317063c3c0822c930f1a5c4bcc67f11bd25c602f829b12e125de43f855892eb3eec26345998b3216846198b7a92e72c4c14b470590ce1bf42c4469789ea237c34b87d08cfb1c1433e497188661daa3e6c7cd1f5525be05a800d0a6d0c2e0e381c1035614dc185496b838206aa4b4c7cb10ce2592418cdf91c0620c45bc4585946616124b3c551189e14524b2c589183215622fcc27d0bf1228e4518b7892bb2e24513853c919b38bc15b44e18ae22e1a0bbcd431a8205440bb44d9823e34b422541098212159c5c341778de223343fe417394f2309453a4109970e2e244ae8b7b02ee15c429e8981064e25940b98b87171225740bb84e109b22f5c1bd8c4716f610bc06c8403021125962da8b7882ef25745bd890b170e15c40bb491f8e46247a3fbc0cf0dea1fda356c5bb0d5a19ca2dac64d0b69258e0a881ca8db30acc36c45a3816e066e0cd8b7a884321fc2d144098812108442a495f8b7619ca24bc497170d25765be856f170d254677f85ec8feb21942848b7889573b4c2558ee70bda1fd445746ff96f216bc37f47f589d6234237fc50910c91b6627a88de83cf079c2fb87f489c71b645c1410b82162dfa088c4e30222168a1cccb7f1dba13ac414415796f62c9c5bb871307321bfc2ca81118222055a0b9c1730ace2e1a0ecc0df03b20e420b9cb7712a22e240b9898112fe18fc5bd87d7110a2e1c2b78571024525465be856f170d253e4f28882929b2dfc76f83430f2105ce5c3890b02e62dec2b8817692970d942078949885e036442a42ff8e3e20ca0b9cb870ade2df20abca7702e6055c0e6417797121f5c59381770aa10ab616d82fe83c7078c1564935816e04da499c93316f1042e190893482132de4084810a8ffb1ff46a148f18b6223c40ff41f390d207ca2e7c5cf0c81251e13088db0fc915a65508a7d0ad124fe3f082f092731e8477548f591ea0e4249ac5cb05f124ce308886902b104360868b768cd718fc33540379a8600dc6a04297835e087c377829691471844434846a9063146405e410b82161844434883103c9043631f81af0b9e221408647f78f7a198c3fb437f86fe0e2c1e346098c120d82383c70711451e3e3c788b28b6b27d42da87608f672de43e388690f6524a64348244924f047c176491f9dd6246677f8898913b02bc04a480391a2227440185bd0df22192485c567170d23de764878c8b4b23dc2d248af913622ba481cf2f1e7d238e21788d5816a04da117cdcd045e373a3c6c4cd11a222742758edf0b790bae7d782ea8e0f38445bd88e30f1a1c1a311c64b0c45196646a8dcc8bc73eac5428fac80cf00ec130806685cb178c172425384a60b922f2c5e30bc90b0e12985e483c7078c16145ed8cb217b244dc6591e3d226632c8f1c85430a8444d40db81b6226a15bce4b056d1f466ec88988a9f2cc42a78b7a8f5f1f445c4406f80de2df239ec7af17010db6069836c85f7030417d423d846e08f2225c90316f90cce1998b80843703b410d42d385720b4a16fc44b05bd01d603b8074831306245bb436786ce1cf214fc10f053d176601d8b6f0bb11f863f081f68993242c264491588820b3444b4843815e06aa392c8431f590b464b7857e856b0b4415a430b815e04ba020c30b008107c60f88b7883631c94264404183620102466c4d1099e072a44bc8cd1f551f365448fac8297052c44b455d965a1572154ce2f0b6102f605e87cc83ff07fc15447bf96f61c443df85a0922703840d7490f8e1e122a227c44f0a31242e6fc87248fa31f444024145828a04e2483c685094d241626382ea8de71bcc0f34227844e22622edc5db1131227677e889c9207191c443806e920308c42ac48ff85fa04da1e5c885024502f64788e2e817302f405c8b92807b00f41e548fd86ca102c20148f785b6072a3c6c44f000a1e3411545179a8605446a042eb87660abc0f1851705860bac15644819706121c5e584808ffb35040aac15302a91fe633187fd0ff205ca287cb071711041e08380f30a1d23d60ed80de91e71aa40af48f18a123842253cfab1f5a105c26b84d5094d23be7128e2701f309bc07c4851885e2142476c42f0ec523ae14d812e91d3035c06880d50b21238e7088e2f0e0e238c37c45b9899216e4139ce251c4e1be4139826f09f522b67d186d70c063e347c4816b1159239e093855691cb1ea43bd86d691bb0d747d1428d88820a340be429d8076) (q (ReplayFast.packedGroup 6 0x16b4159869710622de42d881ff0faa1be400282228f571eac5bc483d835e1afc2e7444d9b9e37347128e270faa20f42264a21987624aa50fc76711a1287650b886492c323444b08ef48a3337e45bc8e190a323844309c4d90c25285e3ea8a16938327045be4a1b8892146a475cfa30bfe23aa110cfa304411c6e2a5871a838f2ddc0e3805910210a1e4458231110a0a1c5bd44a39f32128a50ccb87143126e632988750c2230544dc4a198ade2df43e588670dee2c0c30887ec91272e24513889287032dd42df8380942f142437c8b7b0006215c0e547358e6a2dfa104cb7704122ebc105425f80d6097a44fc691113e088a50ac46d000607ea509c42f11f926de5bc8b070c22167a04bc09717110c763138892814f2e244bf89b6802b0c7400a40978c4e2c0c28a4095812e029c04a414382861202508c4230a62116a507c053027108a65548228941b19343258626822f045c2394425884a101442a441397060b0420945278846149c2af4a079a860b646a047f196fe10cc17187f08a5f08dc297422984522e0a3ddcb250f7630c42ad496191a2200c4b08ef293a71e6c4e5c41d1e7514be297855a89032e0c0e583fd0901268602481ca90e71b2c0f245d196ea18ec2b541eb93ea2c34552887303d50d165bb85d115820d12004cabd00110f7e4c083de93132e0c27881429263181c0af4009941e0022370cb770a0e1b82496c92d12611ed6076842f10a91d2e21789de8dcb2e2438687b48c3f0acc30f46c18dca1b045ba47278a9216242c58b770462017c11681bb036a2dd2359c5bf10de19ea196c437065a0de2150c2a11b9a036c3938da51b462f646e7466b96ee2dd40da874a86d72e041b5898888372e044fb841a88fb11f45c1405780ae2dda231c46316f1030e061866a85b31acc4d04297852e2e0a0ffc1ff017b0b6405e490181862402416c96b1059185616c861487970f2c5be4725819e1c924cdc99b16f9042e067810a8fef035c3fb42ff85fe2df22bbc5771705151e59289ca8347068c2a346e38dc62e1a408c81116ed27464e88b869327274c5bb47d986f61f624bec50713251f1e3e38b868a5714ac5bb46358c8e18d22e7c7470b9d24a64948b7c8ad315a45c1455d957e157228acb890abe312428a439b87362e2218ac74506291a56118869490e32abc43847998f322df22fcc4e10bf125964b28b7c8b0b25fc2c2462392fa188a0fdc1fb1e691a5e34b85da8f771eec5c44457818a032c5c48b2508ad28162b38b869403005c009822293ff007400c822293f32df43e5886912c927ce14d89d687930cfc1e449dd8dd627723f9c7f316f9275e05a87208c6f2e0c5138b030c6d21f65538afb10f9097603d825c914b076c236461f914a187a4d9c9b31711259e4b38b8890fb21f40f5470596fa18ec38241df93ae28140ef49ef81da20ba4f6cb7d0f960bfa4cac4bb1329016e218805a89b73ebc7f284da84432e0c7c38220922704ac4894065881a1014108404580ca011412f4481858e120223ec8ab08fa072a0fdcf370d1e07ea110cf8d04411dde3e58b030abd1dbe3bb876e93d727c42bf42219f3205ac110421596fe0c4c28682148dd32dd437586e893d310c402f817c89672e0c22484b306f9279e33081cc925b300c4964995821e0df24c8c4311329015e233820900ae26424f1c209005208b24f0c98b04072f54101467390d219cc33a85bb0c1a0a3a4efc0ed0805214e2078852930f261c2ed44c5839e07e42628b788ac31f2c5818560931f10cc09845778dee2c0c2bb45f59e5e17d425785fd0b8a078c2e384c71f663e8c3bd87a90e03107479f429584620a5414d8b7d0e02048a45ecb7d0c8e20ca45ac1b90e922df230fcdb916ee2dd46d1851f11690c563ee83148c2f2df43e5861e8c2b02f445942af917a185430b898f055d277643387428c63098431849db9e7a1e6a3a1c74316f127665bb81b30a0e1af425e89d596ee14e40e58183040d08a637b8228841b060410649d3841e0604104417982f22e0a23dc1b308f62dda4e8c50d0f8d271e5be886110fe162a482cb77036614344e346e38a0e1b8a335c70f0cd518567cc8f8f1f3e18547da89048c9f193c0ad81cc939f2ddc286805f0a5501260368049078d261e26e8b771b76370c4c349999c0621e470f816692bb006400980ab067e0f1a02dc1ab0a6e016c0be44158156169c0368130817b0acc26e8dc311be381420a80bd16f104265bc84e1170e159c2b78beb130214f4193895d170611545c3897f188e1f5c30888690c9a162c2378b750f8e04243ff859e85c30b8419543cb8c7e0f2a478c37b01b210443ec48eb9f6608ae263822a904715c42b3845e85032dd439d8280857b1f2415e47b192b21ec2392c0d10b76208a231c4a911e104f609e8462836338440d841e58e4a3eaa081c0af11d503fe07f810303c920b60d58629102900d64fa8034869b141c1a64547905a18921cccec9073108ae2708546844737346e7822b16ea147c5bb822313311a5605b8695025d0236046808304bd08ce5c487d7046527364348b7893972c9c2a78b7b016a024a044c07f0112097a4e3c21300ae119a0bdcb75067e18b40bd4997970e142c28e851a86df0dbc3f5496989e22e1a3ecc42f10a91d6e3ec8b828ab3159c5c48b790f96219c27089a30eb6159c5c48b7909c2) (ReplayFast.packedGroup 6 0x174e2e988a490571b0437c82830e2e239a3e7c6c10df20a0c43c88e688271f3c20947438e862df20dfc79f037d1f5678088988f573c0444d45ed9e0217b23d0ceff1135179e3d085e68f2f1e8477647238e46179a15bce31056d1bf671888b285430a84704400b8542002a06dc0db1c0d1be606d8e088d83036c00545ad8d8216b227ac6c11c090ace15984f489bb0acc26e411f823e13d205ec0bd0df116c6075882a89b316c45c440c181821bf2231c0bd08c5030e06580c2898713645be43bb89862de20fec3bb03f91dde39d888110c6217a396ca350e5905ce27781728e571f74395447588ea2e0233bc677170d1dd63ba8b768b6f16dc5bb45d18ba22e1a0dec1bd170d1db63bb8b888c272c3c3b6422984522e0a053c0c9014d042e066810a8aa7154c5c441a18d9a068200ac0e9002914be22a852e865b125c19645cf92fa2e1a247c8fb0b9d094e067848e83e3094c0f88b8701b20c2428987d489b319343af4253970e10441bd894883e32e1c2b78b7c82cf38ec6dd82a116f6383c0f884d904a6261c0b344ab9b760a8411384ab1c76094c1f387ab0c261e5a1ffc98507fd229614188a491cf0f9c12948a5914a094a0b3c16707cd1f565098b808f57382443c479f823e13723cbce091c0a13ca38bcb7b1c1e142450f450b8faa28043dc850a8bb718645c144e38f7a031c39f86eb120112ae0058e0905050bb61c7870282cf382470e816683fb2e2422a851d145e2e0a0f8ce0f16f6002c2eb82830a1237ec70341ad8c761f1c5ba4089930225fc2b78c4707962dec0448a29146a0bfc5bc408992f625fc2b7898107962dec05a8b7d0c7e048c1188e111c7634b468a82b309ba036c00588af1fca3d1c7928c4706f60f040498b791bf221a4308883313da381c2fc89b70f5607c42ab89df050638744eb812f026a36942ed8b831f12043c1bf871711de1e5c0248e03112e3c4c1f381cb1c320b94044808d04de018c71781ad1f3222cc0fe87a11b72179c77582ed071a1e7c2d6886509560ca47dd84e289572dfc7dd84aa919f28a451348af8ace2e1a42cc0ab009204c21a2cb770e8a0d123a1cb7913f2184443488e6868b2ddc44583448b832de430887428b7b170437f85bc905703b423741b1895206c23f7cedd1dce2dfc4b082e91d911a962b784e1024515ce2b98b74890b125c2838362820710c4081434f862a1c3c396810f0d4a0d3c242472d8e1e1cb23dfcb7b0f7e1f9c3f7480d81e221623facb770462063c4f0456d8e1e10d214fc10f05320a7a27dc497158219dc5bb44bb83f220aa0d8c7f50361040e02f81028973159c5c343b38de2145c27d84ac875f1ad43cd42af97063e247c6869d098e0ecc15781e282e70574278880d075d022e04584d70972125c0b9448589761212086c6050ad902065bb8ac10219012e02580808f83017c46747498096072a327c10f0c9d1cae4ee8b788a27159c27089a287db2df431f892884072ddc289818d07da0a6c02f820288eb2c4c23a4715885616a235acf2503ed19de27881b30a35195e78a8b810c0a272a31bcb7f09d63b7476487231dd63bfc2f68f251da23b9c46884e1115d0db65c18b03144e18dc0e68c3b06d9044e2df81128c73085c5bb42e9929a0ba446845d18a0e286a10acb7f042a017c46782dd0a6d15863a4851a826f02ac024813688432de45c486570dc90fb65bb805f0a261caa050c06901420e721f4cb250ac1068e5bd81a308420e0a108c3ed07d208422b4cb83160215a223fc909122e11fa2dbc05f07710c6e1938b8885a30c6c1b341cf8d6a19da0d4cb830dde18e20d3cb75018a030455485b70ba10696217813481730e740e780a3017106860d381a5034206a415582d0891f035c38a425f96f221d424740a98f8202a412f4a37971225ec3db48a9840608b21edcedf16fe179c2f588a90e4508d611a83da91d71dec47542219f3217f411043fb93a22e0a048cb7f042a0c4c218805f01220fea510cb771b72147c2bc48a593320f9a3bac1b30ee902fe5c18449017d200633086aa8c3f187c2d6404b96f602b40258262841308245bb402387ee008a0fdc8a503f517a62778b868bcf179c2f487671dd5093e123824f025d1fde15982ec8c4b21a43088b130fed119608281388347255c4aa81a308ca1892395cb77031a1caa280ca210a011c1e38388b28af3370c46f448b90022dea209c1d5068e122c2bc81ab16ea043c20945f78bee2de458988a28aab15545c144cd8e761d244098b74837b06f44094071899a01c250fce1d1c65200e5bf87919dba13ac3c84071943e200a025c04b00e20f1a37ac6f50b21227e3dc889e87930d941e4467b8c2219ea0f9cb790f9607ca518c18b0ae928be59384a4893711540c7849b14e51ab615586ac945b2a0c38483cc9453153c2a2855e8413060410782088dfb21bc5bc86fd0dee181c2ab46ab8c6e1aac2ba4a2587062bec38e47bb8f762e222bac869116d15ae2b58b7489272dd42df857485732de43e58492856b0ae415a46f99bf2118a292c54f0a49142e42b84fb0df10cfe5bb833f13c6014c285821906e922de306815e90db014c436471b96f6018438d46918de21a4445b82229447181c3384831884614c428a40578432015a374c2c906a51a5e5ba873f0dd116c619387ba8ad716fc2b542bb85760ad20ffc6c11bf2))) (q (ReplayFast.packedGroup 6 0x10bc43485cd0a5201dc0fc815f00ea0b642a3824280ef2e041b283e3029a02e203ac15f09060b64267815480e72e2421780ed0c9a192c34588fd064e2dec29e8b8080b72e1c184803b046210bc058878710d2287c51084e100b6287c2708b870f0e08c4434803b09861e2c4f0858900ea21a401d823109861e2c4f08025170e0d7c2c48fe51c760c243c38dbb1a5a1e7c6e183c9054210bc05884ef060e3e640398b87085e02c4277835f10d202d4345876b0b9a03a428e89970a3613f4200856307f201dc3038a0f17020b240af81530d46055203bc63b064e000422b86e503562e040c382c906ea16fc10c89f9063901ce5bd81670e2e21fc4448b2707ce090c7c480730c0e283c1ff8b811e4a284c1648365081603a406c85bf02be07f433880f30c32146c2418195053a3b7424b85dd05aa01dc0438759010611ac3fd8adf063d021e5c0841d1e2a34b47dd8f470b1e1e3c2f38939071a17bc25784eb13f624640f2898680ef2c9c2af843b0ff20a7c2ce4073964e090c27783090c760c9c4af80010abe2e042118a1305920d4c074853703fa158c14c808700e60cfa03acb83160601d406480c080eb2c0c184842f0c7608d404b86270002029c1bd855f1702153c509853700ea158c2b28375164e08643b18b7a80b7130c3c58b7f06622784286872705ba0d7c37a805b00ea01dc12185da944321145c44a1f8ade2e1a50dc5371425283e4c089a293f314941e349e1970e0c2421780ed0c961a2c47e8b7b1702257a15fcb8709de174415f896a92bf0c9c29e478b8ace2e1a3c2ce111c322dec46682b70a161cd66fc88c28deb0d7c39a46b5929a142c410430789de112428383070e651ace0f284170c1a1b1c359443d887a2dd22c7cda3023e37e4701443d8dee10f22a0c54113b103c607980f10cf50c1e0c483068aeb08c40be868b02721a5429c80050a8e07bc29881cc8a7721042fe89190f0914c6364857489773c9478a8ec90e460e342f78f991dba210448c8f2d1e7e1ea417980210f361ad44688ee71da21e2c4104465841e084c29d85fa81f703ec232437d81e6257a147c14d0389090e5c48a270ed9087e5c1860d0c0e0a3c10f86f50b1d06d60d983b8810713dc0da8b8110d2090c5c486b70eb2020a121cb81170613e41648531048612ec1ce4083970221a45c182c90d6e167c08783d507a218b4315837d0106072a1b6c0cf01a6035c1b6408381060dd235bc59d057207e4149459f90d20c7435b84230b3d19a6076842f0cd1231625c8fe48553063c46241ff9a5a047c6fc8e031c322de40ff82a913bb145c13949cb9e5e01fa4d2c3bd05fd166e6dc8b770fc6132c2cd47d5915e117a365c6cb082e1b340f246dd92321b743ea49878bfa1e167968785045523ae70c894c91cb3cb42f88f3f095e1ea4475476b885e1daa3b4c2c9064901fe7c48b8300fe18143cd8f411f1a23921cfce3b16ee2dd410b8227119214644a6431d87461da41cf81f913fa21a4338431986322e02131c231110a098a11ac31d171108be6e68dcf045e08d411149838de2088a498c869126125f638b8dfb133125c65bf83130e6919ee434867a92c31b24306866e91ff10bc47f48b596f21f2c2e04657911201ba0a4c6ff07310436593814880ff043432b407d80fe01f40f4485d8b5a230c3788658901f2dfc560885c8cab167c2ab865502bd1f4e283880e837706ec0e48b75116a2dda3cacb7d16ee02043e983ca81bf037c3ca48a596fe0c4c3f847039712260c38145ed92a21d9c2f6447b8c8e070c5bb888b0c6a11ec5ba485f856628846d2482785c6152c21988268fc736e442f47d192321f543b3c7671dcd182605a822489a32e044c08608847709b4268823a8b37232404e84f48ad7166c4c58598887b2dd4554856a85fb031c06487df13350a5e11882910021097609f8a0e801b2e042b38b890fc6311c4bd897f130215bc5be857106260fec29e829705fa2dec05a829b0ace2e242b78b7d036614343e8805f0866153c5738547001a097429b89a5009214e423382870c7e1a9217ec55f0f962de214bc56717122e043f187d10ade2df42b8831307f614f45bd829b188e25fc4c081b30a1a017c21984e713a205745c188cb12c22b9c2a38b79052e16d44b888a505fa10f410449618eda2de21fdc455144e0fea3f1cb790ade2df45c085128fa30d941bd8b790fa22e1c5c085128fa32df42b78b8685670acc46f87d10fc61fda454c8a916ed25366fc8b7910421bf42848e1111851b0e3de86c29203289c5028b88918f3d1c20e85eb071a17bc25785fd0b8a078c2e384c71f663e8c3bd87a91e7e3cb448c884112723b24410840b1c32380c46f8dc309ba252468a47579706231c3ab48ad88621eee5bf8b7713d21cd202bc05716ed0f2646f867f023d00861ae88ad00410b5e1c787ba802f10ac00b82d70791015e1ea83d100ad239e215830111f90fae15183eb0abd15ce461867f0b59087629c81cb043a15ca459c6070c9619c2452c29b016a036409d45cd85361732103cb770432081a153c8670c861e640dd82a691371be443c438190ea0e02142c05f050922665c0836507c6191402a81ca90c71f2c2b384e1012d00ce0198b80823f047c46f87d10fc6249a42fc79f1b861f445108da5124d1b665ba8da30a3e1b6231cc4f51192369428f86391b45) (q (ReplayFast.packedGroup 6 0x369410b81b3124e232427985e500b602e45c48fe500e602e47f28b8900761e1c015804f00b636ec0058d2d0f3e370c1e482a105063b245ba82171b4a249c46484f30bca2e1c0d98231085e02c47dd8f4710d213c42e8807d04fa03a471d85890a3a0f9c07086770a1a2dfc27580dd1702107403a8b7b1c1e142470c84bb07fe0554089407397063e1c581807301d6036471d85891a2a0f9c0708723024e2e041b281671f3205ac51382430a8e14542a78b2710b22dec29c8529140e06d405e863680e72e245ba81b3007608c4217878710d205f44b8817f007610bc3458b7b02fa04e430889f501e201cc07d85a90fb21cf20bfcb8106ca16a442a89fd06fa028c21f857482cf0d940748b89036610bc05888110a0e062422c8b7b097a18a429b82d313aa10541ff8096824f03845c48b83160621a430889f501e20a7417a874d0cd6049c3f641558256121203acb75170e06cc294842f0b9a2e0405880e90a3a19dc27e84f1132e03642b183f900ea0b045f08537102e226206ecb8910d2268c38681270b8101f65ba84f1171206cc2178787046221a401d81390d1605f434a8b7b12e22c9c07f8b8106ca16a442a89fd06fa15d4105833b031e16843fc8663060a00141ec892f01ba170c193807d12c624c207fcb89141e1f6c4af80ff0b6902e62b38b86814708c43458b7b0d2a15d45938a2704160cec3fc818f0b3101ce5ba81b310d2184429984770c4a1b2415881cd02ba001429c85f680b72dd46968dbb170e06cc118842f01da1934325884b108e1a2c0be86951c762dec4b8887f1112016c005879f1b860f2415082831d922dd410b8da5124e232427985e507ce1e3c2f38ed10f2e17b45c381b309e217445f588c51f32383c5bd864b0c9a03b42178fbb170e3d1c1b985671712064c193895f164e157c5c08f1504862be457f87bf083a16a43e88f8907061c7c1c78d150be205a479284af125e3cb432e8f3f1a861ea437f802111ee0eba02dcb8300b6159c5c3405b9712189c2528b26809f2e1c5f5842f046221a401d805b1712059c02d802b085e2e1c3c38231007601cc1af807717020d940aa803b04622e1c015805b0f0e01cc1af804f00ee2e0420e8fe5171216fc7648dbb001634b43cf8dc307920a84141842f01623eec7a3886909d6028c4b4815316f6383c38b850909c62c9c2f280b904fa03a471d84c30a3a0f9c08989d1097638646fc8e02817315bc05c40a3805613ac01d8231170e016c3c3807306be013c03b8b8106ca10747f28b890b7e3b246dd800b1a5a1e7c6e183c905420a0c21780b11f763d1c43480a30a12138c593817f014600ec1188b870056016c3c3807306be013c03b8b8106ca16fc21780b50ffe202c345876b0b9a194426185630aca0fe4059852b067214dc10c82c10b3d05fe70787170bca15bc2b185651c76130c1f380b901d203641fc851d0226054470c84bb128a24dc4a1850d0772262c4c6821914e224b435382cb02fe057c2cf80f30cc505565bf87bb12e202ac1ea83f902aa263a0b3cb830dee2c0c554871d02ce2e0c5548b89046203b4326864b108e1a2c35d862704ea2dec404855e82cf224c51382430aaa15dc0ce8b2702d206645bd868b0ed624c42d8415580aa0e820a9cb8106ca2e1c1af842f016221a4345876b0b9a14a4074851d132e19dc27e856307f201d40418be10cf2226414786a682a337e4701411397120b5c1ff8326817316fc217803b0d2a0dcc2d481ef0ce2044c1be860708e611ba059cb89164e125c27e8083126216c40b881928147368c01584eb007608c45c3805b0f0e01cc1af804f00ee2e041b285bf1d9236ec0058d2d0f3e370c1e482a1050610bc0588f4710d22dec708889b016a1a2c3b585cd0bca19440748e3b0986162428e83e70ac615941fc808706721ccc059821901061a9c33c40879a2a2e041b2841d1fca2e242df8fbb170e21a428684fd0106350c33c893109ea1a9c2d883271c32028c22b826b0975020e5c0815302a205540e2853f047614d444c40778ca6268c07d80d90fb1013e2df8231085e02c45c388110b9e141c0c487f10ba210fc1a68b7b040213b434b887f0ade1594261804f171221c4305870d07ca1eda027cb8106ce086429b81ab02fa0dcc027817312560ff40e582cb12b60ab2039cb890b7e08c421780b1170e03b4326864b0d160dcc5bd887f11120c9c2718b2703261c7c2af800102d2110c57c8aff12d619b45518b9512aa1eea02dc567170d00ae270803b046210bc0588b870612016c5ba80410106159c5c484f703661e1c434802b0f0e36ec696879f1b860f24150805b1b4a249c5ba8217119213cc1188b870076159c7f28b8909ee06cc0208309085e02c47dd8f4710d20afc28e899713a21f1c7cc8b7f1dba13f42b785631c7612ac1f380730b12038403b8b8916ea13dc0d9842f160e144c3ed8a0f133e257c1bd862b064e2dec41185cd145214a42a389a080ef2e0478a841d1426102c16480d91a2a01d45bd8e0f0f1e142459385e71272090c1c68f891bf2230c4328ed30fa21fbc2f88f19095e3cbc2fa807f1f563eb40bb84d7152601da015cb83160601cc4498a2704860dec28a854f164e151c42c8b7b0a721bd42e68529041611a44a381cb031e0f34001802b11d2193a041cb8708b21b8a03bc35910f501d65c083651712) (ReplayFast.packedGroup 6 0x3d63c18ac10b96044203ec2bb17020d945c387b5081627f4323842f01da16a40cd8b89007608ec5bd8b270f96000c34f864d0c960c9c03f886916ea16fc271871f0d7e045c07a87b1101a05a40c9839b109e01f215dc19b17121f2c001886904162e1a13bcb89144e09da158cb8315521aaa13bc38f07d103765c486b10d5e0faa03fc19b17121f2c7f28b81083a3c547cc800316fe0d9421582b101da191c326864b0f8234b4473832716f61e7c5938b871f761ed418985a90ade09dc27086a513fa345471d824304661df40dd8dbb0bb2370c2f082f50792109c3a6807f056e04aa03fcec91c1e2dec28486471a5a1e7c36085d705861be438b83e707b60e3476f88411b761f2c34f864d0c960c9c7a38b751b4616fc271863b124e039c0b4844301c619b43a9878f12da373c06e807e825719ac065812b06d627141ad42b78b7e186c221863a8563066c5c487cb000621a41058b868337159c5c3411796f61ef443485bf134e06bc239811712c224d40cd42ad889e253211dc42f0475022e0dd81b3087901fe76f8b7f0dba17c47c484af17062dec45c86db1e323c9479785f500fe0a6446c8fab1052022c0ec42a99b860f2214fc5c310590a665bd8b2f0c910a3e06a8a30851b213c22b863a84fb2a8c2234275851a0d22135c7cb171108ee14d868a81c33844070421f89ea19fc464420d856638445bd80e30339082e270856f0b15074e10681ca836b23240894003970e000c3e585671711067670c80fa832b14dc08181aa83132e2419384e305ad05fe5c484d906c604ac1c74019803219ca0bec86916862bfc38e416793e225544954165970225ec18c41279272049c3c741559706232c4b9401982ca00620a9c9f107ed05460e582bb0a6d051646888b910ee03720a0cb7f062622b209cc0ed04fa1622098c1dd03a6082a093cdf91c05044e7088e190e6a0ada07fc9390db903ee410850b1299021e708808716f503ce477886481e33b4404f40e391921a4427a40e1919223aa055c1ed106205041c7407d8fd2164a00cca7d14fe06641558612802710bc00c80ab002604c202acb8106ca191421784bd040201f40e54013802601541f140dd895a1bfa05cc6310a6d02ce21780b50ca219a42c440a38e1a1cba04fc7970fa1021e6fc860f0d69000e001869880eb3eac7d687cd082e2a3c35640739fca3c545c08f191e5e1c042fa87a91f120bcc0108097075d013e1c784d880572e2438689a2800713845c3804f062e038c043802b00761e1c5c1807300ea03640d9842f046221a4001803b0f0e2e1c02780e3010e00ac0398869062e01d40758589046202e42b3812680072e041b280030ace2e1a001cb8902ce2c0c4b382431386153c2a38b2712ba2dec37a85390b9a14a449e820b05b2072c0c7815f0006087a03bc5bf14461c1203acb83085e08c401d868b0d2a159c5bd80750ace2e2401d8231085e1a2c5bd878703661eec09c83650b52028c42a8563087e027c23283ff10c501d65c084e117122e0c2168109046901ce0d980b28057138401d8787170e00ac02780e3010e06cc18b85cf01663b246dd800b1a5a1e7c6e183c905420a0c118842f01623eec7a3886900e609f40748e3b0b121474161867713a2159c5bf8b891fca23e427580dd1702107403a803b04622e1c015804f01c6021c0d984f1062e173c3c380b300e60364434827d0b1210bc05880e90a3a159c06e8b811e2a27445bf84eb11f23f945c48edd08023b246dd800b1a5a1e7c6e183c905420a0c71d82c31f32085c7dd85bf0e0a054c303893116f6383c38b867102ca03cc2848889164e0ffc1f389fb00b6090c7928f891bf2231a03ac07502a22dec70787171c3214241f384bb07fe244c242407380761e1c5c3804f01c6021c0d983170b9e02cc278842f046221a409c868b025e1a542b383730f762dec5c4893d164e07bc039807701fd01ce5c085a90ade14c41be8589039a0a7400282f500e61d343fc8a350cd616fc07840b3862e10bc11880ed0c962124423868b0d2a159c3dd8b7b17121afc59383270f7e157a043c04f01c62e1c4348b750ace2e240898b870076013c2b38b890ade13845ba85bf062e10bc3c3823110d2038405c835f0a862e0407883f9028a2e1c01d802b009e038c2b78e3b0f0e36ec696879f1b860f241508da310d208c45ba85bf09c2159c070835f1712150c05c8b8101e20fe406c815109e60f9c1b28ec900160a0c16185650ac63d1c4a084eb0d7e181c49880f3010e001432284230709021e06c893104622e1c05c8b8101f634b46dd879f1b860f240a8841d06be3f945c4842f1f76021c28483ff09763864707880b0b9a0b640598200810f2e1c05c8b8101f603641af8d2d1b761e7c6e183c9085e2dec70885cd05b2021c10041458dea0cd400c80ab07c601540984113970610f437b8aa916061cfc35d80c9018103ee0c482d10a6d03c618b842f06e61eec2d48a230d7d03865c48317046210bc0588b8701da192c3458b7b01c22dd427140e18e3e1afc000896b0f75013e270804e817316fc4fa86530cf603640a240a3836610bc3c388690076215405189fd06f901f644c89ac80e702dc05582a90b31016e7d58fad0f9a1acc54782aa809f00ac76487871b76002c696879f1b860f241508283085e3eec5c38f47046221a401d804f16ea))))) (q (q (q (ReplayFast.packedGroup 6 0x8cc13988211c3237e470140b1970e13c414d842f0366143402f87c1016203a428e851a81672dfc10a850d00be114c4e78561016500be1b4802f1706138412b402f86b621a4017864709c211c2017c42f05aa16fc1ad84e306d23f941b18b271d921f2c7a38d1509ba38ec5c3857117d615942b186c30986095c7dd8dbb1f12370c11d81dd01da192c38f8373064e064c0b781690886157c3368aaf15462be4017835b06d22e1c2b887cb164e0b5426181dd0c960c9c2af8af90326138c38f816f17d610bc076837302d219b42df84431c763b2468a84dd0d821b0c6dd8dc304761be414182c304ae3e247dd8d2d1fca0d8c5c0841d1e2a3d1c792850d00be1f0438b83e70e460e342f784af03fa2abc0d9875d0c361fd414a8889034605020fecda30fee038c136402f96fe3b742758955005e1f2c3ae861b057e2224151402f9b460ba46e7802f0ea6222435241dd9c763b2468a84dd0d820b545c385710d8636ec6e1823b0df20a0c161836904ae3e241ad8fbb0ac615946968fe506c62e0420e8f151f321f2c7a388691e4a0d9c3cc89c705e20b541ad8b870ae205d43e581c31c763b2468a84dd0d821b0c6dd8dc304761be414182c306d2095c7c48fbb17d610bc6968fe506c62e041b2841d1e2a3d1c4348f250a1a017c39385b70162096c4e881dd102a07f212dcda30fee038c27983e70e460e342f784af04da096c01842f196fe3b7427585eb071a17bc25782f11b461fdc17480e314021ee427984a707ce14ea178c4eb1f121074764803b1f323c943aa875d02fa016c2fe822b1f663e8c3bd87a91e7e3cb448c884107ce37e44cc405b8b7e016c0f289590d9a1602174cb81083a3c9478a84dd0d821be414182c30bd60e342f784af1a5a3e643fb80e309e60f9c174426d9702107478a8ec91f323c94136878f14021ee407884a7130d0b561ad886905aa191c270847085ab0d8c5c08b8706ca0dac3da8405081a192c32680ed1f7610bc71d8ec91a2a13743608da505661be414182c316ea06cc10b83691fca107478a835b164e1f2c7a38f250ae2159412b81931f120b542b888850e260f2c352877f02e10b566dd87f704da232414d87c113e613cc0a08edd07ce13ac2f5838d0bde2454178426d970210747928f151d92137436082b30df20a0c161871707ce1c8c1c685ef095e383c6968f990fee23243c78ed101e23cb479f87a904da0084378879b0dfe0b521b5c35b06ce3eec6968e3b1d92345426e86c11b4a0acc37c828305862dd410b83691fca0d8c5c0841d1e2a2c9c7cc87cb1e8e21a45c38f250ae2082c2b285630a92095c1188dbb1f121fdc46484f307ce1c8c1c685ef095e01545bf8edd09d60ba642089191e5a3cfc3d4877b00423e8c3cd860303ee08ac4688fb31dce3eac2468ed102ee185202acdbb170e2fac2b88fbb1a5a2dd40d982171b4a3f945c08f990f96143418889d107f6017c22985270abe015429b8aff15f21f043c782e886d3159c5c34367968a195a1b1c35b0b6a242c270811086b72e1c2b38b8885e33e245c0841d1e2a210448c8f2d1e7e0b3c7dd8b75170613c47c485d11f3217f41158fb31f461dec17881f711a23b9c1cf8ed0866b0cd45bf43599042132c28b823304e508061b488350a8100c6286805f08660a6c10083b90b9a00c4460428f8c8e034c14743539e4a18841388f2c86633c942f985ef1e5a107478980f084e31e843b387aa8467350c3678d4083b32a4c26b8a91095a07642de41459c1e2dec45c88d1028a1bfc069823284db34b47078b7b1e4a1ea4010877b0f363e8c0fb860311ee08ac37f83311f6502ee05d826d04e216921a0c5e706320e34472433b885e02d414d89f310da03b40af4339943a0e6219ac32110b60732198c517112d0c962088850863b350c6a085170d9e1c2a18ccedd16fe24e414e4301860e2e02056cb8100d2149405683d50789011e18080470682102c16485e906490c5e4b787c0860f0ddc1bd89a2860b0cbc17c843711c10bd606c88fe825b04b42fd42e99702107478a8e0f16f63c94207840b1a2a3b240788ed11e5a3cfc3d480210ef61e6c7d181f70c0623dc11586ff1f661f3401b42dd8d9e073a16ac8f703ed0b4e7698ee705d10afe4308976819b033441442bb86ca10bc2fd42b783620e62152c7a90ef61b5c129c1f7103d037e71382531c49006e00e801b01bd033606680cf0721035e06a80d707210a76275891885332e1c28384490ced095e5c48b27048508ee4bc82b283df0a6434a81ee84671bc447a41a9899603820cdc25704b622a207ac8c909ea132c6d28dbb10ce1b52038c4c9073100ee01d807101ea03b4323864d0c9613840cd8567170d066e5c4895f04762dea095cb89164a201208bcb890223283c4af40f5800621a403e8b8680ff2e0c51581a880fb159c135820a80e3000c0cd8b890f9601fc15d864d0c960c9c01d864701da08ec5bd8b2701ea2e1c5c0807d0ade38ec10b83650f6a102c4fe84e10d4a08cc15b8fbb16f62e24326864b064e2c9c2528f891e8e2e0420e8f1506ca1ed42058ec90a12191c696879f0d82383c2eb82c31b76370c46f86f90e2e0f9c391838d1b4a249c464878f01e217c42578ed10f9608cc21780ed0b52345434f8fe500e2178417a84270e9a04aa038c29d01a212b42d786ff1bf201c41528f191395) (q (ReplayFast.packedGroup 6 0x1f2c3ac86b681133b4c3f7881a81073e242758b8706120d94205874b1e4a085c3aa875d02fa37e402d88c680ab00042178b87061201fc5c088fd01ca03a428e886906b61f2c1b2840b0e96152468a84dd1b76370c11d86f90ac615942b38fe5083a3c546968f991e8e38ec7928b751b4a12ac10b87f7119213cc1f3805516f6384407080b10bce3b7418c838d1e5a17bc79f87a905e63eec33b802109fa1e6c0fb82d30992350c0418d4080ab38ec68a84dd06b61f2c4348b8700020c245c0836508161d2c2a48dbb1b8608ec37c8b75042e36943fb88c909e60f9c255842f11fa070c2b185650436159c7f2841d1e2a34b47a38f250a12095c1b38f891bf20e7c2f3838d0bde12bc0448f89164e0152044c0890952230c6a18d411c1e046c08e80830a520b6427e819b012502265c0841d1e2a3e644328ed3013e3cb479f87a90fde07dc3cd8fbb004101fe000835b0f9621a430889f50b6a01fc2da835b1216044203fcb7b04b601fc5c38b7503661844434833b016a0c1c2da8b07085e1f2c2778845141e0c9c3ea8a290a8e0f1c01780ed0f6a04dc191853903cd01fe5c18a2703d61f5458f88af141e00ac053815500fe24940cc866e805f27d430888690ec211dc07e892102f6014441f400189c20224323835b00022e0c513802f1d921f2c7a388691c7618bc45e858b112202cc0458aa90aee05f40a9880081172e0468a84dd1b76370c11d87cf11360f9c3918b7b17062c0c3e588cf0c8e21a41338b87011605ac7c38f2516ea369410b87f701c23b443cb85ed066212bc085880306a607dc3d4879b0ef608842b38fe48167191c5c18a270f9627d446581eb0faa14cc2b484448113138471d802f1a2a1374696835b00022e0c5818a2701121d5c554830f095a06fc11d87cf1d92226c1f387230eb62e041b28229117e2dec05a842f170e21a4045816b1f0e3e643e58f47119e26944ae80931b7600c411184cb01c23eec31b85671fc90226270802f16f60d6c0008b8316061f2c4678e3b1a2a13746d282b30f9e3b2444d83e70e462dd410b80b5085e2e1c434808b02d63e1c7cc8f471e4a159c2b285631fca224c1bd83c702822e0c5c3856704862c6458f88931fca2fac58187cb119e10bc696816b144e3e1c7cc8d150b6a232c0f586e5011215a40ea8dbb006e0c5c30a80b282832e0478a841d04320e342f784af0bfa05045bf8edd09d6210448c8f2d1e7e1ea43bd8fa31f663eec115414185360d6c4348b870f8227bc2db40b39f7618da000c4e101660d6c3e5816f005e2dec5c3847b17d615942b186470c8626e45c0836510d210bc344815f12620f7423789fd06e6000435381250a6e08640c3872882170d94215890504122302059c4e106b600bc0b78b7b016a0a6c3e584c304b62e0420e8f251c76345426e80b31b460acc3e78ec911360f9c3918f15071a17bc2178d2d0b7e00ec7cc8f4710d22e1c2b38beb1fca3eec0a080ed0c960dcc46a828512c22dfc76e84eb108224647968f3f0f520bcc010879b03ee23447738ed1041a1fdc1628dbb04660a041f98ac1021505061ad816f1f762e1c2b38fe5005e2dec14d87cb0986096c5c0841d1e4a38ec68a84dd0166368c15987cf1d92226c1f387231e2a0e342f78d2d1f323d1c4348549038636ec3fb820d1da203c47968f3f0f520bcc010879b03ee004c27588d11dce3b743e089cf062214da085c6bf0669004e5bf805f17d610bc0a0802d07f2004a059c4e1170e21a41ad87cb005e2dec27880b309d602c40b784c31f7610bc2df8ec900763d1c68a8e3b0ace2fac7f281dd03fa03b4325837311aa0c9c4b082151b76185c1f98ac1111a1e04440871f0d7e235c1ca810b05f2056c53a425b897207720adc47312aa0a8c0ad421596f627cc5c0841d1e2a02c476e82171a5a38447cc84dd1e4a370c11d889b0f9e0f9c2f58841071a24642f78f2d1e7e1ea417980210f3607dc4688ee71da20384265823304e6208470c8df91c0507f61ad802f02de2dec3e584c303ba2e0420e8f151fca02c476e8b8710d213c405984eb1f76085c6968e111d923e647a38d1509ba38ec79285491b76370c11d889b0f9e0f9c2f58841071a24642f78f2d1e7e1ea417980210f3607dc4688ee71da203842658517046609cc4108e191bf2380a0eec6110e5600aa0b7c16f051e191c71d802f1a2a13746d282b30f9e3b2444d83e70e462e1c5ba821716f60d6c3e58f4710d215c42b3827917d6082c31788bd1fca224403a8dbb0fee038476887970bda0cc47dd8ed10c8e2e1c0d98f990f9621a4792842f0d1202d40af861117023c5420e836501e23cb479f87a905e617f4010822b0f363ecc0fb8fa30ef63e2458188cf078e257431686f50b6e1e420b7cd2d1c7600bc68a84dd1b4a0acc3e78ec911360f9c3918b8716ea13c410b8e1116f63e641ad87cb1e8e21a479285710ace3f9405984eb01623b74420895102de2e1c43487cb16f62dd42788571016613ac68a84dd1b4a0acc3e78ec911360f9c39180b11dba21044a885671fca2fac21782171c223e647a38f250c2216d42898307141e0cec04483271b76208c7dd87f70a8e03844778ed106623b9c46883530f520bcc010879b0fc20e644328df9118505be5c08f15083a24642f78f2d1e7e1ea41798fbb00421e6c0fb88d11dce3b4407082c50a2e) (ReplayFast.packedGroup 6 0x191c321823110d211c45bd854b0aca007c0e186e1112218bc26183650b7e00e4009886906b6191c3e585890032150c261800105321d743ac803d006100e601c85d109de0574276817d04321ae45bf856711f2235c0b3832707d6255c01f404789de174201fcab70af900f658186ba803313845ba801916f6004c000818d0a962e1c0d983650c8e141c1ad87cb10d2152414d84bf1152278c096403180020a645c1401980261384225401386b61f2c43480131706006401883bb170100c600c835b00262e0c581842f170e000428387cb06ca00f42708030807b2dec2a5818d053602d4170825f0d7a1bec07c80530616223c2e6403997061bdc58188691552069c34b86ba8063004c5c18b870ace095a016c9fd00ed00864fe840b11f20e5a00cc4e100422e1c5ba81b306b6004c5c18b030002229421785070f9621a41b2801901da193432587b50c4e27f4205840d080a1534232802d170e004c5c1856704ad00b65bd8565053602d446a88190b4e1bec046806307a6023c04281f305720eac5c981e90cbe1bbc29183510d7e1402010c35b00262e045c183330b6a1ecc386401986ca10bc0008835170e2dd41ad801317061f2c43485490b1608c410089d90a9e090a009c4e106b6004c326864b064e12e40768019170e00841848a1308422e02010c35b0002006400980ed0c9a2e1c22488a5085e00842df835b0c9a192c19384b900021f2c5c38b2709c6064c3f5855f0e3e1afc0b487b515fe27f4497839502e625542e881c902460afc44483ea80432dec2a5818d0aca0a6c05a88d513e602a437d825b07fa023c5c0836510321ed42d380bb010a10141c3838909d21222009c00106b61f2c5c3803109c200847f280190ca62e041b2841d1e2a38ec68a84dd0d82004c6d182b30df20a0c76482c306b63eec69680010f963d1c4348b871e4a070c2a485d11b7613b43fb80e309e60f9c391838d0bde00b45bd878f04ae00e41ad87cb10d215245c381c302ea10bc00082e306260a9c02f85b7067a060c250803c80733b447c48797100612bc1a982a4806313bc27081c30ba100b61b2842f0a0e06342b280b5040e169a010c567170d0066000829916e9004e14c800189c2000401d8f9906b61f2c4348e3b170e004c323847108f618bc45e858b16f608c400c8b811e2a00e41ad803b0002004c3e586470c5e21a42c5847116f6006445e88910462259401084c3006216fc5c082c908160d943e58b8708f6191c18488690a1a10ac2b288e70c32158c22a8057015a1ba435383a10846149c0af8671007e155c32a8b190d6227ec4918917055614743a7845d00ba078455b802c80632dfc05886890d3600c41ee402180022e1c1ad803b00261f2c323862f10d2162c2388b7b00322e0445e823108f62dd40108b7f08160d9411883090d121a6c509804101ca04940af85630a3a14a4353833f09f6061c05c837880732e0c5138b03119e011c11480390561011e5c1816b1f0e107468a84dd1b76370c11d889b07ce1f3c5bd8b871e8e3c945ba8da5042e042c3fb80e11f760d042b38fe4807324743304031922e0cba017c4dd1b8608ec265821f033900865c082c90612011c104810b07de0fec29240198f962e1c23d864710d2184458389f50b6a0c1c4dc80b30ec214cc23b83df16ea13bc48d890d0d0e079c193832f041e084c514842b005e1182009cb8700020c241ad87cb1a2a1374434842f00fe2e0478a83650816159c47e874b1fca22540e185491b76370c11d80191a2a13741ad87cb10d22e1c000830900fe2e041b2840b0e9615246dd8dc30476070c2b18565085e23f444a821b01ca03a42fc85671fca107478a8d2d00763e647a38e3b1e4a13bc16480130a3a13ac02a84c30e663eec30c849709fa3b740188b8710d20004184807f17020d6c3e5842f11fa17e407280e90a3a13bc02a873309fa0d94205874b038618647dd85bf0436152400982c91a2a13743608dbb1b8608ec37c82830ac6159444a85671fca107478a8d2d00763e647a38e3b1e4a095c1b389c71f1200843ff859f07a20f4c1ea87fd044603d427983e705ca022c6d186150682225c1a4860d067500865c38b810ace095c7c485091dba21a418487cb085e23f42fc80e501d21474277873309fa13ac26e8dc304761be42b185651fca107478a8f471e4a383c41587170bd60f9c1c685ef095e020c6d1858f024e1e3c48c83411e5a3eac7d68f3f152213540bb87a9113e1bfc2d78089004100c65bd8e1111361f3c05a83e70bd60e342f78031033e02c408e8b7b016a2e1c1848b810ac6159443487cb085e23f42fc856708160d9478a875d00722c0c4678243098a0c1458c81c5000e289201cc8690f9610bc5c3830911fa22541b2840b0bf2022c0b08f890eba05f43aa821709ba370c11d889b07ce1f3c7088b7b1dba158c2b285671fca1d2c20e8f471e4a020c02d803906821ff40d4411d9b461fdc10683191e5a3cfc3d482f300421e6c0fb82d3023a3eac7d68a9109aa05dc08d411d86823e2458188cf04861bdc55483051632124c0b18a24806311fc1bc88d700ed00665c18f8704ae289c581816b04862dec5148b1f0a8e25740188223023a08a45548577123a006208ece3b09ba226c1f387cf083a3e647a38f251b4a1fdc7dd80e10681046e44f84c8816323e448480768117))) (q (ReplayFast.packedGroup 6 0x2424338411f823e380c68a8e1910421bf406f81a8819b3c647c485f1095e3e645c1813d025a0334253415796f61f5c5bb8b7b110a055a0fac0db01c506766a18d41095a1b440ce40d59f12137406d819913320f9c2e98e031c3220842f3838d1dbe022c08484af1706199c3d4886b0c02049c06e8f8d03c61e740638f29098e3c647d980d5117107ce78a8b811f122e0c0b18fad1526135c50a85f1095e04b209fc7d7110a1a92096cf891706240c30287a90f3a21ac7c681278c021a74096411d9da2199c77387a911a21b7c08e409f9f1206647018e191042137406d899907ce3b4c04f85d30bce0e347928109095e1e5c7cc8b831b722ddc76f88b91e320d4c093813f04d2280448341ef908608920f5c3b704fa2e520f4c37b12f620da0a7c14f1725079e6dc8b771a2a2dd46d287f7013904762f8879d095e047206bcd431a821bc436488f481ab3eac246886502ee187a04ec8c3013a035200dc01b01ae1e9a0f0ca090ab9049e7928f191e523e647c48b83127e177c435860101ba078c06384c71f661a747d58fad1f1a135c5498751024d05ce0b98f188387153c2a2845e80c32dec05a80610385060e7cc8f8910d62e0c38584a70f3a3ecc7c68f8917063e642538182823b3e3408e41dd852203ac4eb41b19a5a345433380ff1e523c64169831d0361072628b81b0838b232c554899c81ab345406a88c2838714dc4eb41bf893e0f0a06ac6810b5a217406a84ac827721bc39d85bf1552048c4cd84350dda1dba08ec11d024b049409d41a9895a16b20d3c8d7064e0436560810c833f1cec44286a4833b1b4c22e419b82c62e020ccc4dd10bd06365c48b291009061e150887883073e7c08884da82fb3c4c014416182c2054e792841d02a505ee5c48b29071e154a0bcc17905ed05d63e18b270fa904de2f888d1095e17f478c80dd120604da0b9c2d30031054e2f78152826f078c3d48136825b0374096416f90d63ecc26385f10f3a12bc7c681251f3e0baa0aec15d056505a646189830ae5054e257815282c7107409ec5f112060b3c09e413b81ba04ea096c12d03c505861f3802882bb19fc2bc415b80022e1c0ad815d12f6144a0aecb870ace2e220adcb81170e252a0aacfad00e504de435813682a7199c09e41419f1a042a09fc1091e5212bc07f813d8bfa1ea406e886b0277078c09bcfb3025b131c06341279e760b9a092c35d0bfd04761ae8fa482231dec2ff410b8ef63e92084cf2d0be503fe7968f4081eb1b042eb40e38d820a0a005c00b050503767f285c481933f942e440c79fca171a061c3eb17110306426828c8177257c5c440b985da2e22059c2d7171100fe3e4803e80ff01fc5be40b186ce2df2023c047170d02b608f80e2810f021c5bc4017803a005a054c2fd16f9029e06380c28027193400940978d862df2046c0c5014d022e07f831881130acc27a408596f62cbc0f7408389f21da200ccec9003101fe5a288910b1501de5bf8a0b06f101765bf8a0b0af5016e6d2811f044e34b41df83ec80af2e245948a3680ab2e243e5809680a71cb441e404589c2159c121403f8c960bea01ec8730d8e1b2a01cc5bb05b900c65838932805b08cc0ff4001970e15bc00040138e8207d2006c4490a960b6c25b87d28007234c4a9827e8003000c5c08001081e2e1c1b289488007000c0168013170e15642708b7f0b0a27042b38a0e800713845c3800317020d94000840f1291000e0168647002600e44658a27001a15a43e5802d16061f5458f8b19060e000c4678b87000218bc24a829b016a036421788690c221c9401883c70b52014423a400d970e0004009830716ea06cc5ba84f1001900e65c3800100722e041b2840f129100e65c38b75170613c400081b300260c1c006c00d129100c605a813f00a60364217813a805b13845c38001000602d414d80d9034a10bc2d48b81060e252408240299d922dfc76e84eb123d000e5c380031702000420783651291000e0098029143200a45c384e116f6000c0098567160e1f2c5f5802d069a0d7c4b3897f09c61c7a016c029005a2e1c009856709c22c1c3e584c30d2e1c344b3402d97062e1c27881b30ba2000a014c001170e004c5bd8beb085e03641b88b8100522e1c0018b75036613c42e8402997060424199400d8fb6229a001cb7b09c2112c5bd84e1000600045c380130ace1f2c21780d90b522e0408884c2800713840008b8700060c2419283650601000e71d8d2d0f3e369408f86f90e2e0f9c4158b75042e00042708b7b170e004c2b382571f122e0c7f28b271f321f2c76487231e8e00a421780d90b522e0428988231f7600344bf8a350c6e1e3c001871e805310bc06c813d16f63eac7d688970692135426b825d104a0bd411885a280333b4440140139712159c5c34003823e232449388331b7500060018b81000226e4009400186b6000c5c08b0700022dd44fa801909a2232c14c8b8280330d6c0018b81160e184400987cb0b6a00cc270874280071384434801906b61f2c26180130c8e00c4064802d170e070c000847116f6007c3218231061a1b840148891000626e449880770d0e27ec01c8b870a0e2dec2a58565031a191c3e581c306ca11242e884ed04321ae41d08b7f008a0ff4258826106f22adc531856701b900e65c18b03018100c6009801906b627045c380010f96) (q (ReplayFast.packedGroup 6 0x2e0c2788313086215bc3e588690a0a112416f84cd131224a42708139024608c440981bd036e18f417b889d13220e4c0574015802a07ba054c01d170215bc71d8f1516f6076410c801116f23e245c18ec91a2a13745ba8da30db2147c44d87cf07ce1c8c1c68fbb02763e640548db90fee0384078814b0ade00745ba81d904322de45c483f30e761f2c270804e8297138400fc365016a15bc5c4801f1e8e1cc430b815301da08c47d58fad091a15942b189d7034a109426989ab115502a65c48b7507e61cec3e5800109c2013e5c484c30152013a09dc1d9171208645bc8b810ade00745ba873b16f61f2c41384e1024b2e2426180a907e6013a00ec313170215bc5bd81d9171208640088b790f962e0c5bb89cf0002143414d805f024a13c4101890509c206cc45489d10b6e2c940c7845508a205bc4d48a6f0a2a20c41b785371322065c57f8af913fa007429b87cb10d2191c03f88f30d5207e40e7889d053d00760ca801d03ae1e92092c1d9043200445bc8b7b0ade2ddc5c18b75024a00042b78b890f96191c27080a2824b02dc07687c0816f2e243e584e109862ddc02f829b0a1a00044e78431062621a403e87270a860604059838f08aa0c9c303831f02be02dc34a814b10da10040a840a397120efc2a189c10ebe28cc059401183b22e2410c801116f22c9c022408d971213842b78023811a27b2008c13b043207645c48b7910d21f2c581800116ee07145bf848f043e2dec0ec8b89043204ec5bc800116ee07145bf8fbb1dba3b2468a84dd0022369415986f901c6226c2f284eb0bd6123c6dc87f70f963c945ba8f4706ca37e4701824506ca2dec05a842f043204ec5bc800116ee07145bf848f03b22e242d383d700461ecc05140238276004410c8b79000210bc1b28b7b0a9602d42d383d3079e0cac2b281d917122ddc3e58b750046128c24f8499047218cc14583ab0a3613840dc4023883a04ec79281c51a2a00446d282b309ba226c10c8b79000236e43fb842f06ca20d45bd854b0d7a088c0da8f150052199c5bf84eb1dba3b2437c80e30bca17ac42089510bde3d1c3d482f303b2178c7dd8023027608645bc800116ee21a4323888b00f9008e0928023029d09167cc816b144e0ef40898841048a2dfc2b781c8848b254476880190662091210fcb81043e184437787ec8227384470c88cd089a044a122c3530f520bcc092881b13ea184438687ad0d420f5c2a788ec83932ddc5608e3b10d2384438380e11c32373c3428681039a34b414782450ee216420e2c13b04322de40008b7703b22e2458181c516f600446d28d15027608645bc80011b721fdc5bb81d917122c0c3e58ec909ba0acc37c80e3113617947088f2516ea3d1c20e856f002e209c71d8f9907ce05ac1de87231bf2380c70c87071da21e5c2f685ef09c2259c41988bd13da192c3268d2d12fe079c78a8fbb02cd07165c083330c2216d44c080330779059e078807311ee035c079413b843213840ec8b8916f21f2c5818515120102465bf8da516ea1fdc1628db90de2145c286805f01220a6c0e9411f877a09da068ce111a2a36941598e031c322dec5ba88210e0e047c16280d113b903965c48b030f9613842b78515141a20ca02acb8912f613843db402d919a37e422740239a5a384468a87f71bf2230c5bd802d08c5004610c81d9171216fc4378aa904b61cec217805502ce2dfc24781c517020d94270856f17d604fc0e480a902762dec0658021016a1ed42018011052e0394074871b0045059e189842f0432096c55485bf03b22e24270856d02ce03b438f83730886224c5bc416784b608642b781d917121384437882f16f1008e440888d144e2b0435f883d02ce22fc46b802312ae24b202ac21904b61cec0ec8b890ade1384054825f0c9a01545bc425f8432096c0ec8b890ade1384437882f16f104ee1d4813a84bb0c4c3c4850d0f0226a4537425b84322ddc12d800116f1096e10c81d917122c940228b7884a731342a841c993f621f2092c8dd09c2049206bcd2d14020722044c03d039e16ec044401b9d92345448c80d7003502260e785c3082e129c30682130de619d200dc4dd05661be404484f307ce03c448c801b0c2908ee68a8359055908ae0448e188453038434942279dce04da110c389070e121a10fcb810e1a0cca10dc0e1023908665be856f170d04de48c813682cb2dec3de88250c3a017c2b540fd9702059430889f501f9085614789e6841f219422684c8841b0ffc27182098c7606bc35f8640840f1f2c5bd88850d3d05965c089f502c9062e4a98321031622da0ecc567170d06e60dc81bb0245073668a81990b3623246a18d410de21b2432c41a99c321c1a0b7cb770536017c4d481a8828b0e045ba41339f122e0420e85ef095e199c3d4886b0c023b247688e0f16f62e0c78a8d151dbe3b9c0a28f1910363ca4157816f05de3eac7d681d90bbd02be0578095044a0d2a01cc00516f61ef409980850a6200e40e642018c0a274a0ffc41d1205079620e85f082af18fc0ab40078882001c0f241838f52060a0fec7df130a156a0fbc40b05ee100a0c1cf29030506562868313032a11443e3401d853606cc5c1850d13d2074c00e82c708fa0e943b281a9893608b20a7c0191035049e093801904a50476045811c829b3eac7d6848d112e134c0a6814e827b) (ReplayFast.packedGroup 6 0xa240cb8abd006e185400c80730882225c21782cc805b1e3c00c8beb0aca158c14c8f99051201cc55e803d000e068c21789bf13620dcc2bf4005802a2dfc2758edd1a2a13745bb8dbb02ba1be40718ec900de086400b856f1c760b0c2f5864d0c96191c076821700222de400081d917121f2c5c18f4716f6061c1f3884112a22c94193899f0fd62e0478a8fbb084a00a40f285650ac600145bb8510800b3e640168b7f09d63b7468a84dd02ba1be40718ec9058617ac0c383e7108225445bc8219000219340ec8b890f96192c4cf8f1500520c9c059845716f60a6c70886471a5a03b4434863b0dd619f43e2818f00aa00640178d430de2145c256865b000a072c132826f0b3901567cc899f170207947dd8b7b05362e0c039844111c6023c132402d9b4a1fdc070801900e63eac7d68441085e27cc16688aa802f13840088b7904322ddc00081d91712005c284809d164a015478a8b8100763e6403781b3042e345426e8dbb02ba1be4071801516fe13ac76e87cb1f123d1c7648fbb00e236943fb88c909e6179401685eb00520e342b780b1138e02f45bf81d904322de4000803b00e22e2446d87cb17063eac7d687cd151e0aac0448aff08b614544df8a5306f102f60b18f19073e0062038cb8907fe0624062820c802f076410c801116f22ddc0008b89013a2c9402a8f151f3201bc10b8d1509ba36ec0ae86f901c600545bf84eb1dba3e245c18f471d9238440c385e50bd60e34270856f0aca158c71d83e7108200a47dd801703b208645c4801116f21f2c5bb8001013a00ec270856f002a2dfc46d806f1706130c2a180b3071e115419384fb063e27241bc40179b4a1fdc46480e11c32006400b8f191a5a066c7d5848d03e605dc038409d96ee01bc0088299170501be5bb8b79043200040ec8b890f962dd403784e10ade130c03f864b031101fe5c487cb098600041ff818880bb062c02e406f9b7634546d187f716ea13745bb815d0df2038c0088b790432000400a8b7f09d63b747c48f4703b22e247648b7b1c22061c2f285eb00de34b405687851c3221044a884e10ade38ec07d8ed1003209c403f8b770a2101fe7cc8b251f7628dc78a8f19033636ec68a8da30fee2ddc26e815d030e00445bc8b7500de34b40568785002a3c5401481d904322dfc7dd8f9909d63b7476486f901c617942f5884112a238440008b831e8e3eac7d6807509aa2a4c5488019142e12b444f8f1903e60e646fc84fe80eb368c5ba8d151f563eb426a8a93152212b444f80bc80df2dd45bc821916ee00040ec8b890f96191c270856f0145005e5bb821703b22e240088b79043200041478647002a1f2c4348f8917063d1c764856f1c7601fc317894d1da2006413882991f322c9403a80551f763c5478c81631701005627081d9171208645bc801700de00542da8139027d005668a84dd00222de410c81d9002e01bc5c18b890862033427880f90002066437c80e31b723c943e58885037221a444a83131f123d1c7648b811e2a15bc04e831106ca38ec30b8123106615942b18fbb1a5a10941618da50e8a1d1c32587f713da073427983e70e460e340898f99034e2c9c389832703263b7c2af817102da210457f8af9092e2ae455f87730eca006c28d80371b9e054c22986151f56110409984d509ae0b341458015039504e63a2802a8227141426640f9910a2e243e5856f02461d143a389ed02f628ca066c7cb033e2dd2037c431002e0c4c0ec8b89043200445bc87cb17063d1c7648d1509ba2ddc6dd81390002143402f801d02ba2e0478a8b291a5a1be42b780e31c760b0c06681b309c2085c2b28563007203b4325864d1f760a643e38f9908aa26a40c485150fd602e46d28aff084a1c443fb842914de232427983e70e460e340378e0f02ca02143c7827507223b4407881e500e623dc05788d0819b13840ec821916f22ddc2b7801716ea2e2400087cb098602a43258188815f1bfc773819d157a3b7a037cb7705360954097403996ee2e2427081b3062610c4434856f00022ca400e805f0a1a1f2c037872704620ee43e3845508a611443f5853710aa27a409789fd0a72096401c40a997121f2c2618b7700020ffc0c4409d8c8e221c2b7806e803b191c4348b890f96221c105401784322de40ec80170b6a04e4270843116f62e243e588690ade02d41838833117a00ac51a80ed0e8a117c0e186a50a8e08c413189b713ae03e200bc4e103b22e2410c801116f22dec5c0801d015202bc7cc84310ade38ec78a8e110f963e245c18f471d92345426e8833117a03b469685650ac63eec00b8fbb03b22e2410c801116f22dec5c0801d015202bc2b787cb106619343258327117a34b40768e3b1e2a38447a38ec91a2a137459285150166115c57f8af90e8a0fcc396831500b6048c3f98edf01221f9c44d87cf0462223412e81cd022637e471384b50e46210404e80d1083a275c1c6891910ca3b443c680cc802f00041b28db9033210940c387cf07ce1c8c1c6814f1a2a13742b78e3b000206643e78db9030e0f9c391838d16f6005c5c487cb117a20cc07680af1f322e0c7088f890c2e007c11880f113ae23bc4108e191bf2380a0a7cda50fee073470c870701e2054c22082cd0516275c44b414b89c22dd409c85b502772e241f9802a82732e245bb800112f62c9427087b6815f)))) (q (q (ReplayFast.packedGroup 6 0x149c33b807b08a2017c14d816f1322119c3ba806504960904269835504220fc40e9401d8ade2de45be801b000a08dc5bd84e1003e158c2b28b8909c23c542b78e3b1d92345426e8b771b76057437c80e3058625f41f38723071a2df40258b8316f22dec00e805f086234b400d8b291c1e14347a383131702001411b81b3042e00e40b280ed0c9619347dd8677053211547cc836f017214544d48085031210943888aff0722369413a8a6f14e61fdc464878f1da203c40f2807311a202bc3c6401f96ea02a4261864b0311006e7a3804b1f122e0c5c48f1517022de400282371d92345426e8365085615bc5be8e3b10d200045bb8db903321be407182c300c23eec27085650ac620bc45e80ed0f6a34b42028827016a3e6400d806117022de42b78b7d00022ddc002823709c222f44138f991a5a3eec71d8ec91a2a13740cc86f901c60b0c6dc804b17063e2478a819f0a3e384444d83e70e460e346fc801f1c0601bc078401b9b4a1fdc03a8b75039a13cc1f38723071a01f45c088271f3202d46968f15000a3b241288247049e257440e8225112e210400d815280fb054c70881a901e101d622082cd0516053409a406f9c3208ea030cb790ade2df40008b7710d238ec5c0841d1e4a3d1c0258b8306262e2478a8005046e34545bd8e0f0a1222147dd84e10aca158c03e813f117a192c32681131a5a0f2c7cc81a71bf20352025c31317123c545c08b79000a08dc7648d1509ba3d1c6fc80db03ea012c5bb8db9033226642f2806110d21384072827b1e4a38ec41788bd083a0d9421583e701da192c3268d2d0e460dcc3138235071a1db42f7806f01ca2e041b28b8909c221a4417864b0c9a189c3b6854f05c61ce2037cf9902d60ef412b85470e3e039c5bd8e11072e079c6d280d11f763b440b340618ade2df2025cb8916f22c0c0028237009600042708515144d012e2b78b7c807f2e24129855a800b00145c3403783be0852002c4e1000900be5c08611160e27d456087cb040e13042ea811511a6220c574819114f500b65c48b7f170216143088b0713ea123c3e5886911b604ac4bd8a35064e0d842c1871f002200fc41d8911136a0ec200ac5bb0b2a041c42781ce8023161401a883c800b086400a8b7f000a123c5bc81d9009601d402581d9043200445bc8015000a00bc0308f251a2a137401681990df2038c6dc8b7f091e13ac76e8b890f9621a47c48b831e8e3b2420e8fbb006e25f42f285eb0ade38ec45e88330daa0f9c696864b1b4a21041e580bb0fee25440d38f15039a0ed40374075822e2e02037c78f023900de0308b890f962dfc24780370ade20cc32581a70795012e002821903b22e240088b79002a00bc0308205085e00b45bf848f0f962dec025801516fe13ac76e8ec91a2a137401681990df2038c6dc81870bca17ac0ec821900222de4002802f00c22dec01b8f99171208142178b83091e1f2c7c48f4706ca15bc71d88bd10660f9c076864b0f6a21042128327081a25440358f15005215947dd815308820b341458609112d012e5c0802b060e0d1451a845f0386151c037883300aa03b411882630c661824025406f96f610bc14881dd09161d22035c1c306fd01860358b89164a28dc5c08b7f11b62e0c2788ac1091e1f2c224856f1066192c19380b30e1e0184053406b97122dfc24787cb0e5a02cc519856f05fd01864ca8a7a805f001400a8b7f1a2a00b40cc8db90432123c0ec8b8900222de43e58f8917063d1c5ba851f0c6a04ec00b819f1e2a2dfc2758edd1d92345426e86f901c634b45ba8da30fee02b427985e50bd60e347928b81083a17bc25781d91f7606d401486670f5201845bd841d1e4a0ed4017811d1c760382030cf9902a621ac03a8126802f123c0f08016806f10bc5bf848f17121f2c43480b50a9600dc442889500c222140dc8b8309e211241b283c30a36169c42a8491044101865c08b89160e1f2c43488a3136e201c22f87b702521c3201bc54b016a10bc5bf848f17121f2c43480370a9602d42b2842f170613c422487cb13120d9416882bb0b4e0f3c2b78beb0ac622f441989df00c20e241c3828b0d1900de5c08b070c2215bc45e883301da192c01980cb0e8a048c118863304c6182401b40559702184458387cb1066048c3258745006500de09a81850fda01ac09481cb13660dec049402f8a9603ac2458838805b086400a8b7f000a123c0ec8b8900222de43e5800103c2005c01681b3170613c42e8402d8e5a02cc519856f05fd005e5c487cb10d22dd42df873b07e602cc1c78a33064e259c38f860715fe2be43bb867113e207aa002c4e1002a2dfc2758edd1a2a13745bb8dbb02ba1be40718ec900de086400b856f1c760b0c2f5864d0c9603b410b801116f200040ec8b890f962e0c7a380051652015c7dd8b811e2a0e34193818909b2145405c87eb1b4a2bfc57c8711084a1fdc46484f307ce00a40f2802d002a2dfc2758edd1a2a13745bb8dbb02ba1be40718ec900de086400b856f1c760b0c2f581d900222de4000800500ae3c541c68b81042e192c32681891b4a1fdc46484f307ce00a40f28b89064e02e4388848501da2ca43e587eb084a145457c8aff170620c43818fbb0c8e34b40d98f47053612f45f585650ac600bc5bb81b30536264c25e8b830892071c24081ad012a104a017cf990872) (q (ReplayFast.packedGroup 6 0x552024cb7f11b60de43418a09140626f44d789570642030c026860d0d8a161a01ecb7705322e0a01acb79008621a4459402f80362dfc00188db16f2010c434864700b900860108567170d00865bd800316f2010c4348005046e2e240178b8716f62e2400d8b7f0006010c5bc8021091e22144348005046e138409f820b0e8a192c1c78192805f2e044fa8611031a16d43118b070e3204a445a4021970e006c5bf84eb1dba3b245bc8b7b0a12345426e8e0f01ea2ddc6dd815d0df225f42f285eb0006010c27080571e2a0e34002827b1c760f9c01481e517123d1c59482370aca158c010802f01da192c3268fbb03120c9c0c98b751b4a14543f580b9042e1fdc57c8aff084a1c4446482990f1e3e641448019157a01cc0d1803d000e26fc4d889ea805f008400d8b7f0006010c5c485630aca345426e8b771b76057437c897d000a09ec71d83e716f62de427080571e2a00a42758edd1d92142470780f50bca17ac1c6844b1a5a3d1c594807f1f762dd46d2821705321fdc7cc88c9008a1e3c7c480191e32058c7d5848d03e605dc0a440218006010c5c48b7b16f22ca45c18044800728140218b7900022ddc0018b750b7e006c5bf848f10d22e24017802116f2010c0008b7700062dd400d8b7f17122e1c2758edd1d92345426e81990df2038c28f8db91b461fdc46484f30bca17ac0a28f8917061cec2478f2510d2001411b841d06ca09ec27085650ac617e409f8beb1c7624a439881b50e9603847dd8f4710820fd420280b512a201d409d8f15023900be5c089f50c222c1c01a871907e500865bc804300022ddc0018b75170e001411b819f16f5000e001801f8ace2e1a001c04316f221a400282371712000c0108b79008600045bb8b89000600545c3836d09e2034c0678417040e076c68a84dd03321be4071801b16fe123c6dc886909d63b7400282371d92138413d882f117a00ac4f68e3b01da192c78a82c31e8e3eec2f58365071a007c1b2842f08920cac40c849f04621584352401f9f32007c0d38f89030e0582010cb810c222c1c0ac401f8e122b0406980cf145a16cc2a78946802b1b9c18a40039712010c00d8b7f16f200045bb848f10d2001411b804b170e13842b1882f117a03b43258327085e081400a804317122de40008b770096001411b84e1117a0814217801b16fe123c434882f0c960c9c0768b870ac615942758edd1a2a13740cc86f901c63b2471d82c30bd63d1c6dc8f25083a0d9421287b5003e2de4021800116ee2e24434804b09c220bc5c383650f6a10740028237117a08142178d2d01da2fac2b185651e8e38ec41a85a707a20f5c1c58389070e08bc78a800309e211242d581cb0e4208c435284cd093a06fa001c01b16fe13ac76e8d1509ba2de4021800103321be40718ec9058617ac1c68db91e4a2e0c7c3816b04ae000c7dd8187095a0f9c265821a803f3e64029806b003e3c540c3838d07ce17bc014804900ea00bc00d8f151c7634540cc8db9030e0f9c0148b7f09d63b7426e86f901c63b2416185eb071a3e640218b77091e2e245bc8869105e192c1938f47000a08dc1de8fbb035e01cc01080191b4a1fdc0e4402f9f1200ba024cb831f0e05ac01740159702005402a8513060e117c0e180bb04621f642a383c1026a1c84097809b083601240e5841f00ce018c4db402f9f76054a00acb8113ea2ddc00d8b7f1582010c2478b7916f622143898b2700aa0054017405396f62ddc5608327034e055a025c04304f60012021cb870ade2df2013cb7704261cda00fc251128e043200ecd2d03ce36e46d28b751a2a0074119820e8037006c2b38b868037006c5bc801f02962df42b78b86803f007c2b38b86803f006c0138b79003e2e244bd84e11345009e5c38567170e3eec2158f47004e38ec5bc801f000236e45bb801b0b6a001411b8d1517122c1c2708833117a03b43258d2d00862dec70880b500962e240008b77011a1d14487404b8272144c015830702760c9c053812303d21f646d281c300d61b9c1188287074e1de40498f130c120ca44a787a711de12b42648df9013d010e5c484e1027e04e2013c01f04f6001200fcb7d0ade2e1a00dcb870ace006a00ecda51a5a34546dc81e701ae16e200dcb891e2a2e045bc8005046e3b2468a84dd00962e0c7c48f47003615bc5be8e3b10d2007427085650ac620bc45e80ed0c9619346968431004e00745bc8005046e15bc2708b7d0036012c5c183130226014c2b78b7d000a08dc00e831300962e0c08986a504622e2409f8b7b17020b7c224850516f2138445e843110d220bc326864b01da158c2b2801b09e2204c0de80790c7a0bdc0218425044a2c9419380b30a4e007c18a4053824a2dd2013cf99164a0c9c22b80b306de3eec28a83cb0c7e014c1f98315084a2bfc57c8b7b1c221a943f98edf01222dd402d87e7111a09740e6889b0f9e389c25a8e1907ce17ac410841d016a21041c68ed100ea089a00fc143021e0b34259401d96f215bc5be88690036012c5c1831317122e04002823716ee143400e801f16ea138426180390862017c14d80b701da192c1d6810313d204bc26c832704920dec1c780c1045a0dd401387c5024213944b582b5043900e65be86470145007e00e8b770a1a006c0258b8306262e245c08005046e24140d984e10aca158c59283fb06de) (ReplayFast.packedGroup 6 0x145bb80010ade2df2002c4e1000a2e045c38b790ade003e0218b89170e000c5be8869105e0c240768a12800b13845bc80050002012c5be400596f2010c5c48b070c222e1c00184f71a2a13746fc80db1e4a2ddc0cc8ac11332012c5be8e3b009200c44d188690f960c1c10285d307ce3d1c6968309085e26044bf882f13be1e5431f82ff01da27dc2058b7b1c2200f435283f3146a0ef43878f131452179c118800f1f1200141e387e50126275c09a88a1003e0464028806d065200e414e8479039600d42578667059602fc0c1404b8ade2e1a024cb7d0f9622f2005c2a1001500be01782a08087159c5c340098012000a002c80d000a165a01ecd15033238445bd860f10421bf442b83b30c3d00e65bf84eb002d001e6dc8d150fee06645bb80e10d0236e468a87f703322ddc708870701c2001c1154037845222ea01acedd02e500c65bc87cb006100be26e815d033100b63f1879f0551009e7d980c880433ecc4ba401f9da61e5a00ecfbb01b9006e4a8810880330e34084401792a217ba00ac1b10005004e3a38138801f00745bb400d89c2149a004c91b122e19c2003c9ff0765001608087928007000c2b38b868007010c270800504f6001c0018b7910d2006c5bf8b890012123c00a882f071e192c26c40098006010c00d8b7f17123d1c5bc8b25000a13845c380451f1200247cc8007019e034c20b8fbb146e3c542758edd04f638ec7648d1509ba2ddc6dd815d0df2038c16185eb071a2e04006818707ce00a470880df02c63c6400c88211c3237e4701400d80862de45bb800900763e64270800317122c9451b8f1500362dfc2758edd000a09ec71d8ec91a2a13746dd815d0df2038c16185eb071a08dc01080071f760a6c7a38b87008a033c0698417049a00342618054801b36943fb8b7516ee3e2471d84eb042e009c0fd88c909e60f9c42081371dce0e7c7684009800a08dc5bc80430006001c7dd8b7709c22e245928a3717022e1c0228beb06da09ec71d85cf16ea368c01c84c300a60032003c0030086006c5bc80070012007c0164009970e159c00d8b7f000e2b04021848f00062de44348005046e2e2408f8b25170609ec270801712d220bc3258327016620c41a74007970e001c2b38b88800f000c5bc804310d2006c5bf8b2500120014296800680132e0407e85b50b0a192c25c83270f5d001e0018b2500862ddc5bc8005046e2e1c13d84e10aca158c0228e3b00ae006c5bf84eb1dba345426e8b771b76057437c80e31d92010c002823700062e1c13d8e3b058617ac5928b7909c228dc78a838d008a2e0c010829b0ac615947a38217036600f47cc803b002623ec7dd800f08aa01ec26f84510a5e14541b781fd13262bfc0038b7915f2010c270800504f6006c5bf800311b608dc323800900ee18bc55b82ab006e0a8a003cd2d097a14dc1d984cb0c72109427983e7005207940178abd1276001c059818900961f12003cda50c2a00640398007094e26c40d0402f96fe236c4df8378801f006c5bf8fbb00862de45bb803b1f32000c5928005170e01145c184f10366085c2758edd1a2a13746dd815d0df2038c764827b1c760b0c2f584e1146e3c541c68f8900422fac2b185651e8e236c27d84e700ee13f46968df91c0626641f38029005e00145bc802100362dfc0018043170e2c940228b7709c20a6c01d88db170613ec03b81b317d613c4273832d06f223ec51b827b0b7e0134007801b16fe000c47d88f916f2010c0ea838f0d7e1c7c30389c90579003e17b8049001e0b0411e823f014a00d402184e100062de44348005046e0fe42fc80ab014100d642a89fd006a26fc26c4049800a00845c38beb16ee138414d81b3009a000c5bc81ab03a226fc26c402f8a32369411d80191e32058c7d58177056e07ca009c04316f22ddc00282370036000c0108b7f170e2c9402284e1053600f401d8f990366085c2758edd1a2a13746dd815d0df2038c764827b1c760b0c2f58a371e2a0e347c48b830ac615947a3802f1a5a3eec027845500f6137c228852f0a2a0dbc29b8993097a2bfc2128a150766132c31c84f307ce210401481e50092016459281fd08ae28dc5bf8f470026082431d818900960d1a02ccda50c2a3b447738137112e11040a388e2809f001411b801b00062dfc0218b8709c22de4592804510d22ddc01e803b1f7600bc6968f99042e13ac76e8d1509ba36ec0ae86f901c63b2413d8e3b058617ac51b8f15071a3e245c18f4711b613ec1bc8683141225644a9832108da12b430684cb0c7213cc1f3802903ca12bc6fc8337055a006402c86eb0eb2013a02ccf191b4a0adc096405796ea368c26180391f76015c029c05300fd015e00d8003164a2de40218a371e2a345426e8b771b76057437c8d2d0fee02b427983e700522dfc2758edd01c63b2416185eb071a3e245c18f470042384470c80fb00323c640068f9902c63eac7d6848d02ee07cc26a8a9102360e62006cf891706000c5928b79008628dc5c38f471c220ed400d8b7f09d63b7468a84dd16ee36ec0ae86f901c63b2416185eb1e2a0e3469687f7015a13cc1f3802903ca12bc0108b791bf2021c00c8f1903fe1ea408880dd03c6031c2638fb302163e34100839901ae00340b480f280ab01c4029c64b031101365bb80e900b2205429082490261012e0708a5d0032))) (q (ReplayFast.packedGroup 6 0x3c00384e1003d00760018b78803300045bc4017802e2ddc0018b78802f2dec5c38b7d004a008c442800f0856005c0dd86a4802f00145c38b8316ea13c4442800f16f221a400e80191702103c00b80ed0415007600280f7114e005e4348885001e001c42a837b09c20124105801d0e8e192c00b402580022de2011cb7916f613840134007800e00ea010c007008d007e003803e803b001c2a9401b800e00ca00cc0070069005e003831a802b001c2874011800e0092007c00706ad003600380228017001c00d400984d6001e2b38b8680032e1c2b3804b170e000c6dc8b7f00822e04016800b09c23c4c0098e3b16fa13ac5bb80011dba143c01e85eb009a00645c18f89001a13840208b8116fe007c5bd8b7f00822e04270801f0a9601045c0801316fa2e1c289837b009a012c00a800111e23b240018b77007210bc2d385650ac63d1c5bf80370a1e138400b803100322e0c1da8f891e4a13ac76e8db9005a002c01e85eb1a5a3c4c71d8e11030e0f9c0148009001e12bc3d48111003a00840a080111e5222ec3498007045e0382008c04d00262df45c380411702144c1bd804b0002152c00a88f11e8e2dfc01b850f09c2005c0188f131c761e74008868f044637e4461400d9f3200dc00b8513007200c400f8f4706f623c45bd81870ac6159406c842f08123b241f380750052002400784af0f5217f443580210019007e287801316fa005c01b8003003e05d45c4401f803e020200cc02b0006004c5be826b09c22ddc00c888d024500660098b7d09c200045c380411702013c1bd89490832184c012826b00062ddc015804316fe011400c8901077a00bc2a78b7b0dca1afc1c18947101d013e0208332809b01045c0801309c22df428787a3146e26ec2c186108057004c5be84e100822e040018b770e8e1d14015403d802638ec161803d1d91012e2708b870ace000c5bb8046805b13840018db916ee00b469680470ace2e1a018cd2d00262df40018db916ee249c6d28031107901065c380011295009e001804116ed005605a842f0125003600a800d004d007600a800d003901262b3813f1711001e0018006808f004c0248b888087004c3f940418026025a01ec00103e1005600a800d018d00ee5938b88806700cc5c44039840a2e2201bc585171100d63ed8b8880630fcc5c4402f96322e22012c9811711008e4bf8b88803f28d45c4401b8fba2e2200bcb890fbe26044b3400d8ace2e1a004cb7f09d63b747648f251082005c00d841d02f9000e0018000800b00045bc40038026056c5be400180062e040008b8709c215bc2b38b7d17122c9451b4003800a000c5c3830901da284a002c009000a2df2004c00100462e240048b8712f6144a004c02317121f2c0008b2510d22e1c001800909c215bc022882f0b122e0c5bb81bb008d00265c08023171200045928869003e2dfc5c3800300122dec270856f008a1e644178b8316ee13bc164803b001a00040118b8907fe1f2c3af8188801b2dd4020800d00062e045c18b870612114c2288a1a801b13ec018802f142205e2004cb8100462e243e58001164a21a400f8b7f170e000c270856f008a20bc2c48b8316ee13bc164803b004a2dd4020803500061384434802317122e1c2b7882f16ee00945ba804117020004592804517060b243e585890376082c118840b0612007c22a84df08a611441b7800d097a264c29b81f700d20e8c1ce81cb086e07e404c800901060cbc2e1813c806b13ec01881ed02f200ba018c01f171200045bf88db130a05fc07789bf0b1900be5c38b83003e2dfc27d80031702102c0118b890f96000459288690aa20a4c0fc8009005e1a0c4868670804b000c5c38023171200045928045170613bc3e584e110d215bc2c481bb0612007c2df875f004a02cc22a832709ce181c24b8671005f0004001800912121a0a011c567170d007e5c3856700022e245c3801f005e2e2400f87cb00022c940018b87060613841218b83062200140118b77143607042298618805f2e044bd8512804721a4001854901da239a00fc00516f90066270856704ad005627081e2802715bc5c340118022140c3ce40118f3a276c79a8f3707c2177c4f28338801f3c9433380ff0d1e0f847948223006d001e7088b7b1b722dd46d18007124e03ea003c7e31b722ddc5ba8da30a3e249c45840058ade2e1a000c001000a003c5bc40058ade2e1a000c005000e00045bc400597022ddc002801100862e1c5c484e1027e004c5bc401196fa15bc5c34005800a2ddc5c08b870ade00445bc8043171225fc1f984e113d900465bc800700862e0427089a2800f2e1c2b78b7c800b2de40028edf00062dfc1a18d15033213740188e3b0f9e17ac6dc802f10f20f9c5be8da516ea2dec05a8b8700222ddc7898b810866010c5c48f25160e1f2c7a384e1003e259c1838049004620cc7c481e91a5a28d407687b51f32158c2b28823000e070c203854701160f1403a822f003212bc2fe801d03c6031c010886b0f5237e400a40318ade2e1a008cb7700222e0c5c0804316f2138400f402397122c1c5be87cb12ce25fc17f401f96fa0ef45be8b890f96008a008c56f170d00165bc801f001e001400f8b7516f22df40008b7700862e241f9887500222e02007cb7d00022ddc270800e802316fc008401f8ade2e1a002cb79170e) (q (ReplayFast.packedGroup 2 0x145c086650c9a192c00d801516f1002e3a2800b0d490026006800f00122de2007c231139a082a006c00501b200345c08715170d0036002800701b22e1c05a81a5020a1f642898b78800f004c0028b7b170e0064189800706f600745bb800d1702214a006cb7d001e004400684e10795001e5bd8b7d002e) (ReplayFast.packedGroup 1 0x5bc80010006004c5be400396f2000c5bb800509c20082001c00316f100165c3800501b21c54003800d00120a6c5bb82310016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x48004002000000000002000000008000000088000000010000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x48004002000000000002000000008000000088000000010000080000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x48004002000000000002000000008000000088000000010000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 52, 87, 91, 123, 157, 205, 218, 231, 234] 0x48004002000000000002000000008000000088000000010000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
