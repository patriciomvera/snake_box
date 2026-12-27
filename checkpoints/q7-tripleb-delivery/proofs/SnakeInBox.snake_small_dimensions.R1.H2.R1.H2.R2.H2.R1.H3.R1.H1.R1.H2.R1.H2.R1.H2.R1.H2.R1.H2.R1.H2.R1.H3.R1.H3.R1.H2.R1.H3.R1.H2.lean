import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ee1dc33837) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xb212422809) (leaf 0x129822)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0xb0d5a2b2)) (leaf 0x17e2844f81f)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x11a62d26e)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x13e25c0f817)) (.fork (leaf 0x1a224447889) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xe615429813) (leaf 0x103e00260)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xd0d9a244)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x13766727e)) (leaf 0x1d239c718a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x5a034)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xf85e925a)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x11e80c)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x12964b276)) (leaf 0x1fa3746a89d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xea1cc32863)) (.fork (leaf 0x1b22644a889) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x134838)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x12681c)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x141e7c4f6)) (leaf 0x3e8770ec1d63285506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(prev h 0 2 (by decide))⟩,(up h 79 [80, 95, 15] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 30 3 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 23 7 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(inc h 9 3 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(inc h 38 5 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 20 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 34 5 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(prev h 41 5 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x14622c41803) (leaf 0x1488e0))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x12b8a6)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xb8d6a236)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x12263d272)) (leaf 0x1b632c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1722dc1c837)) (.fork (leaf 0x1aa2d44c895) (leaf 0x154878))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x109e0c416)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xd7da8248)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x13be704de)) (leaf 0x1d239c728a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x14620c11803)) (.fork (leaf 0x11718d) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xfedf625e)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x120810)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x13165b27a)) (leaf 0x1d6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1da394568a5)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x114621440)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0xe35bf37c)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1448d8)) (leaf 0x1da394668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(inc h 2 4 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 32 5 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 25 5 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 11 3 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(prev h 39 7 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 22 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 36 7 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 28 5 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 14 5 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ea3545a875)) (.fork (leaf 0xfe1ec3986b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x12a8a4)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xb4d62234)) (leaf 0x17e27c4781f)) (.fork (.fork (leaf 0xce19431843) (leaf 0x11e635270)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0xda19416825)) (.fork (leaf 0x16625c49883) (leaf 0x152874))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x107607262)) (leaf 0x1da344668c5))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xd45a1246)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x139e6c280)) (leaf 0x3d8770e81ce31853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x2102202402803004)) (.fork (leaf 0x19a2744888d) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xfbdf025c)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x11f80e)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x12d653278)) (leaf 0x1fe37c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1b62744d88b) (leaf 0x2bf))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x11161b434)) (leaf 0x1ba3646a8c5))) (.fork (.fork (.fork (leaf 0x1021041c831) (leaf 0xe05b9370)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0xf61d439833) (leaf 0x144e82502)) (leaf 0x1da3ac728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 1 3 (by decide))⟩,(up h 79 [71, 95, 15] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 31 4 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 24 7 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 10 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 39 3 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 21 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 35 6 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 27 6 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 24, 64] (by decide)),(prev h 13 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 57 [58, 61, 25] (by decide)),(prev h 42 4 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x2023e478881)) (.fork (leaf 0x19226444809) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xf3de0258)) (leaf 0x37c3f8600bf16c2b84f03e))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xbdd742e6)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x125e44274)) (leaf 0x1ba36c6685d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0xbe16c2784b)) (.fork (leaf 0x1ae27c4b893) (leaf 0x185703604))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x10ce12266)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xdbdb024a)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x13f677282)) (leaf 0x1d239c54869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x13a2340e80d)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1308b0)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x121892)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x13466127c)) (leaf 0x1da3a472865)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ee39c6b8c7)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x11762726c)) (leaf 0x3d86c0d71a43184b056))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0xe65c5250)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x149e8c288)) (leaf 0x1fe3bc738af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 19 3 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(prev h 3 7 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 33 5 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 26 4 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 12 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(inc h 40 7 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 37 6 (by decide))⟩,(up h 114 [116, 118, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 29 4 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 15 4 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 43 7 (by decide))⟩,(up h 119 [115, 127, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1021e434859) (leaf 0x1468dc))) (.fork (.fork (leaf 0xd216424809) (leaf 0xea5cd252)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xb2d5e2ba)) (leaf 0x17e27c4b88f)) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x11c63126e)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xbe16c0f81b)) (.fork (leaf 0x16228448889) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x105e04262)) (leaf 0x1181cb))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xd259d338)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x13866927e)) (leaf 0x1ce38c63867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x6704e)) (.fork (leaf 0x15a2744688b) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x12e8ac)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xc357f2fc)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x13c8c8)) (leaf 0x1c237c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x2023e440879)) (.fork (leaf 0x17627c4e89b) (leaf 0x2b7))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x110619430)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xdf5b736c)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x1021c437869) (leaf 0x142e7e4fa)) (leaf 0x1e23b4758e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 16 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(prev h 0 6 (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 30 7 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 24 4 (by decide))⟩,(bitC h 36 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(prev h 9 6 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 38 7 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(prev h 5 4 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(prev h 27 4 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(prev h 13 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(prev h 41 7 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x13224444809) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xda14426845) (leaf 0xf1ddc256)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xbbd702de)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x13a8c4)) (leaf 0x1fa3746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0xea1942a845)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x15587a))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x10ae0e41a)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0xd9dac248)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x13de74282)) (leaf 0x1f23a4738c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x15222414809)) (.fork (leaf 0x15e27c4788b) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xffdf825e)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xcad8e240)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x13365f27c)) (leaf 0x1d639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ea3cc5a8b3)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x115623444)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0xe45c1380)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x148e8a288)) (leaf 0x1fe3bc758e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 18 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(prev h 3 3 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 25 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(inc h 11 7 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(inc h 40 4 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 22 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 7 5 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 37 4 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 28 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 14 7 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 43 5 (by decide))⟩,(up h 119 [117, 115, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xee5d5254)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0xb6d66234)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xd619431823) (leaf 0x139842)) (leaf 0x1be3746d85b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x620bc1682b)) (.fork (leaf 0x16a2744a893) (leaf 0x153876))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x108e0a264)) (leaf 0x1da3346288d))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0xd5da4346)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x13ae6e4da)) (leaf 0x3d8770e81ce38863066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x19a2744680d) (leaf 0x14c868))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xfcdf23e2)) (leaf 0x10f1c5))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0xc758723e)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12f65727a)) (leaf 0x1ce394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ba3544e895)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x11361f26a)) (leaf 0x1b235462895))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0xe25bd24e)) (leaf 0x1722d4598a5)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x145e84506)) (leaf 0x1da3ac668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 17 6 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(inc h 1 7 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 25 3 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(prev h 10 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(prev h 39 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 21 7 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(inc h 6 5 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 36 3 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 28 3 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 14 3 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 42 6 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x87)) (.fork (leaf 0x19623445883) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xf5de4258)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xbfd782ee)) (leaf 0x16629c51883)) (.fork (.fork (leaf 0xd219422825) (leaf 0x13b846)) (leaf 0x1c23746689d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xf61cc2d853)) (.fork (leaf 0x110197) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x10de14266)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xdcdb224a)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x140e7a284)) (leaf 0x1de3ac6586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xde13c1780f)) (.fork (leaf 0x11518f) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x102dfe260)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xced96242)) (leaf 0x1de2fc588af)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x13f8ce)) (leaf 0x1da39452865)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1be36c6b8d3)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x11862926c)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0xe75c7250)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x14be9051e)) (leaf 0x2023c4778b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 19 7 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(prev h 4 4 (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 26 6 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 12 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 41 3 (by decide))⟩,(up h 117 [119, 101, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 23 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 8 6 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 114 [118, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 29 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 15 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(prev h 44 4 (by decide))⟩,(up h 120 [119, 128, 88] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1021e43a869) (leaf 0x14d693524))) (.fork (.fork (leaf 0xb214424809) (leaf 0xe95cb252)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xb1d5c2b6)) (leaf 0x13e26c4781f)) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x11b62f26e)) (leaf 0x1c23646b859)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0xba16c0e81b)) (.fork (leaf 0x16224446889) (leaf 0x1508f0))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x131832)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xd1d9c244)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x137e6827e)) (leaf 0x1ee3bc748e7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x5d03a)) (.fork (leaf 0x15a2444688b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xf95eb25a)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0xc2d7e23c)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12a64d276)) (leaf 0x1fa3746689d)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xf61cc35863)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x2b3))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x10fe18268)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xdedb624c)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x14267d4f8)) (leaf 0x3e8770ec1d63885506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 16 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(prev h 0 4 (by decide))⟩,(up h 79 [77, 71, 15] (by decide))⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 30 5 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(inc h 9 5 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 38 6 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 20 7 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(inc h 5 3 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 34 7 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 27 3 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 13 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(prev h 41 6 (by decide))⟩,(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x110a1f)) (.fork (leaf 0x18624c41803) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xf0dda256)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xb9d6c236)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x12363f272)) (leaf 0x1c23746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0xba15426845)) (.fork (leaf 0x16a2744a815) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x10a60d418)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xd8daa248)) (leaf 0x1822c457831)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x1418d2)) (leaf 0x1e23a4738c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x12222408809)) (.fork (leaf 0x15e2444788b) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xff5f725e)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xc9d8c240)) (leaf 0x1da2b45282d)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x13e8cc)) (leaf 0x1e63ac738e3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1722dc5a8b3)) (leaf 0x13a2544681d)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x114e22442)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0xe3dc037e)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x148689288)) (leaf 0x1e23bc758e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 18 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 2 6 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 32 7 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 25 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 11 5 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 22 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(inc h 7 3 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 78 [74, 70, 14] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 28 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 14 6 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 43 4 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ee3cc738d7)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1478de))) (.fork (.fork (leaf 0xb613425843) (leaf 0xed5d3254)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xb5d64234)) (leaf 0x1be2fc4f81f)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x11f637270)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x7e0dc17827)) (.fork (leaf 0x1a626c49883) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x132834)) (leaf 0x1ba3446688d))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0xd55a3246)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x13a66d4d8)) (leaf 0x3b8740e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x2402803004003004)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xfc5f13e0)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0xc658523e)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x13d84a)) (leaf 0x3846f0dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x17e2bc4f88f)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x111e1c436)) (leaf 0x1ba3646a855))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0xe0dba372)) (leaf 0x3643c85b0b416628849032)) (.fork (.fork (leaf 0xf61dc39863) (leaf 0x145683504)) (leaf 0x1fa3b4758cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 17 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(inc h 1 5 (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 31 6 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(inc h 10 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 39 4 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 21 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(inc h 6 3 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 36 0 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 27 7 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 13 7 (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩,⟨⟨(up h 57 [59, 61, 49] (by decide)),(prev h 42 5 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x85)) (.fork (leaf 0x11e23445883) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xf4de2258)) (leaf 0x1161bf))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x11d88a)) (leaf 0x340380600a113c26048020)) (.fork (.fork (leaf 0xea1a432825) (leaf 0x126645274)) (leaf 0x1c23746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0xba16c2a853)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x1568fc))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x10d613266)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xdc5b124a)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x142854)) (leaf 0x1da3ac7186b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x11018f) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1025fd260)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xcdd94242)) (leaf 0x17e2c4578a7)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x134e6227c)) (leaf 0x1ea3b472865)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1b235c6a8d3)) (leaf 0x17e2844f897)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x117e2826c)) (leaf 0x3786c0d71a43184b056))) (.fork (.fork (.fork (leaf 0x18e13c23843) (leaf 0xe6dc6250)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x1458da)) (leaf 0x114a27))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 19 5 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 80 [79, 76, 72, 96, 112, 16] (by decide))⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 33 6 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(inc h 26 5 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 12 5 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 117 [118, 113, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 23 4 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 8 4 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 37 7 (by decide))⟩,(up h 114 [118, 122, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 79 [80, 75, 95] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 29 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 15 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 44 1 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0xfa1ec3986b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xeb5cf252)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x11a804)) (leaf 0x17e27c4b81f)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1388c0)) (leaf 0x1f23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1422741081d)) (.fork (leaf 0x1a22c448889) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xb215422815) (leaf 0x106605262)) (leaf 0x1ba3346588d))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x123816)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x140850)) (leaf 0x1ee3bc73867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x73066)) (.fork (leaf 0x19a2b44688b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xfb5ef25c)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xc4581300)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12c651278)) (leaf 0x1fe37c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762744d893) (leaf 0x2bb))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x110e1a432)) (leaf 0x1e635c69853))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xdfdb836e)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xf61dc3a873) (leaf 0x144681286)) (leaf 0x1e23b4758ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 16 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 24 5 (by decide))⟩,(up h 102 [101, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 115 [119, 123, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(inc h 21 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(prev h 5 6 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 35 4 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(prev h 27 5 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(prev h 13 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 57 [58, 59, 61] (by decide)),(inc h 42 3 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x19224444809) (leaf 0x1498e2))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x12c828)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xbcd722e2)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x125643274)) (leaf 0x1ba36c6a85d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0xa213c2684b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x1338b6)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x12589a)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x13e675282)) (leaf 0x1f23a473869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x7a0b40e80d)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1005f93f0)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xcbd9031e)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xe21a432849) (leaf 0x133e6027c)) (leaf 0x1e63ac71863)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ba354668c5)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1368bc)) (leaf 0x3d86f0d71a43184b056))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1288a0)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x14968b288)) (leaf 0x1de3ac7386f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(prev h 3 5 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 33 4 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(inc h 40 5 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 22 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(prev h 7 7 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(inc h 37 5 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 29 1 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 43 6 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ee39c6b877)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xeedd63aa)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xb7d68236)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0xe619431823) (leaf 0x12163b272)) (leaf 0x1ba36c6585b)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1622bc1882f)) (.fork (leaf 0x16a2744c895) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x10960b414)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x124818)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x13b66f4dc)) (leaf 0x1f23a4738e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x11620c05803)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x12f8ae)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0xc7d8830e)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x13065927a)) (leaf 0x1e63ac728e3)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1be35c4f897)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x113e2043e)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xe2dbe37a)) (leaf 0x1ea2e45a8b3)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x146685508)) (leaf 0x1da3ac5686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 17 7 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 2 2 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 32 3 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 25 4 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 39 6 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(prev h 6 6 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 36 5 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 28 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 14 4 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 42 7 (by decide))⟩,(up h 118 [117, 86, 54] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x5602c)) (.fork (leaf 0x19623c45883) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xf75e725a)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0xc0d7a2f2)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xda19422825) (leaf 0x128649276)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xd219c32863)) (.fork (leaf 0x1722644b889) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x10e615266)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xdd5b324a)) (leaf 0x3603c0600b115c2a048030)) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x14167b4f4)) (leaf 0x3e8770eb1c43285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x13a2540e815)) (.fork (leaf 0x14224447889) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1035ff260)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x122814)) (leaf 0x1de2c45782f)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x136e6627e)) (leaf 0x3d0760e81ca388620a4)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1da3ac728e3)) (leaf 0x14227c4781f)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x13783e)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0xe7dc8250)) (leaf 0x1f22e45a839)) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x14c691520)) (leaf 0x1ea3cc59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 20 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(prev h 4 6 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 34 3 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 26 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(inc h 12 7 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(prev h 41 4 (by decide))⟩,(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 23 6 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 38 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 79 [80, 71, 15] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 15 7 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(prev h 44 5 (by decide))⟩,(up h 121 [122, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1021e43b869) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1298a2)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xb155b2b4)) (leaf 0x1be2844f81f)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x11ae2e26e)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x4207c0e81b)) (.fork (leaf 0x14224446889) (leaf 0x150870))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x103e003fe)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xd159b244)) (leaf 0x1de2fc5788f)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x1376674cc)) (leaf 0x1d239c71867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x5b036)) (.fork (leaf 0x13a2444688b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xde14427847) (leaf 0xf8dea25a)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x11e88c)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x129e4c276)) (leaf 0x1ba3544e85d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0xee1cc33863)) (.fork (leaf 0x1722844c889) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x1348b8)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x12689c)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x1de1bc3384f) (leaf 0x14267d284)) (leaf 0x3b8760eb1c43285506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(prev h 0 3 (by decide))⟩,(up h 79 [80, 111, 15] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 30 4 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 23 7 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 9 4 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(prev h 38 5 (by decide))⟩,(up h 115 [116, 113, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 20 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 34 6 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 55 [51, 39, 119] (by decide)),(inc h 41 6 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x10ea1b)) (.fork (leaf 0x18622c41803) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xf05d9256)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xb956b236)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x122e3e272)) (leaf 0x3e86f0dc1b63486509a)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x20230440841)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1548f8))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x10a60d264)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xd85a9248)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x141852)) (leaf 0x1d239c72869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x18620c21803)) (.fork (leaf 0x13e2444788b) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xfedf63ea)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x120890)) (leaf 0x1da2c45682d)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x13e84c)) (leaf 0x1d639471863)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1de39c578a7)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x114e2226a)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xe3dc024e)) (leaf 0x1ea2d4598a5)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x147e88288)) (leaf 0x1fa3b4668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 18 3 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 2 5 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 32 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 25 6 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 11 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 22 4 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 28 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 14 6 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 43 3 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1f23dc738d7)) (.fork (leaf 0xfe1ec3985b) (leaf 0x14785e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xecdd2254)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xb5563234)) (leaf 0x1be27c4781f)) (.fork (.fork (leaf 0xce19431823) (leaf 0x11ee36270)) (leaf 0x1f23646a899)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x15a29416825)) (.fork (leaf 0x16626c49883) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x10760740c)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xd4da2246)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x13a66d280)) (leaf 0x3d8740e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x610a212422843084)) (.fork (leaf 0x19a2b44888d) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xfbdf03de)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x11f88e)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12de54278)) (leaf 0x116a2b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1da3345688d)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x63e))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x111e1c268)) (leaf 0x1ba3646a895))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xe0dba24c)) (leaf 0x3643c85d0b616628849032)) (.fork (.fork (leaf 0xea1cc29833) (leaf 0x145683286)) (leaf 0x1da3ac728ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 17 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(inc h 1 4 (by decide))⟩,(up h 79 [71, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 31 5 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 24 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 10 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 39 4 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 21 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 35 7 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(finish h)⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 27 7 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 13 7 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(inc h 42 5 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x5)) (.fork (leaf 0x1922a444809) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xf45e1258)) (leaf 0x1141bf))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x11d80a)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0xea1a432845) (leaf 0x125e44486)) (leaf 0x1fa3746d89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0xde1ac2784b)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x15687c))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x10ce12422)) (leaf 0x1c234466851))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0xdbdb035e)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x13f6774ec)) (leaf 0x1de3b47586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xda1341680d)) (.fork (leaf 0x10d18f) (leaf 0x14e86c))) (.fork (.fork (leaf 0xe214427811) (leaf 0x101dfc260)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xcd593242)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x1346614c0)) (leaf 0x1d239462865)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1da3ac668cb)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x11762744c)) (leaf 0x3d86f0d81ae3484b056))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0xe65c5388)) (leaf 0x1822e45a839)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x149e8c516)) (leaf 0x3dc3f8780ef1cc3385706e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 19 4 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(prev h 33 5 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 26 4 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(prev h 12 4 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(prev h 40 7 (by decide))⟩,(up h 117 [118, 119, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 23 3 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 8 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 37 6 (by decide))⟩,(up h 114 [116, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 29 4 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 15 4 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(prev h 43 7 (by decide))⟩,(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xeadce252)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xb355f2bc)) (leaf 0x13e25c4781f)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x138840)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1a228448889) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x105e04406)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xd2d9e33a)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1386694d0)) (leaf 0x1ce38c53867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x6a054)) (.fork (leaf 0x19a2744688b) (leaf 0x160eba296))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xfadee25c)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xc3d802fe)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x12be50278)) (leaf 0x1c237c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x2023f44087d)) (.fork (leaf 0x1b627c4e89b) (leaf 0x2b9))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x110e1a268)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xdfdb824c)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x143856)) (leaf 0x1e23b4758cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 16 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(prev h 0 7 (by decide))⟩,(up h 79 [75, 71, 15] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 24 4 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(prev h 9 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 38 7 (by decide))⟩,(up h 115 [113, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(inc h 21 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(prev h 5 5 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 35 3 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 27 5 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 13 5 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x2023fc778bf)) (.fork (leaf 0x15224444809) (leaf 0x149862))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xf25dd256)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xbc5712e0)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x124e42274)) (leaf 0x1ba36c6a89d)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0xde19c27847)) (.fork (leaf 0x10e195) (leaf 0x1558fa))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x133836)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x12581a)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x13de744e6)) (leaf 0x1f23a4738a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x19222424809)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xe214427849) (leaf 0xffdf83ee)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xcb58f240)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x13365f4bc)) (leaf 0x1d639c71863)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x17e2ec5b8b3)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x13683c)) (leaf 0x1ee37c6c8d7))) (.fork (.fork (.fork (leaf 0x18a19426845) (leaf 0x128820)) (leaf 0x16e2cc4b837)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x148e8a512)) (leaf 0x1de3ac738af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 18 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(prev h 3 4 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 33 3 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(prev h 40 4 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 22 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 7 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(prev h 37 4 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 98] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(prev h 43 5 (by decide))⟩,(up h 119 [117, 115, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1021fc3d86f) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xee5d53a8)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x11b806)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xe619431843) (leaf 0x1398c2)) (leaf 0x1ba36c6985b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1622b41882d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1538f6))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x10960b264)) (leaf 0x1da3346284d))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xd65a5348)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x13b66f280)) (leaf 0x1e23a4738e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x19a2b44680d) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x12f82e)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0xc758730c)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12fe5827a)) (leaf 0x1ce394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ea3545a895)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x113e2026a)) (leaf 0x1ba35462855))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0xe2dbe24e)) (leaf 0x1722d459895)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x146685286)) (leaf 0x1da3ac6686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 17 6 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 109 [110, 105, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 25 4 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(prev h 10 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 39 6 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(prev h 6 5 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 36 4 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 28 4 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 14 4 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 42 7 (by decide))⟩,(up h 118 [117, 102, 54] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x4e01c)) (.fork (leaf 0x13623c45883) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x12d8aa)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xc05792f0)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x13b8c6)) (leaf 0x1fa3746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x20238440861)) (.fork (leaf 0x1422644b889) (leaf 0x15787e))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x10de14426)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xdcdb2362)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x14167b284)) (leaf 0x1d638c6586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xba1540e815)) (.fork (leaf 0x12223c46889) (leaf 0x14f86e))) (.fork (.fork (leaf 0xb615429813) (leaf 0x102dfe3fa)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xcf597242)) (leaf 0x17e2c45782f)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x13666527e)) (leaf 0x1ca31452865)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1d239c728e3)) (leaf 0x1be2844f88f)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x118e2a26c)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0xa212423809) (leaf 0xe75c738c)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x14c69128a)) (leaf 0x2023c4768e9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(prev h 4 5 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(prev h 26 6 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 12 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 41 4 (by decide))⟩,(up h 117 [113, 101, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 23 5 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(inc h 8 7 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 38 3 (by decide))⟩,(up h 114 [98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 79 [80, 71, 111] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 29 7 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 15 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 44 5 (by decide))⟩,(up h 120 [118, 116, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1021e43a839) (leaf 0x14685c))) (.fork (.fork (leaf 0xd214424809) (leaf 0xe9dcc252)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0xb255d2b8)) (leaf 0x1be27c4d81f)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x11be3026e)) (leaf 0x1f23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1a224446889) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x105603262)) (leaf 0x394368670cc1963084504a))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xd1d9c336)) (leaf 0x1de2fc5782f)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x137e684ce)) (leaf 0x1ee39c71867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x6604c)) (.fork (leaf 0x19a2444688b) (leaf 0x14b866))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x12e82c)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xc357f23c)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x13c848)) (leaf 0x1ba3344e85d)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x2023c440871)) (.fork (leaf 0x13e2744d88b) (leaf 0x2b5))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x110619268)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xdf5b724c)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1de1bc2782f) (leaf 0x142e7e284)) (leaf 0x3e8770ec1d6388650aa))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 16 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(prev h 0 5 (by decide))⟩,(up h 79 [77, 111, 15] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 30 6 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 24 3 (by decide))⟩,(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(prev h 9 5 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(prev h 38 6 (by decide))⟩,(up h 115 [113, 123, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 5 4 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(inc h 27 4 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 13 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 55 [39, 23, 119] (by decide)),(inc h 41 7 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x18628c41803) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xba14426845) (leaf 0xf15db256)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xba56d236)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x13a844)) (leaf 0x1ba36c6a8cd)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0xda19426845)) (.fork (leaf 0x1aa2d44a815) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x10ae0e264)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xd95ab248)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x13d673282)) (leaf 0x1e23a473869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1322240c809)) (.fork (leaf 0x15e27c4888f) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xff5f73ec)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xca58d240)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x132e5e27c)) (leaf 0x1d639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x17a2ec5a8b3)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x11562326a)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0xe45c124e)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x148689510)) (leaf 0x1e23bc758af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 18 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(inc h 2 7 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 25 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 11 6 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 40 3 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 22 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(inc h 7 4 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 37 3 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 28 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 14 7 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(prev h 43 4 (by decide))⟩,(up h 119 [120, 117, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0xf61cc3585b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xeddd4254)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xb6565234)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xd619431843) (leaf 0x11fe38270)) (leaf 0x1be3746d8cb)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xee19c1b827)) (.fork (leaf 0x1a62cc49883) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1328b4)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0xd5da4246)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x13ae6e280)) (leaf 0x3d8770e81ce38853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x640a813024043084)) (.fork (leaf 0x15a2744680d) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xfcdf225c)) (leaf 0x388390660c818a30842044))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0xc6d8623e)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x13d8ca)) (leaf 0x1d639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x17a2d44e895)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x13583a)) (leaf 0x1ea3646a8c5))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x12789e)) (leaf 0x10f1b3)) (.fork (.fork (leaf 0xf61cc31833) (leaf 0x145e84286)) (leaf 0x1fa3b4758ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 17 5 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 1 6 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 31 7 (by decide))⟩,(up h 109 [110, 111, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(inc h 10 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 39 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 21 7 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(inc h 6 4 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 14 1 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩,⟨⟨(up h 57 [61, 49, 25] (by decide)),(inc h 42 6 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x7)) (.fork (leaf 0x13623445883) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xf55e3258)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xbf57723a)) (leaf 0x1101a1)) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x126e46274)) (leaf 0x1c23746a89d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xea1cc2a853)) (.fork (leaf 0x10d197) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x10d613424)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xdc5b1360)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x1428d4)) (leaf 0x1da3ac6586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0xbe13c0f80f)) (.fork (leaf 0x11318f) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1025fd3f8)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xce595242)) (leaf 0x17e2c45788f)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x134e624c2)) (leaf 0x1da39462865)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ba36c6a8d3)) (leaf 0x14227c4b81f)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x117e2844e)) (leaf 0x3d86f0d81ae34863056))) (.fork (.fork (.fork (leaf 0x18e19c27847) (leaf 0xe6dc638a)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x14be9028a)) (leaf 0x1161ef))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 19 6 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(inc h 4 3 (by decide))⟩,(bitC h 15 1 1 (by decide))⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 33 7 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(prev h 26 5 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(prev h 12 5 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 117 [118, 101, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 23 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 8 5 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(prev h 37 7 (by decide))⟩,(up h 114 [118, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 79 [80, 75, 15] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 29 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 51, 99] (by decide)),(prev h 15 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 44 4 (by decide))⟩,(bitC h 54 1 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ea3946a8b5)) (.fork (leaf 0xfa1ec3985b) (leaf 0x15069928c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x12a824)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xb4561234)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x11de34270)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x14227c1081f)) (.fork (leaf 0x340580a012223846010) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x106e06262)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x123896)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x1408d0)) (leaf 0x3d8770e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x79072)) (.fork (leaf 0x15a2744888d) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xfb5ef3dc)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xc4d82302)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12ce52278)) (leaf 0x1be36c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1762744d88b) (leaf 0x2bd))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x11161b268)) (leaf 0x1ba35469855))) (.fork (.fork (.fork (leaf 0x1021041e821) (leaf 0xe05b924c)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xee1d439853) (leaf 0x144e82286)) (leaf 0x1fa3b4758e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 1 2 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 31 3 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 24 6 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 39 1 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(prev h 21 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(prev h 5 7 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 35 5 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 27 6 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 16, 64] (by decide)),(inc h 13 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 57 [58, 59, 41] (by decide)),(inc h 42 4 (by decide))⟩,(up h 118 [117, 114, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x15226444809) (leaf 0x159eac292))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x12c8a8)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xbd5732e4)) (leaf 0x14227448821)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x125643484)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0xba16c2684b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x10c611266)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xdb5af24a)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x13ee76282)) (leaf 0x1d239c64869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0xba1340e80d)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xc214427811) (leaf 0x130830)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x121812)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x133e604be)) (leaf 0x1da39471865)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ea3946a8c5)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x116e2626c)) (leaf 0x3d86f0d81ae3184b056))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0xe5dc4250)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x14968b514)) (leaf 0x1fe3bc758af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(prev h 3 6 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(prev h 33 4 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 26 3 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(inc h 12 3 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 40 6 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(prev h 37 5 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 29 3 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 15 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(prev h 43 6 (by decide))⟩,(up h 119 [117, 127, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ee35c5b877)) (.fork (leaf 0x12622c41803) (leaf 0x148860))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x12b826)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xb8569236)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x121e3c272)) (leaf 0x1be36c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xee1cc1b833)) (.fork (leaf 0x1aa2744c895) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x109e0c264)) (leaf 0x1da3746688d))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x124898)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x13be70280)) (leaf 0x1d239c728c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x12620c09803)) (.fork (leaf 0x10f18d) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xfe5f525e)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0xc8589310)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x130e5a27a)) (leaf 0x1d6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x17a2d4568a5)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x11462126a)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0xe35bf24e)) (leaf 0x17a2d459895)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x144858)) (leaf 0x1e23b4668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 2 3 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 32 4 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 25 5 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 39 7 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 22 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(prev h 6 7 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 36 6 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 28 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 14 5 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x5702e)) (.fork (leaf 0x19626c45883) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xf7de825a)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0xc157b2f4)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x128e4a276)) (leaf 0x1ba3546685d)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xda1ac32863)) (.fork (leaf 0x1b22644b889) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x10e615428)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xdd5b3364)) (leaf 0x10e1b1)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x141e7c284)) (leaf 0x3e8760eb1c43285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16224447889) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1035ff3fc)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x122894)) (leaf 0x17e2bc5388f)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x136e664ca)) (leaf 0x1d239c718c7)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1de3ac738e3)) (leaf 0x1be2fc5089f)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1378be)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0xa212422809) (leaf 0xe7dc838e)) (leaf 0x17e2ec5989b)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x14ce9228a)) (leaf 0x3e87b0f41e638869072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 20 4 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(prev h 4 7 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 34 4 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(prev h 26 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(prev h 12 7 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 41 5 (by decide))⟩,(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 23 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(prev h 38 4 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 15 7 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 44 6 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b8c741c7011ba53a06278883a9cff20fc3d9858a9cfb210c1fd8075033d39ee41f859111c6162a73cc0d901b6374273bc81110020f8273ac6bd0d82373a6dcc84b0dbe36e43714e7384f609dc6e64e7187f62132737c28104fe3732736c26104ce3742735ccc319a538967128b249cd338945914e679c4a2c82732ce25163d398e7128b1c9beb37d451c4e619bea28da72fcdf5146939766fa8a329cb737d45184e019c0228aa72cce011451395e7008a269cab38045124e539c02288a6f9cdf3141939466f98a0a9c9f37cc5044e4d9be6281a725cdf31409392670a89fc9c8f37fc4d34e459bfe2692721cdff134539066ff89a09c7f382c4c24e059c0a25d271ece0512e5381e70389669bf7381c4b24e0f92ae383c6fd89489c77383c4a24e39906a195a71bc839096938d641a84a89c6720e42384e31907211ba717c83908d938b641a845c9c5715242c74e298b2a14fc2b74e279672198c59d4e259632376c58d4e23941e151c5084e218d621ad442d4e1f82c220fa70ec7eb107e01444244e1b80d6019a70cc1450ae133ee423823319f608ea6b2c83d0ade233c2b64df792fa25fc6f8c4a5108137ce5008dd91405380650f8a211bfb37f42a78551108604744264dfd907e046408d88430aa621326fcca0f112628426faca2d1bc228ba701c4d51089384e4f689eb138222344e14e178186275a70ace1513ce275c7048e151c1a37fc4f38e17132e269c4dc8e151bfe382c4f38e1713d2273c4e889c1138626d44d28e13132938264d5888b1359385e4eb898d1102263a70ace151c2e37fc4d48e0d133638244c58e0512f6380c6fa8df91bfa38046f98df119a2333c4854df19be224626f9cdf3124d380670089309bfb37f449f4df99bf2253a6facdf512bd380e701896c9c2f37fc7068e0b1c0a381c4de89bf135626b44d38997133226344c3897512ce385c6fd8df7128e25244a189371aca24d270bc957018a254270acdff1c1a382c4e989d51382270c70889b9134e2664709c98512fa21f44bf4e11938627044d588871359383e70789331baa24d2707cdf7126d37fe4ce8ddf133d38367058e091311382e7058e0d1bfe37ec6fb895912b6254c4a38949128624dc6b189349c1b381c4b44e0b9c0a25da704ce091c0e380c4b54e099c0a25e2703c9611bba258a702c96f1bae25c2701cdf51bfe25726facdf91bea25326fccdfd1bf224f26fece011bfa24ba700ce011c06333c66689089c0737c448b4e019be624926ffcdf51bf6252a6facdf91bea24ea6fccdfd1bf224b26fecdfd1bfe333466589069bff37c448a4dfd9be6248a6fdcdf51bee24e26facdf91bea24aa6fccdf91bf6332c66489049bf737c44894df99be624826fbcdf5125237dc6fc8cc7198a24026fccdf1121d37de6f9891c9beb37d46fb8cc9198e240a6fbcdf1122137d648f8df3906e246a6f8c833121937be00488cd001537b600488cb001537ae00488c9001537a600488c70015379e00488bb0015379600488a30015378e002886b000d37860028869000d377e0028867000d37760028865000d376e00088630005376600088610005375e000885f00053756000885d0005374e41c883510ad374641b883310a9373e41a883910a53736419883710a1372e005883100113726416800a9b8f20ac0054dc59052002a6e1c7fb001537063fc800a9b7f19d40034dbd8ce6001a6ddc671000d36e633780069b6f19b40034db58cd6001a6d9c669000d36c633380069b5f19940034dad8c8a000a6d5c643000536a632080029b4f18fc0014da58c76002a6d1c639001536862af80069b3f15740034d9d8ab6001a6cdc559000d36662ab80069b2f15540034d958a72000a6c9c4c3000d364626080069b1f12fc0034d8d897a001a6c5c4bb000d362624b80029b0f12540014d858926000a6c1c4910005360624680069aff122c0034d7d8912001a6bdc487000d35e624280069aef120c0034d758902001a6b9c47f000d35c623e80069adf11ec0034d6d887e000a6b5c43d000535a621d80029acf10e40014d65886e000a6b1c4350005358600384330009357e003843100093576003842f0009356e003842d00093566003842b0009355e00384290009355600184270001354e00184250001354600184230001353e001842100013536001841f0001352e20d80089a9310240044d47880e00226a2c4050011350e20180089a830f240044d3f8412001269ec207000934ee10280049a73080c0024d378402001269ac1ff000934ce0fe80049a6307ec0024d2f83f20012696c1d5000134ae0e880089a53073c0044d2782560012692c1290009348e09380049a4304940024d1f8246001268ec1210009346e08f80049a3303ec0004d1781f2000268ac0870009344e04280049a23020c0024d0f81020012686c07f0009342e03e80049a1301ec0024d0780f20012682c0650001340e03180009a0301840004cff80be000267ec05b000933ee02c800499f3015c0024cf780aa001267ac02d000133ce015800099e300a40004cef804e0002676c025000133ae0028023000d33a60028021000d339e002801f000d3396002801d000d338e002801b000d33860028019000d337e00080170005337600080150005336e00080130005336600080110005335e000800f00053356000800d0005) (ReplayFast.packedGroup 6 0x3f547fb8f99139226bc7208f851bee38f46fd8f951c76250443889429ff33f5441d89c3138e3fdc7cc4e099382271c7048f989fef26ac04889ac9feb2f7c78c8be09fe7052441e4ff1843a08946e64fef813602646e64fed907618242518e949fd70bb439382d29fd316e47414fe7907e042c0bd81629fcb20fc085816f1d9d3f8e537859d14e13f8618c8dcc9c5720fc2ca8e2a9fbf20fc73d8f670b32374a7eeccfd1ba13f6e3f58fd98f8a23cc3de4f959f2a2552702ce0513bd3b5e76b8c969faf3b5c64a4fd59c0a27826fbcdf713013e167c289909fa71f943e24fd1841e21227e7c84b0ca61cfc36f4fcd8f7a1f04789869708813f2e35488469f8b31ec63e8fc5078621327e4c3bf075a21627e3c84b05ce0bb442386530dcd3f1663d87ed18f93f0e5c68269171d3f0656085ef15853efe5ef870317c13ef642382331a6a08d2739ce731f770b8c16b4fb98b5206346e98fb79bc637427dacaff1bfe2bf27d9cacf15a22b045618ab511422ab27d8c2cf110a0b627d7c237108d3eb61de88489f57045c1ac4fa9908e08ec7d3c86f046d3e9668c8d171c3d3e8e0f482969f43210c0d28f8706b234247a44f9f82d220fa7cec1150226210c312883e9f370b5445782ce9ebf212410783011ebd383e37f86fb10b5392635f86c31d233a444274e1783d20fbc1a34e11877604cc1c54dff908a0734316883e9c1b20fc2a68f2a9c17211c6bb8d7f0d49385615387031095391612c88489c8f0c541ca83469be70d544264e019baa11026fac7d10ec61efa6fccb8d04ea2e3a7cbcf971bf237d47008e51143a37cc7238e451c2a382c7068dff13fa27ac4ff89ab1c22385c4d689ab13da27ac4be897f013a138441d4e17930a266470b89ab13d603044c64e17934e26544d289bb139e385c4f14e459c8a26d47248e131395391e7248e131c8e273c4f28e1513fd37e651d8a449f2f296452b8f97148e37e45244f979ca2286472c8e611c0f28ec5214e519ca2381c70289e51f2e391c4e84e0793f638144ef89d713f227b444789ea9c0b3e5c4e689cb1c223e6672189b09f2f390c72289b69c87390c7cb8f991c0a381c7ca8e0e9f3337dc4c14f979f0a264a7cac9511e4e254a7c9cb0b1bca2c327c8cb471bc62d227c7c84916aa088c5ab4f8d98260c1460a4f8b98e63cbc63a4ed79dae324c1f88c909daf3b5c4274e3f996637b465a4f89997637bc65e4e479c8a26ec7238f851c1a265a722ce451f1237dc71f4f899f0a26526fbc97d108225fc6fb8eab1075389e4248b3b1672389c0fb884c9f0f067c4214f85931a3adc4c74f8393d627b42978f818a52374a7bfc44909d13df66ef8dd09ef7113c2b84f798a9216327bbc73b0e6a216a7bacddb042a077c0eb4f7398b20dc462d4f718fa61f0a7b7c7d10f853db636e884a9ed717a44204f69831e21627b3c83f1e56365c2c54f6595822b0c2fe88409ec7069c4214f6187be213a7afc8491cda37440238ebe9ebb1d7c3b08dce9eb715ac41e4f59809a094a7abc5191ba53d56423823b19f60d3c1a38d3d1a4237427a9cd311ba13d461c7839910b13d3e17382e91e9b13bc41d4f4b822a067a7a4c36306ca37427a3c329064e37327a2c84904b221dc12e4f438d5e1ae46e94f4190961b8c47786e49e7f39b411a4f3d8dbe212a763c6f71d8e1bb279dc7d90fba07a41194f398a5614b442d4f378f421e743cd879f1ba61494293885a9e6b31643d18c5a9e671c4438a8dd29e631f4433d87be9e5f0ea43ed88469e5b04147644f2b8b1220fa794c365020a0d2a71cc847109636e436f81eb1c713c9e02988489e4b2b040db8ac29e472ed436a8bb69e4314c4299885a9e3f16dc2d9885a9e3b16d42dd885a9e3719e46e74ed79922324c76b880310953c6638787091ba53c5e44a81669e2b1e943d4885a9e271da43b38dce9e23095c4244f0f94ea2a22786c6611e171bdc46e86f09e131b9c4254ee5861e3b92783c37710b13c166418de919093b1e6c78ec69e07316462d87af0f62374a780c1c501a93bfe30688449dfb374c32786e69df71d3c74d4ef990fe033a77bc2d3116a0b3a77acbb1178d3bce60f8de718413ba664e8ee89de30c7c1ec4eef916e0f82776c31507b53bae42483bb04ad3b5676a8ca69dd33b546524edf9dbe212a773c79d0f36216a772c3ef07c53b8e3ca884c9dc320f43068d9b907a15ac6cd85689dbf0a6c454829c9dbb165c2cd885a9db731641b38c5a9db320f42bb856a9daf32441f98c929dab32846f58ca29da722e416b4ed1908a183431484c90c01361e6c38dce9d9f05ac41f4ecd8cc62132765c56910793b261a588a906993b1e6df8dd29d8b2b040d68ac29d8720ec3068eb09d0b3a144254ec18c52180275fc8491d7622ac12b4ebd8cfa1f0275dc25b10913ae66f5840a9d6f01dc25988429d6b20f43068eae9d670f744274eb190761cbc26984e89d5f20f422a87d90ad13ab6109820d1b993aae03784a710953aa61a3834f1a420d8c6e84ea7907a114c2cc85709d4b045c1a84ea39086042c0d34ea18b5a16cc7414e9f907e152c2c44e9d8cc21bb274dc6f511e21bca74cc6ff10261bba74bc165107d3a56276883a9d270c7c748c3fb07b13a3e3a4874d10b53a361fe881f10853a0e37e8e829d171ca4392885a9d130b9c1688e8785060a146e64e859b72)) (q (ReplayFast.packedGroup 6 0x44565f28bf6a22743045ea511197762f52887cbbb179d44365c98ba89f1f3e3c5be4f9196d22df272bcb6917053e4e7c98e569ccb39947c8510b9f263e4270dcac715b542ce5638ae0a1772a6c5584e6395362ada725ce4b15113e567ca8a669cbf293453350bf9f2a2982861ca4d14c1432686390c917f1431e86290c717cd431686090c517a1430686090c31779430685e90c1175542f685e90bf172942f67c790bd16fd3e3e7c78e651cbe398c5974f8f9f1e2daa732d0b91cca42ec57950b9a16e42e456e50b7a16a42dc56450b5a16242d455950b1a16242cc54e50b19c9642c45454e4b9ca6392c53b4e539f2a394c5314dd79bae336c7378e1a9f2b396c7ca8a4ea213335c66a8dd5009a3ab40174fb98b4606247dc4ded8c2a37b439d87e3101a209a883c63708c144163a98478a2071fd423b5101904a14da76bc825097138fe41284749f17208c2df4e43904612aa728ce511c853e1672889db1f0a3e2c4f94e5b9ca2396c71f89dc9e0b3c1476b50cba1963b5a87fcc5718cd43f662a8c66a1f7315c63250f998aa319287bcc35188943d661a8c42a1e7300c6fd50f197ba2fca877cbdb17e543b65ee8bf0a1d72f6c5f850e997622f22873cbb3178d43965c48b9ea1c72e2c5cf50e197162e8286fce4d16e938965738e24a1bb2ba471250db957e2b4a86ccabd15a5435e55f8ad4a1ab2a4455350d395262aa27cbcf97150543467cb8a809c87276c72d4e519ca2390c4d94e51935e2722735ccab1cd5393e6548e6a9cb332ac6574e61995232ba867d0cf14d5381e8678a689f2f433c7cb8a6c9cbb397452850cfa19e381c7308e591c9e394450d50cf9cba2952866ce5d14a539ae6568e6a9dab327c76a4ed7991e3b5a7ebcc8d1fad3c166388f04a19731bc7824e3b98da38ea7c6cc6b1c7537ee6088dfa9c7b303c71e4ef3981a3bcc7c68c189de73bcc61250c997c6431e5e690c59772430e5d390c1972242fe5bd90bd9f1e2d9a726cb371c99395659a8e549caf2ccc72b4e279662395a7c8cb2d1cbd3e3e7318f8f1f222cac7138b3c9f233e445a54f8f9f1e2d62712cafb1c4939a657c8e689ccf2bdc7334fb595ea399a7c9caf11cc9398e85d8e631f262bbc7da8b009f273e4c58750bb95b242e656290b7955e42d654c90b3950e42c65398e4b94be394e7ca8a4a9cb727c47c24f959f163e5472d8e53142627bc7254f95947628f27c5c9d91c7f26bc4e24e41928639027c4c9411c8139ae7358f891c7e32e27c4cf89198139ae7358f8b1c7e32da7c5cf89197d3c167828c811f1631e2782cf05191138ee71d8c7f1f1631da71dcf05190d37ee6fd8f8d183937ee7798c289c7b38f47c68c1a9c7b3bcc6134df79bee3e3460b4df79de6308a726ce4d1bee389c5a24df79f222d4a726cf8f16c1395672a8e4d1c4e2d0a726cf9116a139567c78b5e9caf395c72a8e27168139567c88b4e9caf3e3c5ae4e5f9cbe395c7138b3e9caf3e445a64e5f9f1e2d6a712ce251cbe3ed45844e5f9f262c5a734ce691cbe3ed45834e5f9f262c52733ce671cbe3ed45824e5f9f262c4a732ce651cbe3ed45814e5f9f262c4272ece5d1cbe393c50b8e569cbb28ec5204f859f0a397472a8e4d14293e1651d8a3e9c8339047c28df71c7a37ec71d8f94a15f115c7ea883aa15b30241748c06a1570c244244f539bb6211c11d8cfb1ea6075a854cdd90272044407e4fc785c63f1a7bcc83f0b2a3de2853c7c5078621227bdc83d0b323dea79bcdd7011601d40334f2d86ca3cb279cc79b0f3a3ce479b50a59bb6077c18881d6a1471f343f287c29c5338a441e50a19bfe18c2749ce93109d37be1dc8def05fe105420e509f907613ac46c8e80a13b12846ef85f90e26131284dc84f07c222e41ee4ef99df2034a84ccddf0111425e2c5883ea12b164441f509387c2213a848c3d9109d423e1f1884ea11b0d44426508b8bda210a844cde50c79421e2c6883ea10b163c41f50838ae220f2840c297109541fe6ed8646a0fb1e44426507b8f32213283cc793109941de6f58820a0eb378c33b50738f1e2132838c797109941be6f68418a0db02ec41d506b89d220ea834c4e71075419e275883aa0cb377c26250638dca212a830c6e1109538de75b8e36a0bf376c0eb505d8dc6212a82dcddd091d379e6f38754a0b31ab442350579bb203f282ac2991095414e14f884aa0a3379c185504f9bc21582826cdd700cd412e05f883aa09302dc41d5047817220ea822c0bd1075410e1198846a0833754017503f82ce20fa81ec231108d40ee6f1820aa0730d4c426503786b6213281ac359109940ce1ab884ca0633784096502f9bd20f2a816c163107d40ae0a8883ca053052c41e50279bba0172812c1471079408e0a6883ca043053c41e501f8342210a80ec1a31085406e6f281d2a0330694421501784aa212280ac23b108d404e11c8846a02308d4423500f8ada20f2806c56f1079402e3528846a01315a441e50078d4e211a802cded104d400e3558846a00309744244fff84a621227fecdef105d3fee3ff884e9fef0f6c4274ff98c022112704cdef08393e661b4836b10b1381641e87d90ad93f56020803f108e116c41e4e4f9c9e3f544fa89ed13d638147ea89f51c2627ac4f689f70a3e275c4ed89c71f3226ac70189ac9c0b038441d4fd59faa38144eb8e091ff2) (ReplayFast.packedGroup 6 0x39048cd90b715c139568cc8e54a1bf466486f4e079c82381a923ce411cb93e568cd8e411f29433e72090cea183466c8cc8e4121822f3a732d19b233239047324f8fa33639048cc8f8ea16b39048cd90b4a18b466c8cc8e41218942f68cd8e41233242f45d45245a336390485f50b99c82466c85c5243a336390485b8adaa48339048cd8e4a9ca739048cd8e529cb739048cd8e5a9ca339048cd8e509ccf388c8cc8fc5215a399a858ce41233642c455b50d5a1a24352869d0d121a5444e72091992336444a865cfc521953c167e28f049c773f1471d4f8d9f8a3e3287bce2321ed43d671190f49c7b42b471e4dfba15a30146fd523f9c4630c291ece23186548ee26684cf1b9d447688e81ed109548e61ff83b30606072420a8e08a46f045482b5235822e4062919c4c71c0148c6263914ca45f3ecc54a8a9ea45b1f243e7885aa44720f47bd844f0b32488a915c5fb0bee374a836c74120094116822886d20d948a683088ed20b9489e04780d0a44b20f4841922391c23d6a8f3c72b23cd488642380332289487e42382670072404a853d0a70f8a48763f5884c9d573aac420521b842a08646e652198ba2213a90bc9ed0a3e27aa90acdd30cb63b1a6c5c7011b161bca909c83d089248463099008a41f466c7208e531e1e392c7f18a5ca41b098c1328858a41739b40f89000a413118c2228e00a40f2de44248b9b173a48167e18b8116c62db2901ca6f237a16d441e52019c4642b461b8b7910922dbc5c08b9d175e2f0c5eb8bed17fe38f46198c3f23f630ec6188ef317f62fa45e98bbf175a3e5e5cb8b991f862d8c7c851fb9f8a314c8e690ff1e0a3e348feced51fae3ba48fe508b91ca422a891c2d922de086c8a950d19c8243448918a5b1f1247ec7cb51239c0e3e5a7c4d1bd148d388e6159147185939065078a111c82388c4204e41820e20f27e2cfc51091466e8cd8e41215e3e228cdc83d233639048e3883b08b23e228cdc8471f12010c7205199a332466c42550ad9812301c8ff90ad2246211a8ffd1dd107547f66588e6aa3f739748675161a2c2212a8fcc3b5071547de7f18a48a26b05bc89a51f58cba41fa8f9c9ed01c227aa6dacdb520e147c617182da9b6336f46d886eea2ff20f42cc917ea34f211c39391a6a3df01340189040a3db235c83351eb8a36147442d51e9909644748f3c4a31e79479646c8f089be337c42518edea3c71f643e351e1907a1f842a28eca9b6f07848ef4fcb9f9636dc80351df83e6417a8eed1dd0e8e0bd442351dd8e86212a6bdc035208135fe6bf8d7b20d136d66da9072a3b70f9c1f251d98a46148442d51d784da37428eac83d0b2a14fc71488d32105463e038918ea3a716546e951d18b2e425a8e7cc5321fe45d48e6cc6118c63b6c6238c4ca397313462e51c994de060c5384f8594f229ec709cfe314ba430a728ce511c263e128e3cf891faa39028e2cb9723872db45c051c194de16c453851bfa0da33e482451bd94de05dc53851bb907a37448948037205146e68c08f5aa36f3a0c7858e9b0cbe12b46e94df3909a37cc4559034a36b20f429f85b1201946ce38084ad0de546c661d8c4ca35f398472751ad94de16a453851ab952e2a7a799cbdf1e662f828d4c7d90f7d469e88e9162a34b088410d8dcca13301cc84c51a38a76373a8d0ca6f0b4629c28cfc045205946764268c491db643e46288c6122e9466e59381ed1651448e603912318114666593911d165145ce1b091729b1f1bdc6c786eca32f194c3be5195958217dc561502f830240ba8c9cbc323232f5c5f6518f80d241328c6cbed17fd462e0279136a31307d482f51879a8221628c2c2e305a1460e8048d79201946063e687d710b545fe702917d91be3d6a8bdcc3f22f33144630517786023ec270ace151ba145d68658f8d1daa3f5c7308ee91c9d45ce1af8858a2d345a442651718fb21fac3e0516f85aa22c4168516d953e2ad2801cfcb11da400a8b5c44d1b9d45a61af83af2069459e2298fcb1b023d6a81dd03b1ba145962238e00a2c7401c6bd90589dfb212c7428e8309423bf28b0ce831ba6193c831515f872e38428aec84b0ca6203c79e515b87560e2a8acc83b0e7a11548abc83b0946184c835515590220fcc4254fcf9096203c7e75153812602546e65151908e0e7401e9042a29f407c44a901ca05738046e75029907a40a4448902aa29b112c700514b826a37328a4c44d1c01451e3b6884f064a1dac4265145a022229c80951439076127c28b8e94a2831d643ad8dcea27f1e7c3d08dd29d2f37c441d4f17907e3c5c74b513d8fa61f1a7f0c3171fc144ee0df81c710b144e60ee905ea26f00c404a813120813b96772884ea26b04148105133832606446e65131908e00d4893512f83c2417a896c11120ad44ae19183211b993fce81288991fe544a60b781731ba1449e42381e9074e410a892c3ef07c9448e17c873f10954486890872d05ea212a890c731108d447e6d48dad20e544760f58655108d446e3578269108d3e4e41d904b10f6411a733d0bb21b22b3470d8e2515be399c88590df15723e4c5b78f9121ca2b3c72b8b99221a3bd45718bad178239a472a8b71170a2e6c5d78bc321da2f648798bed21ea2ffc87c8e3d219630cc76a8c3f1cb231447358c611dd23e347eb51199872313a88bcc39189537de6178c0b1bed))) (q (q (ReplayFast.packedGroup 6 0x49e4425535f9bc6374a9aed1d30a8a35929adc3b506b9391e7238395203b34841a75279a4f23a1298ac84b0dfa4c52688cd1120394d6603992c6a6af212480088771c894d563e587e70f8d4d4e61d91ca9e872e347a18b8ea6a321241e080511ffd3a96752884ca2874c041be87c49d4b0f04752530b90764c2c4679142a19f14942958f02a5ff2bb497f8aeaa1ef43dc867934f14c9433e8678a7ca69f29bc5388a5d113a296a933cc5924ce316a980d30110914d36267914ca30b105c13c9184a69718944225349894641ac30488449de317042e485cb1086213c1fd8279082e3bc29a3c83d0c0e43ca752c84d07f63a929a2c67f22c94d0e33e87570fd61f443e35341826e47ba99fc5cb10814cf626b84d91b9d4cee424805106023ffa99cc17502e2216299bc6ed11ea1bba99ac84705c207a467d533394f23f8c996533197863184997cbd718a22fb4975927ca65b292472f883d14f229ec8de8a5b21854cae82e922926530ba442353278602469477b530d841e4c32992c39122b54c8e96193219f7e2fa2988c83d089e4c4298fc7eb23a6164a98ec83d0b2a1504806531b9d563a0298cc84d0a9a1fac83953079c02453498353179c3a387a98ac65123c94c4e7418dd30cbe1bda988cd7324494c3e1728858a61b0b8416c530b9076127c28b8f4ca613317471d53078086211a86bc80720ed436e86d90d715822b0c55c8aad11422aaa713c6850f7d48f65c68b8f1f861adc4234fa19f422132856d0ad247937ee6fd923ca1eb37ec87a4fb59f6a389a703ce0714f943de8678a7ea47b48f487b4e4da47a3102864cef317ca2ff2711ce232332466c72090c89cab39548cc8e4d16ed4c1672a8b72a47f39545b84ef39de648fa71ecc011c7938668578e18a6034c0442687eb078e20fa981c81f0802210a980c3c310914bfe97f88410c3606f441d52ff907a185c42052e399ba4b8a97ec6852541426667490989b6f086c13b8db6a563354c9585135a26a20f28f7c08d23dd4bee1888db69f5721341fd8faa9baf33546eb52318d0248c2947c321251d499e1bd9266a45348a44255003a006211a8a2d145108d38d67558e349f0b397c7c25203a40629c272fd0cd1cbd4be603980d0a117422c42152f78d0a1a0c6e752f5902a3fea7e5c7d91f954bce1d1839f10b14bc682f8dcca5df213c7a38ff6a5db194c40786e8a5d72ffc71e52e9a28e1d947fb52e78d8212c474d52e5809e4102971d12b23bd4b868978dcca5bf11548579042a5bb20f422490f2a46311a4918523388d248ca958cd510d7a198495852dba41a405296cc04d01a54b5e4069004a5ab0c6c18e8dcca53f4a7c42052d386020b6a701c0971c0620ea968d0ad21e94b3e1778858a59b3cd442652cb9ca6490478791bd14b54b261ce920d25114aee95d8fbf10954b1e068887701a94b165f492c3a47e2fec77952c18c1a4ad278eca6f1e3a29c295fca6f030a29c28a7d14f1085474e2cc91d29fd329bc53891c11fd14af62e785cd1b9d4aee5ef82a917c14ae64f680e513d54ade4059004a56b23ac7fc518d97ae463471e52b39db63c0c42652b19eba193483f52af971e2e341388848a22b445471152ad987a47ea78dc67f1e354aae26f84dd1e254aa63b487bca54f1cac39152a581c214a441d5155a2aa2102951c84d06ca043c6f95045a08a20ea950c7eb0f794a7e4728f6aa53b088c424529ba2e603cc07b8f48a53334ec6e85297956a2b2a908c83d08aa484285fc83b138642fa8bdd23d22f54a566839128a3cf20048f35035a3ce212a699cf251d8a216284cce79213142368468d3320694a4e3f387ef1c1d4a4636386cb1b9d4a3e13f81dd041a477a946c03320853e6606e80df1f3239e27d9cad11f662aac55a528b88923802760cec110893c1e62c8c5b1ee63c1a766cac124562b0a725ce4b1d994a264238faf114a4042943c847072a3cfa942c395108d3e8e890872f0e56211c7d1884aa507041c2a3883ca503022c0468dcca4cf0d9c1bc884d1ba21ebc933527f97da31845ff8c511c7a49f691e8c3ea4f704546f95279893e374a93bc4df09ba373a93ac84b03ce49c2939c0cb110603327d3c847072a08447368fa71ea949c6425905310f64152775c0511dd549be426907b11c641e2936c0471df149ae7368fae9d2f1824251906a9d573aac74b526980723cfe42382111e7d499e6ee8dd2a4cb211c0f48f54a4c7198483f52619086406443f901ea07f20fc81f88751f3d497e42382f322a14976179924ca4b71fac33e91e2a4b33adc77d52578cf241fa92ac5c91081494e0e28e1e9d8720ec22a8ec2a46f205c40a884d246e210a683c0cf1a0e032a6c3cd6d1b56361a6dec0d11df201cc0238f48a2c741648b18dbd1ba534368248d0d208d474641f862323a149461c6915aa49f29bc5388189031a37427abc5171ead493642381e9072a410a925c84703c64052924c0dd01be21626fbcd3f1ba143ce41e85450fa64022776c84f07de3bb2725c1f7109142fe8f98e5a9d83136c76051cf8e721d1442d51e5909647948304fc59f8a473a8e3ce4114b620ec8e389c3217e20fc78791f71c9539767208a5d107e20f452491bd1cba299453c519d9f8a46728bacfc522e942b685690f29c47388c8568df69de742b477950cd9c824332885d1992215389e8cc8e26a16f) (ReplayFast.packedGroup 6 0x4a629eace6d228938de07f9056a727211c1d3903c9b2b36544268c99103a326a6cacc992606326a6dacba31b6a2e8c3618ba49b6b212c13e8ba4a1a74f0c54790d29f672aec7d94eeb9dd62122950ce9511a23a026c4c5ef036a210a8d1c44923453c262258d671ac6211c98383a71f5d4f6e081912ca4df212c35d872b20b94e6e425864f27494f0e99f8a84a45f210c5568ab9245d4eb642783ef04f23fda776c84f082e09e477653aba7564eb4423511b971a446c5c753e190824f846d793c3109e4e6c7e8926f27b636cc4248f09050e0c049d54f099b6636bc8f28f0910760ba49de53ab90963ec416c883b05d24eaa937c84d0cbe49bc6c48daf2786213c9cd93db10964f846d9841711722114950929d1ada212442088e71ff2187c315938d1076128c7b687410e6e3c526c4cdaf2786213c9cd93db10964f846d9884d1b1222e43f58db51fa2365473a884923ca4e3441d4d89909a197c4228daf2786213c9cd93db109636249f08db32726357c6ad8d611c6e0a1c83091e51e124c4c9ea883b05d242ac25b808f1c860b4c71a929d20fe4e5a71bc84d0cbe49bc6d793c3109e4e6c9ed8d8927c236cc71b92151b9e36543f58db4a42b212c6af8d5b1ac21af48f29215107642ac7d84e37841e21229ccc84f273242429c6c2e727754f0e42693db109636246d993931b5e357c32f86bf27aa41848f284b71c8638d42e48844a7b74f6c42285c910814f6e6af884d1ab6197c937913f1b5e213c9cd81e927c20b841f7827927b61fac3d788491fa21f14797834f063a0c6c7f7830105ad4f6e426865f24de36bc9ed884f27864e6a9e2c24720294f6e42285c910814e5601d8f3e9b1336cc6c4884c99db07a496a8ced20854f866d9884d1b1236cc6d7884d1abe356c6b093e1272a4f6c42586bb1e121c5c98953d1a4fa31429edd3db1b5e4f44427939b109a4f0c32f926ea7c321346ca87eb1b694e569ed8daf27a2213c9cd8db3109a4e5442693db1b5e4f44427939b1abe356c1ca831527c24cfc9e893db109a1fac6da884f1b5e15346d993c50bbe1aec2ed938d273638dc76b85d70ba6213c18a83951b6636bc4268d5f1ab635848fa92772626197c3a6926f227e1ebc3d28ff9279e187c9ee53e19096197c937913f0f5e4f3a9cad3952786197c93753c39abe356c89f87af072a4f0a9efd3d320854f767458f08a78b4cfc2ea85d71dae38de6af865f0d7638da9edc84d1b664f6c6c493c4a51b0bcc94653db909a1fac3de53d98fb21f0a8a5c1372295362632f8d88a7af386c8855287908e374401c9286a7a34f4442053d58de217ac71b53c5a78a21329e7c1e9279d4f4e857804310794f462e48844a79f0fbc1a753cd808641aa9e5c211241a21641d59000a79307a480a53c7a21e44529e2c7eb25ee36546da53c387de07a418a834ea7834ebc7f1883d249e4ae496553bf958206c45615297836a2a545618a9f252d36fe42790911fee0fdc1fc83eb10b24c3c17e82d89b6736cc6df926ea77b0c0404782d2a7770c0404782d6a7734ebc4eb91f31ca54ede37888f90ddd4e3e269938ea76b373c948907e9c6f3c2c71b86f0a7670a1c16753b1a75e031c06089d713d6394a72dd3af1cb642fa9d7c9ab1c0626b26ddcaa1156a4daa6d7cdaf1b7649ba9cdc847109a4e6c7ed533fa67e21129d4ceab1d294e9e91f8b84a74b212c39e93aaa75b4eb4425539b908e4e6c9378dbf10824e4c9d2841710964e9c35d828727524eb41808848a75b0b647d8873f10764eae2518f6ca753087c42453a790961bdc9c891e51e1242ac41d873f011e0b4c10f8848a74b105c13c93a10b9221129d1c62b10b54e861f783151dda227c84752578d8e495a9cfd2491df1360e171808f05a936266c48d830de14e7633d86811b9d4e6e32f884ca73323047b053978b8a171c6e7539590963db447b90609cb7396c728921713ad4e4e42688430a9a1fac6da539190961c9c784538f8c1a3fe29c6c84d0f5249bc6d99076a7171fac3ab87c2a7131a0c89e50719dc623c48385387827204ec743538585f60b7c1695383826e04d474351e7a23a07a48f34cf999f233f47d7530f85ba4c3a7c9c83b01b63e4a998c4d1229939a62e48844a18f3ed45658adea33712846e951e7a3ce212a8ccc103068d390602688489a1f420468790529de74bfc7798e412332466c8638bfc9f6b4bfc7da4e23a5fe388a712d2ff21b62aec7128acf21be2b8c8728e691dea48fc8758b8525a22e6c87c8baf266245d2885d2ff22154e0697f8e68a1bb4bfc86e537fa5fe38927c7d2ff1f1d42f697f90bc9ccf4bfc7334ffb91d23fea9bec4cb0e5e1c8a9bdc629212d3f16623884d1c9a31447e290ff187645d461b8f3518c14de604d804b20814dde1f6906e9f2720ec01b8f92a6eb045c1ae517b90761cf422a906aa1cf2db45c3916321c22ebc8738bc321d62f5c9688bed21f24bac8bd9174a2c72e1c90351ab959e3ecc7e091aa9b23364436c86d322c54dce797876f228e0d1a915d22b10814dc641f85490b3e42129b7ca6f0b7229c29b6d19510814dae5668a9521754da6426907311f641f27d6cc5d18be3cd461b9116a3af316462d87b124cd37e65c68b8f1bf2475a84ad095210a3c9c7d68ffea6cf420c9b2c8d320194a0e9418840a6c7356c6af9160a6c3180c307885aa4f3)) (q (ReplayFast.packedGroup 6 0x499c424838707060df41c28e11107e502442084a30d7a4e5c6df873d0d0248c26dfc84f070a50241438383267e424442086bd272e133c25186090d760e1c1c4884722a236fc1c384cf07060df41c28e11107e18243148ff89b7f0c047208dbf276647740e08fed20d603b478482430492417c0668fef033a4feaa04d2671092502439e8da927f20e0c1be8387070a384441f8841094648c2933c8430b822102a00c84f211e227c7fb4f5789923d5c279514d86020b3a918c6090b8a4e5c91d923108964534279906b1e4e4fde0708301011e3be2a04d409070e36a41c1837d07120e1442491f9109a4fdc32f93f910922104304838707060df41c28e110772213c1419151108e0e24980933f0b8a4e5c91d8dd528023a1c081830124ce50146a291010602128c304930f23ba3fb483580ed280e3c22880d3cb05a54fdea048da927f2212442084a30c120ee41c3838306fa0e14708884f050609e48a8838926024cfc2e2939724763754743810320ae37f4a05830127ee4f2c1a3940505a64774835844322aa3a14424930127f20e1c1c1837d070a3844420939707124cfc4278dd51d0e040c82b8dfd28160c042e2923b094618248fc884d107e0ee4141827922a2211c6ac8d5d27d21d5c9e58d45280a0b4c8ee932b261e3fb48808e38a80f092477c5267870e0e0c1be8385071247e442693010eae499a9fbc38707060df41c2838923f22134980875727ed440637d8de52201502e41f8629281b11a47954e4185a2222416c53cda3ba4f32a04c8410c1236a4a04884d1c82197c9fc9409109221041c3838306fa0e14708884d109e4e848a8838926024cfc9cb9401281a1d5c7fb9155107e4c04771940b0eee1f1a720d3f91b525024424884109460e1c1c1837d070a3844426884f274245444239301267e17149cb93991fee48ec40e91551c821d5c9e59407107e18a423492331e163d9c2218e82a80f0c04a034e4187060e1499f8ff722aa4fe46d49409109a4e6440e88491082171491d84a3070e0df4708883f109e4e848a8884707124c0472093e127d24f2c9f8907306023dd416c93f504863c249cb540d90920c041c183851fee4554423940d0946213c9d083872796501aa05c4a32815500641f862908d23d9ca00540d9c06134c1808f9aa80f36fc16c8de523ba4cac7f6906b1c721bec3808d77220303b432c91010a694fd68ee906aa8130ed44244da99b524fe4424884128124fd43409396a7eb213c14187bb10820e1c1c1837d070a38441c49301108e45449fa92670946182441f884d0b8a4e5c91d8dd51ad6359c743906b0206415c39b8741069637f483890871e561eb43d38da327455026420940910820e1c1c291510b8a501a6d0c84d0a9236848385267a2a2213c13c84a30c12384441f884d101e3b8c9338e870206415c6fe90710ee6502e81a93f09b3f15248438d9f20e13b8e42685490f4241c296dd30f25b54fde8a8884f04f221043048e11101e499c743810320ae37f49fb8ee2a8131a049cb5407a476128c30485c7272e4bdc6b3906b23ba0c0416c4e419082203c4269399103a41ec9fbc773206a4fda933d3f3108d36a61da8848a7f321241c4838507060e1c1be91f9109a1d9c708883f0cc24fe41be838307120e141c3884923f221346d492b110821d9c931864b0c9219846ed930122a24f2c839d151109e21043048bcb109247e44268e1114b620fc1dc933f0b822ab4839828524ce455436b8e77068e20740818f0b1b9a50147205267a75e4f0c6da8d95186e2fd47df8b791092211c7e18b65109e2a5486a89c11cb6433487b8a8f1546436c5329333151a2a7c7d990dd21be43949d68bb51dea43ac9688ab51082128c3048c4719164fa47c1940113ae0c04922940505a6477416e82e526563a146998701235a2b2c7878ae521764e04859923f1f6a2e145b6920717022ebc5cb8bc3175a2f5c5df8bed17a64bac5f4927d2586314461d90ff239a31347828ed5235e3ba47eb8e3b18ba3c1c9f69266a80b0c044238e0305623fbc80a90430206092402183471a8a415c84f83eb241a042407681c11cda500e03980cca803128c304884709923d5c7408fed27ff4f4c9fed1dd208541ce4269399103a41cc6fe8301059e3fbc9fdc10320ad4f2e2518609108e21241dc838306fa0e1c1c2872b09a61c8c7f6906b21561d3c9e990431f5e0aec15982dd05ca090c1248d43279603b477c4da987120e141c1838706fa47e442687671bb6354c6aa92f7273a36a46d38389070a0e0c1c3837d23f22134708883f27f20e1c8a8884707060df41c28e11071247e44279301108218249fa93f722aa203c1a38ff702063a1c01a90431f5e0ac41248d7aa7f3210c40d9318a7ef2104251883f27d24fc29fac191032637349f9c035013644229f8c847109e4eb479e91e523ba3a0c80a9043048e010c01a82d905a63a1c701810320ae427c6fe8d711afa421a9f7c03526f139064238e411af54fb60e080e325f136760849056a7d321342a493e91dc636747b553eb9fde0b3a9f4cd991b423b8a8c3c34b230e35161a38d450695454642382e722a1350e42783e7211e350c1a753e7a78636d49d78b79217947f66ca8f0523f94f963e987bea7c7118c8b253dda1663ed28facf2f0f7d3b5e3e8875d0f7d485669f8e359a4e3742721cd1319fa) (q (ReplayFast.packedGroup 6 0x4e0472a838507060e1c1be94431c060e244278eff099e134c426929f1086439c55693ad176a21042519233186e3f8c2668f13188e3efc5e58bf519164c044248b790776456c1dc93c50602296c16990c31e1e36ec56f8fb5260a2e1487092071dea499c8758bc325a22f5c5f692eb24fa314487f8eb5089e3dec9e592830fb24f04423905d261e0b9c37d86ff1bca41a48c0862b281d3ad65bc8849176a20f47f18fbf0946291c7418e8520c639dc9e08e8d250636bc75a8ecd1f06211c5b291c51f860b9c6d489c1177e4bfc8d78bd3264243247d6529f9082171473a929ea877213432f943aa53f20f442084a3253e203c8798843282e4e2496f4ffd8c563ff29e2d1dd0e7a4f14a145443a8862112765cd7d20d150f6a1e8eaf1081510e2e488409d5f172442251afa18a3efc88a4fad988e30f47d68c4d235d46e641e8edd23714c2661d8c51189a47349844d21889e50fe28c909ea7f320f43e9931c9b4338ac41f8dd308ce3f7aa19c2e124c950f6992883d287a1834422534ba5862fb488a8c3d25d63eb46268dfb1c9a314487f91af98c646baa1ed33f287950ee3d7907ca87b50f4a1d934b1ff150ee992883d287a3f8ca1d88412866322c523838306fa0e1c1c288431b42477439e92df208640548798c37275a2ed49fc4d979d063a6a9fcc73d16ca211c55688431f7e2f2c623924721ee434c9188a951546436c4208bf510922de41dd8fc3048e296ca148a65014a29e44e093cd1cb648bc86190dd1e1e437c6dd90e515ca3bd49c090eb247e4b445c28b9b24ce2f0c5eb8bed25d649f462890ff27f22b0456181b11b2d4fe672d90c31e1e42ec42388491f862de45b28bf521663ed48e28da9177e2f4c5f492c327f24454887910d1f22442c56b8e1a9b2f36247364da1a64a50f4a1d88410946213c1c1837d070a4c046d083bb109136866d0828704f2365c919943f22aa39dc9e0834f1d1a4a0c6908f7b1d06418c424883d1d5e3dec426838306fa0e1ca218ecb20d61ed47d38daf27e93686992943d287621042519433109e0e0c1be8387070a4c047fb9155275a36848d18848a887211c96f90af05620aac1738faf27fa39b41248ddf01ca374c77c94418cbe3c2aa1fc83d20ba3a1437d86ff089e4f2c27987cd0fae14aca07885b0c562112919c84107060df49808e291b421ed48aa8d65069d468e41e84a32346113c9e5906b0fb23ec41238fa8a34720f42518e8523463abc91951a38d821af425191a320d60c047d84da1907a2104714853f0f6a36847b5543d907e0eec424543b876a2122a1cd397108950de41e85950a7e420aa0bc83d09461f4c98e922321e63a0c99592de9edb194c7b65233908e0a1c91982e720d6112485783011cea3ebc9d98dd90486505aa1ac81310b5359642685490f6241c26cbc84d107a1f4c91187571e823a0c426883d0f4215048388d971ac950ce992883d28661834422529fa53e2102a19c845286650d441f86251ff144f63ab913ca86b0eec424529f901e151494f5433a86621129e5c83d0b32113c7ad538985120a44a00543390861aeca199325107a1834980884125ba4e5c3af9388a867212439594330e4642ac42084a3264a20f4306838306fa0e141dd883f267e4eb43a793cb1d6a475422a87d925064d8c8bf93c124f14f2e1be8387108e4f2c7d482e7011e092482180ad1df150ce42086850d064e5aa18c7af20e9508e52d9423107d50be6bb8e94a85b128c40785c51e7a193491d51c596f221244238b651f864712a15c72b20d5508e9229422a29b134c8a65429a3ba1cac169515d89464572a13c73d0ca6401aa12cd891ba1508e78791f725953e5e5bc884916de2e047cb54218ea23ff2984d30923f938de0848e36a83f3b8ca0ed31524f1506e3268f3ca833168c2d48dd2a7e34fc49508846a82f417c7f75415a5ee504e3a78722a8232b04565540f9ae235f484b53f59bbe374a839c2dd230d4fc684f93d327fb4a849fe8e94a4674f1416c51db87ee476a71ccd7120d144063d387ad10b5351647a8f6ca64b4c944225405909e0f9c1fa908ea7f330f47d691cd235f38ec7828fd71daa3ba48d74fad909a311c6268faca1833f5c77450e7909e0f9c1fb90929b2b426c85fc3e707d621629e0d155101e0d1a992c8410b924c929e1d3c327814ebe9d790be9b6b36d46ca90e69f8b36547e252cba7864ebc96552ad9b2a4ab2779cdb527864ebc7794e239b6a4ebc9e18e229c4b36d46ca8e24a3f736548fd52019b2a36d490051c7a75e4f0c8e3520fa7864ebc907519d9b2a46728bacd9522e944366da910ca16f4ebc9e190b6a1d336d48744ef59b6a3bd27cad3af1f294bfe6da93af27864bfc8604e65a7864ebc7324f8fa75e4f0c7c750b5a75e4f0c85a50c59b6a4f0c9d792ff218942f69d78db5278642f2922d3af248942e69d793c32171490e9d793c3248549069d793c32481394e9d78e529ca34ebc7284e679b2a36d47334f0fa7863c3a858d3c3275e42c286ad3c321a943469e190d115222aa2889cdb527864ebc97f91129dab365476a4ee99b2a3ba26d4cdb5175948c69e18a8ea79b4f0c54652679b6a2eba992d32524cd36fe6df8847279a40526dfc73d08b241aa8aec73d22b94c961c1838707120e149928848a813128c30493ff1aee41aa9ffc8470c123fb49ff909ea4cf) (ReplayFast.packedGroup 6 0x2b0c0da81b11cd9529e7268c509b87316462d87ad1b86216aa52c1031b99528e42382c90572521c82194a1a7a641aa719cf271c65527e96a93aca93b513c85a53c3869623041a2548193822924a408f0f1bc64f0aa4dd2d51ee952665b2884710922de47e18faca92f46b4787542fa85e41aaa4ac105230d4fc641d84a30a3618449f85493949220f441f8a5d237a51e2a48cb8128f9523e8aa909aa91b03d494d548b9bc23742a44cae32701521e423803d1d69521653c93cca8f751ec82154838f8223f43de5481938220ec524883d1e1e4b2c8d08f82a4970984925547f9f7229c2a3ecb971b5151ee11f903ca8f3430c78754778fa21d5c3e15475a892316aa32d2eb17d25192a39d0f128e32fb496892eb266545d65cd90eb24ce4b445e190f917ae45d29d8c9c1276151be7878aa0a8db3f64a35d3730f8151a6987915aa8cf1ddc3ba8f3ca8cb4b0c7e254639e1e42ea80fcd1d203d48f65c68b8f247a1acc42d54619e5e1f02a2fd22d0f8951765b78b80a8b742ec9eb545997a6515e5cb94559b522efaa29cb8d04da2e3aa28cf971b51513e5378a71249e377ca0c5175a4fe45d28d1cde31f054c2693e8c8b261144365e992c49d172b7c7da52e79e1e2a8455a51d1908e00ec1338fae9d3f4bac87c927d26133144732cc6126ab3e348fe544781de21628add15b108d35266a48858a5b7211c10792daa68b0aec82151efa38a36a28add01510e6404a8f1d0f51c7a4cce87c927d22f345e48ba5257863a4b5490d93eea8930de41bd8dd0a53f4a7c1dd8848a82f194c3e894169df7070c06753db83224f6a8a8c6071b3611349cb4e3f9c7e117aa26c4ad1d3544260199108a53f4cfc424943d1076213494f8845107e513404791511df61c9c1be8383289221042e48eed24ae0e14312884321ce4ccc3128843268619f41c1837d070e0e241c293010fb2478c30392ab0ece1c8c9cb90ab089a45244248f270aee456c1dc8ef90ae6492494183eb068d4cce52493af219a43dc9188a5b14ca4ccc9e68aa523e6275c8e38aa11f662ab46dd8ae527022b5c56f8fb5260a434c86d90dd1caa2a545e58c4713860e1c1c4930123de4dec3128aad0c56187c5da85c919164d0c61b87271f7e171c2ff8b79170a43849038ef524ce43ac5e18bd717da43d49a2867d0e4e1c8c2e285c7288e1f1c9aa93970faa3a3c7078809102648a49c885db0d3241dc81587ab08ca3bf29a2cf13268a3bf46ae936d23423c0c7328f8f21f23e5c8878da9177e2f4c5f48e3d219249f4984534588ca4d129bdd15527823fdc0818e86a4af17144738ff924ee4aac325866124ad5126a268efb0cfa2114426883f260220f48f192ab0ece1f64a2488410c0e4e5c76c883ca893513477d867d109a211441e930123c64aac41e88410c0e3fe276cc44d1db2452277dd33f108a0e1ca1e883b06fa3ad47d4884722a24a7c1c18389070a212401982e7011e0c04130824925a63a1c77d88430b82210277dcef91cf204240809056a2a32114a26883f109a50f441d83872602136c314874f2336454441e8e2b1df651246d0937b1d3e47446ad86fd0b3646dc973881310324bdc7458722a3371c9c33e8722a89b513499f919aa30b2034404885aa0834104743534b849e417aa26c84510861704420519ba87a4ebc86690f721a648c441f8a5b14ca4ccc9e68aa521b62b5c9bf88451076466c8f9944d13ae471c5508fb315c64e0472a8841269618945568dbb15be3ed49828849108a17246458387287a20ec94f9185176a0e0c1be8389070a439c54a910c9b230b9c3e8880f1f9e3f1c24d939d1b214d2e422883f15ae466ca1e883b23e651344eb91c7275e433452d8a6526664f3455090f724622a947d98ae32702434c86d937f1caa21042e48c8b070e4a7c8c28bb507060df41c483852602439c424884d22b60ee49c293bd06020bac1738a95249234cc5b18e631df22b2c91f8f2715be38347da8aad221b42ec7df8bcb17ea311c8ad83b9270a4ef418082eb05ce49246998b631df2386c5b682492216458c5c38b8d16f23e5c93390e11f2236a48748bc3221a2efc8758bd72222443c990934aa89b50f441d929f070e466c8c28845107e21341c1837d07120e149808629289a21249de830105da0b3c8d1883f0c520e0c1c293011c5651249bd859910823bf473b92b11d1a141c8db51a3907a47bc7438dd91082468c3b3944aa89b50f441d8387070a211c17393bd1091512e99e92b0a893119c28585131b2d511e33d91aea88b171c6e7519ba87a023c41d51a384f2468c74352b18c52239c7fc51a3907e468c6ec884d08ce11a495881032782415c1a58dfd1aca41c474187af233648a28d1cf2b1bfa040c82b52b1909a3b8c4078e832452126c9ce92b11b9d3e3e7c793e7221a3e9e7e18b62a713236c77e54178a861df27d6cf91221946be32592629df7355c74184ad1df5503e38092289d6b211c1739042a46719443be529f908a3bfc4205041809a3be405590409dff172442754439cf23be277bc2d31dee4caaa1ed43d076a21227c2c64923c950f699f943ca64b213c13c93a0a87b50f441f83bb109136265608d89158550f6a1e8845099e21042e093250d7a4e5a992d325148e491c87b90d324622a5455190db107a50f442284c913ae39447c293cd153e3ecc86e8ad715c6))))) (q (q (q (ReplayFast.packedGroup 6 0x3a0c2a4911f267e20746844d77a2b6410c121824727a600d474b872b0b82210c97e82d701324b549ed8d76a0e70b94839508b9086206c312908a9aef3dd47f752fd850a4bf2684cf871a1240627fec8191ff9429e94e883b108e21148538845108e20f498087210e3a35dc74b82e100865412853d0a71c060c04a68942d1da70ba47699428a14f4c044228847107618247e8883d074e429c9ff87cf278a3fe297ece8725aa52c29e2c84d0c56160479c90709fa320f47e88845278a21245b28a49248e43dc86992311382396c99693cd154a436c56b937f21be20f4423884d25fa2a5454f8fb315c64e0491f8fc321c64c044228841298620ec30487690ece48ec3b28757228e542c52d90c3107e31a49588ff9272e275c4758dff29022ab46dd8adf1f6a2db48b18b8724ce43a4107933f1916311c4268fbf25fe0c046ea883b0c12128c42383a70e56528ca048e97275a4dec0218f091d0a4d141248de12a194bfe8e292ff11722fd442383a723a220ec18090bb1f8630dc5b28b79238a36a45e290ed25a23f1445c8847074e0adc8ad94a90486386c82f910b1fde040c70b8bb5179648027e2d4d105ae2ed417494091d2e3df478494a91ccd4bfe6d492ff178a2ed48768fc4a78b213c2e488409b7f36fc7d752fda5fa2122774cacb27b94bf641d884525fa134c1808847041e380c41e83a71dd20ba476993c49dd320f4423884510764bf4269820f107e0e9c8e88e0309920c04a688a5b1492270472d90c313ae520456b932d279a3efc4208a950b9250b46458c371542398c41f90a716ca491c87b90d324622a9486d937f21be3ecc5719381247e211c7e190e3041e0c04a688bb51dea2fd44eb8a5b188e21349808c6916f22e145cd9267178643b4968951117da4bac93e8c5121fe432c76a8e591cd63ba47eb8f8d18c2316462d8f7d1aca1ebc8d68f83216a2b3456f8fb5238a36a45e594deaa232f2c5eb54d184f2534297ed2fd1091534ea698dbaa5fb211c1078fc3107a4bf41d38c3715ae542c524924721ee48c44e08e5b265a4f345528a5b218620ec422883f16ca311c4268fbf21a64c0463487bd214e210454a85c90c124ac454f8c8b1ff2275c47585c70b8a18ac30f830129022ab497b8e6317ea2de4a8882e90e821cdc8ad8dc32952090c7338bb504f20fbc16b809919da0d1c82f9512aa23211c1d3820f23a23f0c41d8b6518d23a5ca0480431efa54147d782e129525442a89c1031fdd54465da8e66a5fb4bf44244fc599162fd4a818bbf17da4bac6fd8fc5217b4b0c9f0cbe9283f2f2c5e94d7790763a5c7f68d77283d4bfe423820f04f20b8472052fd908e083c4268845107e20f498083a70f7a429c97e86611b4e21043e487cf10762134251860927fe203c7fc862b0c3e3ce4707907b0dd2204c97f52fd908a20fc8539301107a211c1d392fd17ea083ca8593e110814bfe39b922ca7c31f3c41f87bd108e3f0c7718b651492491c87b90d32462270472d932d279a2a9486d8ad726fe437c52d90c3107621347df883d18d2172430492b1272e4ffc4078c8b1ff2275c6b388eb0c56187ca408e9716f22ab49178f391b760ba439b90e515c641c456f915b245a4e042ba8fb52952204c91f8a7116da47149f08bcb22c636a47c18a9525fe499c5e290bd222a43a48768bd717822fb488992eb17d237ec9618e4d25594bf6980883f108a213497e87bd0d064e5c42054eb9d0644fca758dd2a987270472d932d279a2a7c52d8a49218620fc55a8e63155a5204a6189d6a83f203ca0f550f8c92418a85bd0b71f693a5e74b883aaa1b341c736550b908a210c2e08840a8e32f5ca38550987de39bca005507a27e41ea881d1030c654d161659344aa0b211c98087bd074e4a74821550397962f5aa80ce5b265a4f34524883d1b762b2c9658d3313da03bc4f554ff909239b46e881ef1d7553f63a7919a9fa3211c7e883a7290d53ee2569064a7134e249b154f9849609340655179a1f245e2a7bd39d235e373aa7ad2d5280153be42783ef280253bc1a354f38e02418a787cf0f1cc551965e98bed28c9537e5e28bd717da4bac5df8dfb17a61dc45f48c372586537aa78ca95248553be0818e6ea61b09e498654ed88d23caaa0ac72b0996505298cc84d103619843b39318a9d7197c3289074a11715348455193a4ce464c97554e993864f9aa73d02110da408aa72ce5d2799538e99693cca9c32e646d454df987639348fd54dd9bfe489aa6dc4c92561536639b8feca33b49f48ce54d7861e3bfaa6ac0df061e42fc75454d3a9762b2aa68c2e105ad533e736823ca8ab2f4c8e29454a99b043c6e852979e1e378c94b924ea99727b407589eaa9930d3c4488348a98f45541f78f3ca0df0e941f582eb037641baa62c31d25aa469489b54c3907e15342e3940b1e25486e01e83a705ce486c11e549581ba037ca4a8e78a98327aca23c0ed288d52fe7898fd89ad3373c6b48f2aa97b37846fc54bb9f822ab27becc5918b63c0c1bd83791ef952e63e8938a9b3336647b554b78be24192a5acac1158650960d89424a967090c8ad54b1825e4f6aa34c1c501953c968858d331c353b16423820f1d8a3c94a549468a92f2ab4565936b292e3b32a57c379069d52b68858e1b29572b045618ecd036a06c47db4e6598a247ec87f8c3b186e3cd473254a99582) (ReplayFast.packedGroup 6 0x375c0358eb700e206741508e9b1a7e143c8948dd1269a3b3c09e91be9c3730dc5da8ef521d64b44900910b1c362b0c7b28ecd0bb617749035495811e0c04a4a8ef89e17112c27951898c5e383c163915323123c2c74f88131eee216c3a586f51bce14247e6546d9082210c2e08844aa0b4e743e052079eee36e2a77c5c11089525606e80df2492525485f83732991502ea058840a20f4924913526d81b649b29b8c83f0c3e4dc2a05c845107e213495e87651916213c3ab8c370ed2451c4248fd1238a3efc524924721ee48c4869883d260231a4a058f13273a37548b287c11e5e2a5455190db220e53bc41e8845238a3f4442492bd228e21343ab8765109e20fc3b4940b273a3c4c8b293010f823cbc8838a49248e43dc8699231152a2a8c86d87cb0faa375452d8c8b186e1d9c5bc8fbf18d2352c20788b915ae1704a25937f155a275c8f9808f0602394499693cd245e2b8c9c08e55278a239c7fc8dff0c3e18ac7079207109a4af43b2884f108a3f444738ff91bfe212418091c5011e22e42078d4b26021f043e587d50eae451c41e872705921c8c7478deb101254141f7946d2992040c6a092491df24b1c128807525e1541640992291dfa176ca82520797ea540c5b1923f170a43848718bb51dea41cc4e191c7217636ec56f8fb5240e499c5e190ed25a2490c93994f9258e094416b80dd01be029c82f94a4a9df53bc5da8f6713ae47cc04783011ca24cb49e68a9f1f664374847937b1796239c2e09073155a270c8e390bb1b762b949c08e5526da3a0c77e92290e4e23b47f586930942408c8d28dd30206197ca18834aa6db296c41f8b79188e21346ae936d23423c0c85990b91f6a442c9828b6f1f2e2e148b18da921c2499c5e28bbf1dea43b45eb8bd317da2fa48f1508f8602023c42781930322227c74391a51b9a423c7f5905f22aa3bf412881ef1bc2510aa61ce0f0bea54127b3c83f0c523d9aa52d1871e6e5292839c73d1a5241ca871c08f26020b8c1f793bb28da086ca7c810300ea37329e2c301011e064c0c891a51b9a417c12881ef285b525477c524380e62f2c900910b1c36490c7668de3249d54163d59076a20f1704421540b8b8e21127b3d3e3107e3d9ca05846911b615247008e830d3e1a6483150238602023c14281931e6e45bc7d880a7049a3be28b2c46522c94d2e11f82471f6144de43c94c52962469489b92fd1b9a4d2c7d84f67907e11a49f18e011ece1a7c77e5409812602544429153234a3a1c82f824f2245533e01e82e7299d4af69808fd91fa141ce225934d09e63c9c0708ef89a53128c420513584f20b8c8b751c59fa221148e29301109a20ec26684cf1e263f62880d10118b5415e41d873d1d2e112c9cb53db808e03ac06751c59fa221144269301108220ec39e8e9708963f643b393969aef07bc82f4fd1909220f442383a71fa200f4173947a9fa33f444248879107a35dc423884d0eca213c42083a70ece1da48a388451076182491d84a3041e4ffc6df8243048e471442194b1272e375497e905f1b9a4f6c41d851f038a026482b53db838a02646bdc0750195415e03a80d6a0f703b485f51c58b8221026bbcd77108a3bfc4204fe5a5fa4fbe10c93eea7c34f849614e67826204bc6e64d6da486442a6bbc83d108e35dc01e884905ce0e9ca3d5503841e0b9c9c690a791724ef26bbd3011aee1ef29f7c13127dd36fe6df883a9aef21044238849041e2de47e18b651492491c87b90d3246235dc72e93cd154a270472d9493154220ec7e883b1078a21e44228c471f7e20f463485c91916429c5fa95031c06132418094d1176a35b461b83a723a2399c2e088449ccf210c5568ec5038a2ad4683947515ae2a547334d6d908e20ec424820f1c060c0476994d11ada128c4078f3d0c9a4e5aa81d0a7108a17246bb8fd118d2540c7f285c110893f9641e8849108e083c1d391d110f220ec42193ff1f7e270472d94931492491c87b92311cba4f345528aa11f6618246458aad07620f147628dbb16f23f0c5b290d321b6437486f90e515ca4e0491f8b851736499c8748fe506020714a019475186e311c8e28a95217551d6a3a8c589fcb14047fc53f18f4e316aa81cfd12a06210c9f881c510920c044238d77107a213485388451076083c43c9301074e1f1499f93ff0f921f3ca0185c70b8a3f946e78ddb0cc21dc4838907b1bfa20644098f211df23fbc0978103063a415a7f2c843038a21241808847041e20ec43c8dd51ace3a5c1748ed322b602641218e6d1fca04bc7438dcd0636417a9f8c849108a213441d8847041e20f498083a70f8a4ffc9f887c90f9e20ec3048ff91d3f13fc31784f51c1e3a6aa81c5c1108947165fa90b31f6a47146d48bc521da540c9688bed1d3d4c663a092d6a8070394a0150a7908a1a0c34293969aef211c424883d1aee00f417383a728f535de98087bd10923f441e2929d107605740af8847108a20f46bb90a7108135de1d391d11aee380c6b684d309920c0468380cf01964c640af8159107a35ec1d392fd00ea4b549ed8dcd29fe44d40828d2920e60b5a98cc84326324af26bbc841107a211c1d3929d1076056c0ab815d02b235dc41d84a3107a211c1d3929d109a4c0417482e11d2e50240218d6720463ebc7168105220e39b434495051d2e359c3419396aa0b1a1c98c8da720c6)) (q (ReplayFast.packedGroup 6 0x48a438190511f9207049f68dbd207534ce5fa93bb05be34cc9eb8ec49f33023c18083fb115622e4207830f1a96532475983651f3206440c98ef9230e01349784ec597964802a40c8450b822102839ca6f031629c2a30ce5729c22de47c85023878220fc45c830f0e7a182425194db0b82210c18083fb0b92408c2e088430b920fec251873d11720c3c3409460a047518481184cf011e41ca811c4a30e7a51846a884cf20ad36b69e28dad1089528e9e2884521a620f4a518845278a22e498090230fa23af43e0929d271a2122a51d4a310824c0439e84a329022104340867b272d52063e0869b0d46212442086091172103c6a583c1107e536c2e0884329020c0410783a7061e41ac7588e0305ae534416e822d1e7a3afc8aa804729923b1475454a3a946212273ec1931cf9518699f93971d66192ca6354a390760b9c01e8841074e22e46a583c1041e20fc11e82470b82210ca4092b109b6380c16b54818602083c1d683a7007a0b9ca6a808f280e08f2762d3ed22e536b698088410fa23f643e08dad0d024e5a811d30110761cf43e88fd90f8236b43b0868f24763a5c42054d581b2037406d94d4a7231c9c9c8947b91b6418a9e2c83d278a20eca3d8848a6d706e485f547b908e0b9c01e83a728f5351e0c3901aa78b211486993c5108220f416382b722b6182470188471ff24cfc2e485c11bfe210c1fd82c71172103c6a5884925c6098404c809b252e3fbc895811521363e1c6a38073241a06a47af529790863fbc08a92609cfb210c0e28e7ca92f2ab44219497252e4daa9e2cb6515ae292492390f721a220f48698845278a210454a8aa321b639645568ab90946210c4238fbf260231a46a5884916f20f041d68fc3041e408c762883f14b643947698acf29b62994a4489d7247e39445c290c317364f349338a9f156a2b2c7458b6d170251f495e90ed2902182426994a31f6a5182a40cbf529a2540c5da9481177e544485d8bed27ae4baca4c90ad255a172464552ad97da4bac5da911117d24b0c72692ad222a2f2c8874fb58d0a1a0ca1c52799aba355c93c53c5908a17044205023908e083c12382ad22b551fea3f8a6e9b7b3e646de510b95822b0c7b285f31d1d502e537941914e14d567268c511db6318487f9354a1d33a1c7cd4e559ba63a0c8324ed38e563b4a86ed0dd1ca94dfe9bf8e54a1bf437486f4e59a6fe437a76aced51cb1398676a8e60a4cf499c87452bda4ce2f12918d2671785381e7039230a1ef43dc918538195ca4e029e6ca7b279933b66768846a93f527c4274fd18b822112a25d44b10894536701914ca6934d2441d54dba9b621128e2c5c110894cb62e088449a43348441d52b1a5622112946d28d108d4e869d0884ea6c735849b152e399b24b8a84ccce721314c6630c9318a75f170442254b1863a52c2837c40f20dd44260469108a2bb457442552a1a54220ea998c67f266141c6838884ca2873cbc8a154958b82211270cd2831c3136de1888db69c633c9c71852159e4e20e42354e2f9e4e38ba68acd152429434e8698848a8db00dc06d8173008a409a869c8411492491c87b90d3246251b44229495099e4ebc99693cd154a436c26c89d7107a270c8e291f325962a847d990dd260221347e892bd2816540c5b190df1c06442c180926d0d0251dc6ea8d511a9a353c5fa8c471f7e172464590232a062d8c1808aa1260251dc61b8e031a96103c45c8ad72a0a3f645718f2f228e4e049e2923f152a398ca698adf1f6a2db48b18b8724ce4384874942d26023f648a382e321c64eec43f8dd7230d50b65da942d16f22f0ca818b6316da2fd45c08b971b5243b49688c69177e2f645f692eb24fa47ec61d92c317d22f2c5e95023a26a408c5da8bcb226e2b5c5719381247e2a8461b8c691fb22a5473194d315be3ed46da8c5b28ea1e0403980d929ba35a2a16cb8d28a60924a16510b908a210c2e08840a9e353c48855495a60221347e894951b0a51b26a1c37306ea39e28c3c30126024a7412691a50f823be40818f2f01ba037c8c34fcf85c63f3aa4acf131fb153de78994f6a57b19f495584df09ba4aa4a7b540b909e1d947ec4d8384f2360a77dd2491df62162a36c84128da2124a0583b1078a21e442692bd0eca213c3ab8769228e21147e891c5107a4c042e38f132a0a3754797949525fa41bc6a1939f292a51b442692bd0eca451c41e8757109e21147e8940b238a21242e38f131baa4bf4a009155296254245da906f1492491c87b92310ed22a54551939d15ae0ec41e28c8b186e2de46238fbf21a631a4a7e92b127c62fd49a594091cba2e348b78bcb279a1cfc17382df153e3bf45b18d331aba3c0c712539f811e0c049cf5495a60221147e8884d257a1da48e28849281621e42e395051e5e51b41d883c50eca213c3ab9147107a103ca4a94ef155a213495e8765109e21147e888b9281620f48e2946d15ae292492390f721a648c48a3875726021da442488790b8e541454a8aa321b64dfc3e587d51e2637549ce94b119162de47df8c6929fa4ac49f18bf51cba4f349178ae32702395499f88e71ff218bc3108e0f23122f2c74f94930e7a34a47855493a75e524c6dd90bb15be3ed49828b8521c2386c73990ab057e093c74d905f1d6e375c6e64e73a28e213ca588dd51bfe0b8c1f78e7326e6532484d91a5020a) (ReplayFast.packedGroup 6 0x17243068d21082e457c1c58ff9231213fc27a84f91d8a4b8c746884d266e197c3308dd3272e14fc2248e010f6e484a85cd33f077642e48ed8051108217042e48843038a0c5420b808f060249441c590e71df20e4c6f79248a2ef105c8bb51dba3b642e499f83150776105c142828322be0e2c7978395108e210430385c10b9217142e38843250a423c6ea844d1b9a54248045285909a3eac1fd832f2125476e85c83150776476c20b9284a3b721042e08843062a3e5c2e385c50b92181c85c933f0776105c8af925107163a447d891db1e5e0e541c9884d05f62164423939d211e136422691491eb63c9c234817f1e2d423e73a94f6a17342e44238417211d3e5e2e0884308220fe476250b9a70e42e47cb94131082170442186bb038a17142e38f1b0b9201443938133267e0c5420b8301211e3bb46bd87d92076376c8b391511df9504e39384db108217142e38f1b0d76504a7cbc607108142e620b938722ed407680e83469fff3c446988ffea50b1aec1c594fd250942ce74393eaa6db3bd4875537b85ce3a1c969508f85ce4e1c9694f6783e2098412f54a5826653e6894816ca4874d046e64d41a2a60b427e6d1c126de374a6f3c6070a8a40327a2ce4b1e89459e8b38846a40f0fe41838e08a01f16648074e7390023bf26c0d36121053c7e37f8f1ea2a345444204def87f237ba857ce4b2675510674194411ba54e7e26489c2aa134a0c85452e3a5c63a4ca844eeba426373a7a8d20d1ea2405289ed2f7227944dea019136a69717444275193957231845678c512912464a8dac17d1ba146fe0248f109e3f1bec74184531e3d47c67f782d6a00f17244275459a58651645f44d2da2a60b5a6c1cd83109e17244204d83843e360a8f3c7cd0f8d469e0d4920c9b070c5420b8841223a0eec6c186bb234e229c1c591e70776469c453838b270e34b28f3c83b23ce128c39594c7267e4e1c7fb4d2d8776469c453838b03be04e469651cb909a312476d91caa34f469c6c14ec39076128c76151a7908e1f64393915f223a19f48d3900708aa20ec35d94fd00a221041dd87d90e4e181c88e91f1051651ec8df91b51c52210c9c38f16a3e3014439386bb10824474180808f23e251ec8df8de12696210a6c1c3bb1b06229c1c593871dd5360e8af8841223a211c3ec8d83242214ec423873d0b8e4e7a6c1c83b108e457c4208607223a0eec8bb93bd0602360c143938705da0e2c19e90af0a7e51ec2298f5b1b02402a857d3871082181c80490af26f23a1c8df8e73108551ee77e8e8328f546fe2e088409ce706448544e1b866640daa84c13b2a11347668e8d25207d36ee2d78e0e9cbb210c0e28e5c9e17384c694cf892909524e227909f1afa4892696c2e71d793c7e78f8f5a9dd70c041dd933b1dd634b411382291d7a04e41c55177843e45da74fc80f23d1462609d81391d0d53be97b87229c4b05e48184e5d90860fec08b8f86a46b210c1fd9234a8130e747084e139cbe521470993cca697510c6978d3504bd4d6606c9358a7c7213408683651be54fc69f88c589af704ec09c8dcd1fde35ea9f5c30127d5542609c8dcca73f211c22a87d9273a401a727ca95153e393c4204d8581b24be2a6ecacb270152fe34094be9c67451c3de5193a47e49f45c291929c7f38fc7194db59076114428c90669f3320ec2678f98a26f03ac6e84da99cb636a29dcc83b13864ee29d2c8f5274947ee5cd9266a1a74f5c7e08840a53f4a7c8694da99cbe5212a35d46b0f79438e6fc8ddf1e8550b616f9172a92321245bc8fc329214ab624f8e549edf4e747b74e6b9d06169c70751c7a38e42ea76aced51cd5544633e87c0a9fb136ca7e52f1956a521454f5187894620eaa38d0eb28e13b1699f85c9212140ee8aa880128015306a6089ec9b7b203ca0754bba7ba52ec85b540f8942503a7e4cbe91c794b4e04792d2a9db20fc31494eca0a34c145c251939736464a794cbeb1c7952f6a5e8f429e6f064c79b537783764dda75ecfef25a553ce24f94f29c9f398ca694e9383263a4a730ce611c9d50462e48844a92f525ca084d338b3e168442d4f9990761cf42258e96a2c739448615501973648c26a5cbcb221d520613c82e11c81408e7438e909b5b01d48265407848e501aa51c385294551865b19460a6474444991508b9d6e422aa51d4a310914f165ec8beca947210442285c929462d8c56b8a49248e43dc86983c114b6299441e8845278a36b442090231386396c86193cd154a52049179489247e210c1fd8aad21a2436c72c9301107e3f6476d8c371f7e31a46458a95153e2ad46a585c725621364789950107a20fbc5da8c4909b62fd41e0883f0c524c042828f2b1bfa4984a4b8e8b16da2e1c8b190e124ce48c487692d121f2432c76a8e6b21823e346308c5124fa4bac5f68bcb17ad54061fd88b9061e4cfc7594d4ba9022ab4524924721a60f0452d8a65107a21149e28dad1082408c4e18e5b21864f344218a95153e2ad464594a316c62b5c87b8aa5245e522491f90d121b6396441d83ad1172103c1878c371f7e31a46a589d70602023c8f9950128463a2c85d8b6d170e458c87092671f3245541f383ef24922ed477c9231049a09248768b79171a2e04a3e8bbf17b22fb487a8d331076023c1808d4b075a492477c824924da22ac98082b91d7a41147978eab1e52))) (q (q (ReplayFast.packedGroup 6 0x4046ce5477a8ee211a700c6851c0154d618f9534a3c320f430391e0a6ab2f2c7df8bd317da2fa497592c31bf64d527dcca7114de2b045618d890bf63ee2a57d2831c2d51261f79449295e3b240828dd0a95f079ca57559d8a8a4022acdd59527ad56664208ab5275e2ab2acacd892b294b8e62890fb25c5404e0f19012a30f3ea48c38dbeab2f4e5c422535799d233ac42482111cda07c41da9356ab2b3f0476688431bba4efc6e85593907e119c2cc8e7aa35f1d9c8d74ecf8cfa476a7cfc83f1f3e21e47675591a3b6563e34186852a8156362e088449fbb3f7434291da9fbb3c4c3e2558b872a1facac553f5a3824fd49274d0d9a1a3f748a24d439a864922ac5cf2f0f85562699f85c91d21561e7fa8ddd1c2954d61ce821123f1459e17191669e5b3cb4a9a54f7842e53da708cff11c2156166e68fe127f5560e4f6913713d5560642783ef061e4a12abfc279109555f642683fb061e4a8a905d20b1ba155ee41f87eb1c5555e6797839523b555de6c1940910794bd647492f4aaeb368c8415573a8fa2efca8b5571a586352e6a58beaaadf105c10f91b4aadb0c3ca9acdd11e9254d2ab5c09f01464202867d0cf220155a66c1883ca36b09e48da5567838a01440b65167907639e48b38dd0aacb126495055639d024a849d1d3d3108d4f1e9f393c6a59720f4082816f29cd508e72d9422a41f483c965883ca6074c0c40e884ca6e338ac9b893a2aac34cac88e9042aabf132424f873d0a2e42c622a860d09e54ab66af8d571aba4ab268dcdcf08d240aa9efc84704224f7a68ecd1d1a360d12703ce0714de43dc9238a49148e226c5384e2d908e4f4c7164f5184223d4278fcf1f107936466c8884aa9670834a5953ffa7fe20eaa5dd4bb10814dee107937aa26f147c89b5493a92620f2a3dd47b109542de92090b6a82b1aeca0a53fda7fa20ea920d241216155764268843021e49846938df2aa1b4904a8653659ab24d92a0bc80f282d4f6618a9147061e48749ec4fd79fae20f2aadc5c9108950261089408a6ef0bdc9bb4e939d26213aa79d4f31095503ea07884a9b7b36f44254ffd8fe23ff2aacc5c11089555e2e08844a4f3357c93c51af8d7a46ba848d3010fe53bbe4278eef21215496a928844aa3b0a04a8e50a5841a429281fcdff207d4ad695a8844a31708848c55341844a4d0270ace1517bd537ea6f8f0a9c27384ca715555908e0b8489852f5a5ea213aaa9c417042e5202aa8cce519c2493aaa7cceb19ce493aaa6c84d061e3eaaaa5cdff0c4e3e1a824cf2f23b5467661b919c9fab3f548245391a722212a89ccfdb109954fe423803b2a7d52ce0ee94b322713fce7f9883caa934cfc8aa87fd1fed551e1ca8cfaaa8b38f45f48beb1f7e2edc8875543a72e2112aa0d397108954fe1339144a8f32014405885aa847508ca3c50058c3a4012a9ec5c9108940de4269037112e40caa9dc31522bd54e641e87d908aa3b82a9bcdcf273a4cf48a45103a142440c7175211907a1f64908553583ce532270acbe125763852a99c133107954c641e860d25be4022a46c339020a0cd49388d0f1bed4a6e94d948d01e23d22908c53b242154be18080511a0d54b6340934caa570e7494454fd8d7653f2a94d39710895466a8c884ca3e30c048f855279cf206bc924552591ce3fe28edd1db0f81548e44c902caa43380c26982d6aa3f0b8c9dd4f0b9e16538a911c83d0c1a488aa8ec06b1e6d4f264238395279142960f990a4aa372134895951983e23a92a8bcbd921e24b4487c90cb1daa43047c68c6118a249f49759515a83e2fbaa89d09f1d02419c75591ff2101370e3e887bea9bf52147f194e2a8f3296c41f883d148e3f8ca3c4f459e8a1bc26b2c7050e1a216a93dc84d07f649ea909c75724253f5e3099436a70f21349c38dd09f8b1724422550da1623a2a784c1c526b14bfe7559080aa1707a472351e39b9a45460f083469b7f3ea46df5395908e0e746708ce32729459e0369044a4873fc49215413872e4662a50c8472102410c75594a0aa13343c7aa5099a13206ac0d988589bdf187c3158e0ea50b4a1442751db91fe1efa909c7eb0f893a368a387bd0fd60c3c4264f0ba19a20fc52e8a651e1546ae54f922f157646aaa69cdfd0a9a3e1a74ac83b09461cac74a53298e7e4ca2858ce5b219a2994a428aa12162534c42052e398c247f67c691fca36b0b8c96951c98fa61efa9b2cd5b08a23d5aa5dd0b5297535b65568d6ca203440462c546980ea51a2a73d4e710794d860f391289b03275c8f992449af720ec24f8d7aa02f212480b88b31d753b7641e8edd1b024d849b24d81907a3b746c051ff85da47fa927ca6f14e2493c41e8fe3107e47248da5349832e0654065503f9d6e14340654d1b9a36347c81f525da4ba211a9aacc4926aa213295bc729256d3d7e6708ce319ca3d7a912c453244953de8a5839d0715360e10f8d82a50b0fec7594d839b06213c7578840a70f3d240f890369af720ec39e845520d14df678d937ca1734dbc7be4d839b0621042e08843038a171c2e285c900a242e441d933f062a0eec20b83011af6105c18a83bb1c06134c8a684cf27664e1c1c58395250a53dc4234d7ba2b2211c1ca838b270e35ec6ed939708924d243959189a3ba39026c1d0b9107613246c1884122b2211c1ca93ff0a2e0eec18a85c11086) (ReplayFast.packedGroup 6 0x213a94ac1552529569e10895a69a371704422533da67a346aa5dd2412975524ea49883aac371facb0d54e78cfa539a7b6cf6d109557fe10795fe9f3b044c7ce53178fd64c5aad8d5b11075492e92588469ff73fec42751eda3da20ea7b0cf61109d40163eb8733200946be33d91aea4573564915562f8e9e4a443915625ac4a270ca6f96251386396cb17884f2c423c2ca7186071d82540c4245621ac4a270c72d90cd21ee2a9456b962126fe522454a91aaa9bf2b5c72d90cd21ee587ca6f85c12c554876980957d270d3c6e2e385c5273958c62a2913f0ca6203c3be537d8fb2476a9d7ce771df95896b17884f2c4a134ca8188489c27474c29f8572ac4b2b5cb17884f2c4a2d9470993af13ae394486690f70b8258aa9d7cad7275e58ac70394db14b958aeb10962a9c271824709860926fa3fe42e285112c624cc49485631aa0621229bec5c70c123fe42e2851526fa540c4244e1393ae39448668f0b29c6384caf885c1148e3fe499f85c70b8a210c2c285872c62023c22a8f1b2056376c42493ef2c121f646e6921d2a22040c8545631aa0621229cfd39f13ad567641e86072b3958be2e48844abdf436caf7562ba6fe58aca44562da9124dfaaf7d5ef26fd58ae552922eac533944866562595ae3964b12884521ee381c92390cd14ba29247288e5b13ae270c31484c90c1a3fe2b11d623159d56d66c4955126de56d2b13c1e51f51589686890db152a2a8ab11caad157158868688aa521b5587e4eb91f31f2958766748ceb19ca4c0c40d9386a33b213418695e6a1a7083c10f8ecf108d54ce6c1953299ef33dc6e850b5a16a434a8c6cc3721da4b448c6919ca6cf4d9c41e5609860258227f0c8bf266e3f8271ccd6f1c714ce6425912903ce4cec99c82b520a5586e70e9301107e40b444c9316ac3352c48d254d1841e5342b0bce6d04564072935c3951c8e49aab0ac5c91081584e1cb914b0715584669c834caad3137493b92f724c5457e8af9568ac1f211c42581e904f25422adfc1cb060e56fab06d39d2351582e94e8ead1adb46a442350d3a1a635b299bc84703d24a32857d0af266d58260289468a9cf4a74a8f88489fa71f347e95361907a040c097919926c2539a8f1c83d07de4b2c09892d523c53ede95c94cb1f6e3e0ab03d2cb1cf14c868889320ab0b452cac2501f99c604149e18d15203d411e82381051fe5548e80e8dd0a33f20fc0c1919ea4a720fc1e0811724a607140289522a33f20fc0e2919e9edb203c7b64f0d8d7a3c3282fc83d23a6181c8ea8dd308a63a9c7ad92831e5e0d1a6a5cbb72222352a70dce1b20bd58168de883eac072124135900099ef33dc67e8ef8ac031b344274f918ebe4e5c42054e1a9c22de47c855ff85ce4b4aafec307077e3822929c83f00a20f049294ea5909a07cc7525339854a0a8c99c52c1908a134c9604f4d9076134c74b51eda3da3d32afdc83d0fc2113480455f98fca1f2c3e3522b9ac248aaafbd301076e520aafac8470e7a3f2aa40d29d2901387ea918e1eabe7211430488409a632de442490e121ca3e9c91f52e3a4fa4b8a7a5c84307f63d2a99dd33b1a623c429dec2e7041e4ef29a8c84906024d42af8c83f14b63f8caec55efa3565222a15c83b09a650aaaf6c33b06823ad2af5d1ff22dd3d867b088c51d6557a68998e90a847508c85d4f9f9f3e20fa7cecdfd1f3a3caa9dac661276935966b28bdeabcf21340f88363206d43868708b79170957968d291b4abc7173c84750c39cb6430a9e0d3c120c5578613c8d0cabbf447483153c1a23a4f02aeec40f08262162874d3ef21d1576e028830124e53b9613c8ee4a4a720fc08b9252a2eb48fc8728b851dea45d2a4bd4971d154a9e35d92a6a52b054c94a548ba572532ca458f82abb32994a4255d785ce350290ed1470f7e1f1c18f921cabab4bdc78995b29a1b4694a8f5047a08e3ef468655d3a6060fec42693130b2a39ea83ec7651fb550aea15883aa85b0baca165547aa8e211a83cc84d20f223fc83e4fcb908e11547e555ad842256b2ae8cab9159d573e7ae91c8a8b7508ca2d55cd94de29c42d285ab10b551de10f9476a7eb4dbc9fa55cb8e5636d625184f2a39f473c6da55a1ab661714ad055c98fa61f12ae3d29d0422520a7cfc10b02de3e7aa26ce83289a374aae2c04902e605b297ad2f5109d56c630495b0a6a321240f99350a27b1fac89e55c3907e1524a765023a046213a905c1d91aed56deadb884ca84f112ca1355c1877257028fad14706fe47d28dfc8491cda0f048df920aa9f7127ca7d5427a84e211aae0c3f91c1151de94e820f28ed56fe1e28e08a027098480955bd90922de46fc90e4ab7715142b955b98cfa1f448ed4d01952a52ea682d3d32a25508640c862f0fd2508298bd301262d33b6425884703d223046768d051a0242026b2cd6517c156de3f58ee2ab6b4efc7db8eccab671fac3de55b1893a4a82767c7d91d9d56be34a8693201156b61ca91f8a3474ae48e091a3249d56ae79783950f8948de9819237212556a642382f3007a449aad3c39507760e2a9fed56327f956961ca943d0715568e0289402a16f076c6bb54fb8a2e1c04a7d53dd9abe356c6b0881b2881393e9078a952176396c7098e4f10824f7485b8d891d9a378c9274dbb8b8a2102750cea11b7556862e392f6ab3f210c08b8fa09b3b)) (q (ReplayFast.packedGroup 6 0x458c5568843152a3ba4727967128c556d686395b51f8142e6aa890b8ad1f2ab4b478842acb32db4b2c5189a31241aaa32cc47176a30dc5e593a72a022f5c5f6946525d651f493e8b8122f22db462c8c5b218e0de43d79594a4af0c6ca58851124ae5a9e7f79608a34751bc8d18e5e9d13593c74456a59ae635bc7ad4ec1a8de3b02b51d46f1e1d5a86153924eaa0f21346c795069c5b35c4716569f8a22275ab4ec03d2ac55a6e2e3908ead3319ec8ed5697a90e4ffab4ac1170782387a71fcd631c7d5a4eaad884ead1b5a349205659a9c65962b47ca9522da5a3a8e7c73d1b694fc662c8c5b27e24acc3d691cead232a54a31568f9f825a36ada90c6acb72db497594e32cb55a0e39584d30c125a0c7a6542b9ae235bc6da53d3807a4f4ca15527fa1f2540493f4e3f9ade38fab45c31d23315a263138d089c5b35bc7405053909607a41f790529c7f38fc7165687909607a41f79080ac2b5854645550b841e2122774c9d71ca22a5454f8ab51082393c774924da99652aa960c07301b20352890d13f0ef94a2696a834eaa5754ac42352e3977e58fab40c3951e5e1efa67ac4cf0c1a11242794f7f9a9e35447bf565194b620fc8ae92452ca133ce09d883f108259d46ea8cf119e604dc41e884919ea5a0467792e3292a210c94488472242212c1ca9043223a4b04a1c8fb50d8a1d9c9315121826e20f409d883f2d02211c4248cf519de33c467992e3108252544219675251259546ea912105ce212cb3a949510862114303883b1e9a134c9c794390946113c74a8dff0d8a0c0477c91370a5237846e98e832a1d4a264238395062a21141f7925d25124934a8582f1107639b49c78073267e37fc06a92c701c6591aa32c84b176a3efc5df946499ef341c67b53219f5a4c82b40c137107a04ec41f92c11baa5a044205325882e4c92b40c8450b8e5a02b42cd3506915a0e07095caad033c4c92d567fa45e46aca4a8a96a46354049029230acfb3f8ca378cfca4ff2f5c93f91fc99fb3f8c56b8841292a2ab4760cab51f814b069608843292a2102960ccf3026e20f409d883f25c64b0442088450c0e20ec6788ec1109255f48ce8e7906023be28bfc45322fd344635d8efca58321349718137107a4b0442183fb108a183409d883f1d824e3c6ff933f19e633c467a88491a222124abe884d076a0fec18a9387060233f2b3dc8431a2301cc6884cfd99fa3be2b3cc1e9047959dea489460a44b20f43f0931d23a648946e952e3909e21142e48840a64344449908bef1c7a43d4971519d909a0ed48ce5675908a136c958559995ae20fc41e91bd29ca51bcacc8fc0a0ab414c938905510763aac8ee860920d539ce739884aace720f41cb92caace34ae492755658c125592b37c1730092409a785cb6d1e1536d63048db4acdb4ecc77b566b87de5002735cf271cd559a641d91f31386275c56b883d1fc6291c42094f12ccf525455655a7862a569a963cdff0c4a344668892c6accb20ec952849d20d1475641e860723a947fe8ff82d2ac1f211c42583ef05c2583a6a5d1ff05c23cf272bcb6f1cad4c869908d4aa067213481c88c32065404e8098846acc742eca3192b928fd3d9e1e0805106023d9a7a1cf43108e3f0c4244df99bf22122b30c8471ba239b4b21565f9cb657c4524564385ce590ab2ecfe322c6518a8aeca5b22b9596e5f68bd72cb348c45bc8b80acaf0c049364f0180ea014473c808b1e01595642383952ca54c1e3429306ac4f211c1309626aca7211c13081e51f5d4c2e41d84c9261536be41d8dd323a6113c6bf852f20b536ce6d98daf20c54b6604d92d8aca351bc8fb8e5e99bf212466f8cdd234a4d4267eccfd1d7d4d3e6ff8ff8a79b07948ad4d6da53a083c6b653a388b24e8a72dce5b290a4f349a790c2a6ab2ed44258bbf17b243c49aa4e1f9c3e20fa7e0ca951082431c7458fc1155a518ab27c20f109159361078848ac97105cae456498f4244fc74184a12c6d591e1fb83f9241948ce6e9913f24655916736964380724512b20cbf52c7f2f5c87892d12a2a2f4ca8b92eb18b2316c72687b12586561c5f44e65a90a3e247284e4d9c9a3992b1ed30107761f12b1dc84d076a40da8cbc7e1232d58e6a788facac6f212c40790609cd701447954d338dfe34cc7354f4b83223d2aacec83d0fc256727bfd23b0c1a3dfa6f3cde7107958d6a448d30a76f3a0c9db56339a0248ba7acc8491fe23d646e650a9a0ee1c2c3838dd2ac57430ca31559d889a56729bfc34d114e0d226fbd3cf203a37da754d47521f6432c76a90c11f1a31846288c47061e3aa2728ce51290a4f349a79162a2bb58a453293cd2be229248b153a5a74a212a6d4c83d148e3f8c6d456059cbe51bc5248fe32c0a291a9d2c653101e4e948ae55efa1aa57bab16ce631a02436c917962cab3f567c4264f95ac523e52918cb9d24614af65ce92bca4cf2e7493350e197364af2982d30521c1538e9828b86a47f48fc8704f0ba47e2e1a9c0cacd27013a2e5668e8a9c0f381c55156219c0e2a92868ce0721a143de87b8aa29a0343dc5524e63a1ee4342907d20f1cc542ee90790ba9cbf483c5504e5b9cb6397a866ce5b219939467288e5eab431d5cad05371a6e220fa7a8cf51108d36461718d90ac631f84b184e139aba384a920d2411a0152cea598846ac2f089cb0b55e9abd2) (q (ReplayFast.packedGroup 6 0x583c8fd84a31f7e368c5da950121da468c317862109f2505467a8bf50e6e4b4488090f923fa3184628927d25d62fb45e58bd6a34721244238fc315ae5a7cb14858514ba299473285c12c665224b168d3116f22d949d391fb1f7e5404876820f1ac635ac8b185c91916213c55688430bfe5ab46e492a717ea540c96889c123462ad4ada91ef177e2f645f68bcb28a9583641e85c70b8a583441e884d0b8a1824b57884b242a4c4496e91c90fa6151440793971cea369cb2452159092211c7e18ad72d3e58a42c28a5d14ca39942e09633291258b46988b7916ca4e9c8fd96af176a54044258fbf21da128c41e8d6d188e213463485c91916213c2ff85c70b8a30dc90a8d6b1ac6476c3de87d71b8e5ab431084f9282a33d45fa873725a2440487c91fd18c2314493e92eb17da2f2c5eb5215ad5e212c41e884d1fa6171430493971cea198490a862f0c42143c2848e991d361bec8365215a72e30dc42488471f862b5cb4f96290b0a29745328e650b8258cca44962d1a622de45b293a723f65abc5da950110963efc876883d1ada291c8b1884d18d21724645884f155a210c2ff85c70b8a182490a9105179618d45eb8bed21ea428461b88491f865a7cb14858514ba29947329633291258b469891fb2a0243b45eb8bed21ea291c6348aad1e5e5a04ad596a50d06371c8818bf52a06369490189c113da5434a789200a143515497b93b50f7a44746e390a11b4a572c9ff93a31d69368e79787d90b92213c423820f2c1e128c3e687d70b82210c2ff8dff0c123c9c1708e1703d20fbc79d8f551c32375c6d1862f09f2143c2848e0f19ea1b3c74d5649ac921df2b56c8490c120c047c591031b4a572ca81909e9f17128c304942b1c5a023c7694dab9096128c718d06323ca1cdc8c2506d9c1e46148c0906ca8ab211c4248c47109a2fd4a8192eb138239348d192c3156a2fa4ada9454ad5f211c41e884d1fa621246b685c9109e17042c2860904f20b84b57931125ba43ccae491c90fa638c49cb93a31b8e36ac6f384731b463e2c881850f0a125ab40f48ebd1f464b7a75ec847228a5aa473656af908e20f44268fd3109235b42e4884f0b821824b5784a31d7a37546b58d6323b61ef4b4087d71b8e35cc31084f90a1e14247078cf50d9e3a6a6b9c849108616146b9831b063a5a9c96a4ebd908e07a4170883d0bfe17149cb8e751d7a18bc31084f90a1e14247d192df1b6a1b5474d4ebd9bb6172442783ef108e07a41708279107a21242e088430bfe4cfc2c28dff0c123c9c1808ebd081e5a0c6ed8849109e210c7938f2f2d0256ac8a196a50d06371c788910323e2379418e9574ad074b7c6eb8f55063a3fbcb4191f0ad5f211c0f482e10b92213c13c8849107a35b442685c1108617fc30496871d565abc5db8ad7107a161452e969f148e458c2e08843155a58a45328e650b92213c13c88472d562ad4ada91ef177e0b84b438eab10923f0c5bc963329122d949d3950103d258b469891fb1ada311c4268c8b0bfe4cfc30486612a2a13e428792b3208602cc9fe55159bb630dc5ec90f12a2a43d4423884f04f20b84b54968707de07a4424883d1ada31a4645858506022f2c5e98ebd081e104c7548c37109231a47938f2f2d0256ac8a196a50d06371c788910317ea098c6f28f072a2d3aa6b07933524964b7c8218ea9063a3744059927d23e237848338ff51c795abe9cb8dd51ad6476cb408f3b2c1e33b405992d51b1e4ff2b56cde102fa16f27d1cf2f2632383c74d5683ad06033a6ebc3012a5e500c04793feaaeb591c7594d8f89f25822959cc37188e21346348f2f2d0256acb5295911b562fd4a8b8c5b25661e146c74ff59fea2fa275ec84f04f24eb418e8ebc9ae735cc70b9103250655d2a64c84b07de0e9c0f482e120a65aa4107901d1cda37dc01d823c9a7f34fca644d0b8d463a5ab17cfef2c324faa9f8cbb72a0156c6a3e92bc9ce7212c35f8e72a99f087c8af4fbba2a644d2b1fcb791092083c5b18b6d1702088410d9133203e2fd4b148a651cca58848de916328de3ecca4490512d362edc9188c372aca52c4b1f91a5177e463c6fc947ca42f407cb148a651cca58848de916328de3ecca448b7920a22124b4d8bb72462212c90b88b91f7652c442583ef186e58a45328e652c4246f48b1946f1f6652245bc905110922edc91888b917960b041568bf52c7e2efca2894f1299e27027ddcfbb2ac9407e397901eaacb30dcb4d8bb7242e18244e095652b6253c49ce93f128a22efcb179516a99f462ca678d0f00da078476f91331b9a342c6eb54cf96f221246fc947d17022db45b181e9074e533ab0cd6092c3158be5fa872f2c5d407e33e962ea9eb213c1f794f49b8320f490884550fb24e746e08f5a9a771f447ae87be9b83476c3e08dc71b8133de980961b1ffe3c440858cf69a27344c76f53e3a7c64e1a67dca952355534618094d0a533211c17081e92d52414c99a929922b5555642382e11172414cb4396a903d20e9cb07955522b633ec1eb83d525aa34ec67f901f1ba14c6e98d8fa2ad572a5454f5189a29a4622848d5b51cbe2ad2b48caad156a5a449c04d0584f2211c17081e907de56a468291269b83370484856a983d20fbc687517990960bcc0359686a0cf35c471690671d563e8aa57d051246135ce6b98d6f2d4a420c79794aeace3) (ReplayFast.packedGroup 6 0x2fd45b295331fca31a441e8a4715ae3d5c40794670a8a3cf42e2864d1dd5441672f8f8928dd3d5e61b8bcb176a433472d9633291258b491f8ef521d64b445568c47109a45d4a328f7d156a532c72f4dc1a86a5492b21c847041e099cb2155a7a3164bf2a99d5332b4d59263269648a2eb58ccb16948922e951a6a5894691b993f2e7e58dc11c0650ac42394d110913f2e2e4884e9b831824a1a8ff89a47128c9e9542ba86a134ca925299a532212ab11d4ab2c453b1e40c8ec69a5751bcb48506b909e0c7c20b9022a86b363c42494351b0620f42e4884f2a77087c20b953aa86b17044258d8f0b92213c99288429b8b3714a1a5235956a56d26c7c5c9109e4cfc2e088431b1e0fec187909b07d60f9c2ff8f271bfe16142e285c7246a045c684906b109634ac39e942b273a128c30488491a465a5441e8dc12a7211547e587f71eae44147174d2b908e3c9c6ff8585267e17242e088431b1e213c91a83fb022e3424187909b07ce0fac691c8490782083c8168d231a5646fc73682ff05f639148b9885925e607c48178dd0a0d7213c13c9580a5ff212c35082e103d24bfc83552c1811e4b026c7c84d0bfe171c2e28dff1e4e21246c7969f211e46bc82b8d63239e13e4180808f1aed5a7e56b969f2c52161452e8a651cca1704b19948916f2363c42685c50b8e4e748ed87d91492458c4218aad2c1a46f4acc90510b92213c3e894b1186e1f54797962d1a6221246348c8b0bfe4cfc6ff86091e4e212c5db827907de3bd491890f115ae5a7cb14858514ba299473285c12c6652245bc8d8f109a17142e3939d23b61f64524916310862ab4b0691bd2b3241444248bb7246258b46988ef50b92213c42582790fa252c461b87d50f96311c6348c8b0bfe37fc79393011b8e387c085933b0c4213e46b290ed2aaa2d8c5b68b812ae64c849cb9565242e376c8a98bcb2c7d485eb148a651cca1704b19948916f241444248bb7246258b46988ef50b92213c4258279108652c48de8c47109a31a46458aad0b8a4e5c80f95651bb60b8c6a09153242d4cee42794b110924cec8d280992c314cee42483012602213c13c91bd188e21346348c8b267633dcac1808f013602644e094f529e20b345e5945117ea4b8a878cfd9228e3c4c97494c9213637546b18b6317964c0c5b68bd7170243c49b9862f0c4213e4287850908c655cc99091ed09e63784082901d05c612746f88dd31e323b2488e865f1b6250c29b9d14710960fbc13c8bb7296230dc8de8849188e2134676830119ba086c0f0920b25124dcc80e9583291a2704a8994f1226e51440678bbf059a59026bbc0e1019d523642582e3011e595ca4653219baa358c2319320aae7311c426872f0e721a4c5fa9101171e55ca990c5c9109e212c1f78279176e2de4623884d191617045568843267e18248f684f305c63aac24e85db21023c0c54a8ac303c2518c6e6915327ae463ca288bcb1bf22efc5eb9320aaab212c13c86a10d4653248f691792989363eb068849109a172442785c1108617fc2e385c5267e16146ff86091e4e211c1078d8f0eae3c4caaa8dd51ac60e9ca588d7709464bf427c94152d3a427c7a796972ca645140ef8dcd1a5a454c123918f1c3e042cb304d8f9092211c7e18ad72d3e58a42c28a5d14ca39942e09633291258b46988b7916ca4e9c8fd960d188e213463485c9191617fc2e385c50c12363c52491632b3247bc8708dab1f7e43b49f084f9282a2fd4ae48bb5177e2f645f692eb1bf639349618be917962f4a9f0d60d1b1e16142e093e11b562124423820f109a172442785ff0b8a38fc18096ad1f1637246e38dc50f7a35ac9cb8e750cc2541aae4c849108e083c2e48d05109d36ae4248847041e172442785ff1bfe18244258dab09f234126d5c5c1108617244278849108e213442594b104f2083c9f78ced1bb64e5c6b591db0f7a3cbcb0d810b25314f865bc8ad72d3e58a42c28a5d14ca39942e0963329122d949d38849108e3f0c524916310865834acc91ef21c258b469891fb041e311c4268c690b92322c42785ff0b8e171499f8dff0c123c9c61b95551aee3efc27c941521da34145fa92d1176a2efc5ec8bed25d64f847264d8fac1a212442685c9109e170442185ff0b8a16146ff86091e4e3f4c6c78dab2b9247243e98545101e371c6b593971cea1984326877d1aee1e14310850f0a1241b437c4dab8946211c10785c9109e170442185ff0b8a4cfc2c28dff0c123c9c1d394b11b56211c1d3820f0b92213c2e088430bfe37fc3048f2705c2341489381e907de13e40a18dd724ae3d526d5cd770c5e188427c96972d3a44740ef906d1b561b0c73a8dd51ad6358c6e687bd213e3d3c0499301228a463c8c38e1e9b1f212442385850b82083c2e4884f108617fc2e385c5267e37fc793884b04f20b84aaa95c923924c046b592f71c3e4e5c0888ddb23e1461e0858e6ca0db1bec37f906c9aef52c442383a7041e18249f792fd19da0c6c0ef8f751aee375c8e89187048637440858e1e99db3fbcb048dccaaab211c42582e1109e09e410788432aaa53241d38d052262527c6768d8eac1b2b5cb4f96290b0a29745328e650b8258cca44962d1a622de44248c47109a31a42e48c8b109e171c2e2883d148e58348a387571e2623fc61b8d6b0f823cbc3ec87d7108e2d947e1820f274e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x539a840d1a72035553604791b525e61d5c9f288490b92553468d8d6f2102211c107803d05ce569c83783a72086211c107803d05ce40448c58eb52bda411c1969133037255d2840c7570fa21efaab5c84729623ad48a9520b8126462c425827905c652c41f792d522a6469490581e12ad6343c840912920514c5e0e282791a1a547c0978111262e51daaa6c5c11085429e85393baa5e74bcc4268d1b236a35bc424918b0782553442387d1252a3a9489985c71eba391445c87bf1dae451cafb92849c8b46d46b792f3109a21241e0954d108e4a542e38f5d1dae35bc4268849252a346c8c58ea522660fec9cc4f5d8d024e747ae853d1c894a562e08842aa9b2134424954d1a3635bc01e820f252a4b94b3a9252ad1337fcb4452e59092540c6b752959d4a213494a8fef19da04c49725295811e4a52aa6c5c11085391632987d1101e2134722954ca3073bd487652f39ade212c13c88491a36462c2e08843109a1724979529586464a52752c84d06423a92b3cc3a72cf1346e8da883d0fa6346c3ab918323b6389c3419540a30746d468d8757109220f49a387d30c0e15148c18d6f211a527c45c8d6d2c921f4c8ed87572c621a3438084a12a3e3db2b24d503108d527e84691b51a36212441e93470fa6476c6b38757107a1f4c6b786070a8a460c99f85c9101e527c2e293971cea5922a4fd135012a527a846d1b51a361d5c424883d1ade212c13c8d6d2a3d346e8da884d1a3642342e285c70b824bdc8cf4d1b9ade212468d95fb2a06211a68dcd1b108635bcb06880f109221341e0883d0a8a4954426954d06ce465a92ad503108d57ee41e85452bf5583642585c1108635bc13c884d267e1724ac051b5a36a105c6b751b5a36a0c546b751b5a36a58344244faba3163eaa8dac83d236a360c42451b5a36a212c92a966aa697029c06851b5a36a105c6b751b5a36a21246c1960d107946d6421884b1092087c8da934aaad337fca924e3589b6380c9ac54f99bb64e5aa8dc05110860714426951b1cfb210c08b8e7caa37546c421884d1f56045c1fd83c1025e0644a7c508d907a1f4c6f3857d0f8a520c3af8685272d3eae426912b1d4a37328cfc843038a35bc1fd811729064c0441e87d327ca379c8ed9147233e3eac846933f24c2342471a529189be4a44ab4560daa7635bab4fce8f29dd4e669cc884ea05f171c2e294149e9b20ec3958f4cab7f104c1fc95bea5e7213c6db91332b014a5642683c10602546475281172c12494c94a8e672acd59ae42782792cd5363e26986092a5a363c7fc4e2f8c1238ba722c3670ef95436a868b6ca16348ec8584e2f89461cf49b24eeba1a2436c54a8e069eaf46a49a6553396ca470a9bbc39b26ed48d639d92d6a20b2974a864d29a19a29946949245220a48d2b0ad0c7248a3956a659193a32a52aab1ec6832a85469e8d38e6c9e373c6c8ed535fa3824dbc9af50d985ca103c16c516786760cac84d4f318ebe3cc2670cce919ce338441d808f22cd46564f6852f13d557de426830f2bee0cdc7d54f81a1863b02978c7d723b5514e10a8eb5807a0e9c0ef8eb49e0f147c06b5047907a20ec42382e7007a593c82354619092540ca30522b958648ac56052af99d633a46fc508f9aae35647a1500b9abe35847a14ce399c2338c6fc5029814240a27e5c84b1d063f2a6b7c5c9109d34a66948e5aa6bf4d7c9274d759aea35bc8055393a8c64ae49225333a5d6322c99952b78c161f3c95b4d4185ce3a1c6a04f918fa63e42ad4c847007a0bcc0f495a9115a4e4a826c4632d35527ea4f809322693e4630395ba9ddf451c3ae8eeeabf720f430395fb1f213f2e24d86c1245153e668494f89a83593c6a051a9a35213342678fcb209a21342e2908ea1ff59645eb8bed25d6393493e92c318a22fa487f8bd323fa2efc630947d255e3c1a9ccd2fd273146a68d485c1108546a68268fcb1092213479391af23524e5c6b191cf09fa4fda9d4c1ab203546a6426904d1f9646bc82b53279e1e3f02826d04d0b92213a67bc8490602071467b504da09a105c2e28fcb109a3c9c42485c10b8e210c9ce93271c0613242678f130f7a0c040e291a919ee20f2993d4352a4933deb0c8cf6ac5f53845df4d0daa3a3432716ce2d1ba557ae5328e64a09b171c826884b1f964cfc2e085c90b8a210c4278eed275a09e48a3831b063a4e74af584c9235220f4b178848abd74134af5933f109617244278279275a0c7418d85c11086182442493272c5d57ae2e28fcb267e212c2e48eed273a4eb48a391a910794bfe35192fea64f3fbc99382791fde57ac9d4511baa0248c488d9453218e4fd4978504da86a134ca9253a980ea547427e93a9209950ae2e4884e9f973f2c2e4884e9f97171c2e08fca9b834fbca344fcb909a3f2c42585c919163efc5e58aad10861824a1a8dc10b8a2b5c20b84a328562fd45b288471e4e21241078ff91c061324267923b13ae3c4c73a950306020714b148ed31df2032ca978e391d6e3e0473188491f862de46348bb5188e21346ae8de1232a3c0c73690d91e223964b1e90e528ce3bd461b90eb25a243e454a91fd21ee464a7c0c84b09463a0c74290630bba19247c08e549d832ab47604dc18b8218247e5884b09463704264942b108e2124a818e030602083ca148e39276627048a68fc316f23efc4eb96151086) (ReplayFast.packedGroup 6 0x3c49d4527f986e475ca5e927e9fe745a49be84171e3657b4424883d296222e4686536baa06212290dc83d2316373496a803d074e077c90d826304ca39b4082901d26d63fca7abcf572b2d4df6af6937d107a212474488472bda4df441e88491a82569c1808fb09a8335048da95ed22d24df441e88491d122d8ca9d8c692b4e462c56b8a49248e52c45e58e65188e4bcc2e48c8b1f7e2fd461b821b116246947dd91532266448c8c78bb523ae52f49968b7922ea396c4e180b51e6d3506af6937d107a2124ad38d4125e645a4af6937d107a21247448b632a7631a4a588a491cca2fd494e821b1f7617145bc8bb51abe355c76692471cc62b5c2e48c8b1f7e46d4b4d8f571386396c68090db1cb23f4455694649a830c047d85465ac66522491f8ef528ca2a5454f5465956a431ca324e89ab4e462ca5882e71d123504891809306363dd412094b12c9a486c0ef95d6a6fb21249be9503108d4df642495ed26fa57d48c592fd06023ec2a32cc37179643ac9688c47176a5194a578ce317ae3df4a3955f5a6fa4bcc8b488491b063994af6954d17ea46d4afa82790d860a0c82692350fb2181ca108d5d1aae1c0425084ad281e3a6c40490ab0e9654dc6ec853b0ed2454c8048feb28f61a2c85191d9296e216aa9bc4ad09421c043ec91af0c0e171cb4d9537089a13ec80485e720c941362e28bb5148e491c91a87d9235e360c63486071796311c2e48c8b2842171c7df8c372d3654dc9ce844d1eae41342348b791b36270c6e98f03288229747a18e5b0c9e4f744099621218651ecb198735152a2b5c78e8a9f1e1e57bca4495b521ca52bc77a9470abeb4df442483011f614df697991691092360c94e937c9e371f6478d4e659cca211ca8188489ccb3994afa88b91cfa57b442483c10b920fec187821b03e6477c9ba8333267e4a1273ec83d2bda21248c594b11b9a170473e55f5abda399441e83fb061e172442483c12b4e462ca0095e9043657d2732d2f322d21f644248d831e3557d60f991df06664dd291ac7d90c0e48d28b4d5ed109a045c18783fb22d255344248df31d4a54641b095f5011e57b44268117061e0fec4248df31cca22e468d8333065e4cfcac6840f2422211c8da95ed109a0c3c1fd88491cca103c45c958d267e045c6f98d1b065e0ccc908955b19161714209929b15ae49d49798d8318d20d84a8c957d179645a476d85c71f7e30dc3ec939d2b2a52c47d5918f27c644a40248037204e09bc13a95dd2276400c0dc8f8708aa412aacacb7916c62a5486a8bb5155a31245fa8a47248e43dc86d8e592b2a2a5486a8a47248e43dc86d8e5916f22ed45568bf5245647548e095392ba229744e194892186396c91f93a728c65a3c77a923127ae2db4a309354ab2b438c8728ef521d64b4487c91fd18c2314493e92eb17da2f5ca8093a7291258ccae895951cb557d641e906f2962569c8c58fab22a644cc8c793e32252012401b85c12bea104c94d902704de577489d81b92d2a3e1ca6d904aabeb0c3cac4504b99fe412aacad5952bea270a908c84d022e37cc1b083c122d20b9c10790b105ae08f417d803924213996047932d155a212489a8bb51cca211c5b192f31b0631a4af691b5109a0c3cabe8ea517963b6c624954d1f7e2fd461b8ad72ab6322c54a90d5284e1b0cad38a47248e43dc86d8e5916f24d9491591d52ba22974a448a65247e4e9c77a911b23194d969238bb50c0e3efc871936522e9509eaf48cd704424faa732d503109142c642681171be60d841e0916904c6099c908d13b2b3d539652494e51cb6536c4e1561f8c161f5496b55edab1a210a9b2ce5b1386557c251873d26ca4582aa6d54d108e540c424554d811e4bccaa681c52bda46bc424830100a2033c9fb961f09461cf405892112c32569c9dd5211907a4844858561fa36a55340e2808f10924d64b2b94751796014418080cf2a062d8cb0495bf25e6172464589d72c523efc5fa8c371386587c732942720de5864a5895a72a76462ca628d0d277631a4a348bb5015602bc85b8e79225252d4085810516f24d446238a95204a275cb148e631a02436c56b8e592c3e46aca44923f274e3bd487592d121f247f46308c5124fa4bac5f68bd7223617045565025a04a0e846a195272061509e97995ed235e509c3409396a84f2124979883d1b064df4af6d54d038a023c426830f07f62124b2b935927c555362e088429df7014462c8c5b1ee651d41bb8efb04de51b29f1c84d07824f8a979d2f3108e540c42452f39092212c979883d2a9a09e4a588d0caa9b4cb442152f38fb256344219275109a556c9928f1aa4eb0fbc13c830f1a3534fe69f92749a37556c99f9284a36b46d46b78d1b25e61d5caa695ed284e21242e088430b8a40bc04780510b8e4bdc67b87bca84f35bca1388472a06212275ac84729623ad46e654279ade346ca1392f32a9a4e9498b8848a84f57b4aa692f31086170c2e794271092540c6b75427908e1f449ce94272bc557b6af6951f0d061a149cb551f909235bc42582792bda4a74a8f55eda36a4bcc3ab95ed108e1f443df55ed9092346c8da92f3109657b4adc95a8abdb2124a818d6eaa9b4bccaa688492bda52144238d6f2a061a0c3429396a90b46bc34093969f2b3e54a4255ed9a36212c42495ed2b5155d63f587c4abdb35bcaa6884b04f2)) (q (ReplayFast.packedGroup 6 0x4aa46e795051ba2581c7288b631b1e37845da8b7919be270c9dc8c4729be3934a448d311dea43acaac8ec116da52bc5c0919121ea43e48658ed521823e3463093d11f922f4c5df947d171e423c348947a9d4b17044214d0fa39a2134a6b8d0f038a045c1fd884907823a94abe9519270e3c0473395c49a1f170442151cd909247345e581c5107a3fcc6878ecf108e3f0cb1292750b9201448f98fbf236a30dc869808f27ee56fc180964305ce1704b0480cf28ea037406f85c72b1e476caed8f2f0e32589c5bc933f249e43942e28ff129ae3afc1fd82651b293fc66238ff1176a3bd48758ad713ae291c72896292c6620f47678b6518d252249848aad13ae291c728883d21223b04251916319ea575452e5309a3de596498455dba4ea20f46878849239a3fcc35d81c52bb63adc74d8fe900a2023c18080cf01be03744eb8a471ca258a42e09633236a3b3cb2194752b7e434c5e588471f8658945b285c923e631a47df8c3723b63cbcb138dd116f2439479190af0f0e1e343de50af878242ba791cc471e46042c8ed8f2f038a4aac3de95b326023f9c81690bf1a4a347c1a2911d0b8a4a42791d2a70e46270c9dc8f231cbe5a4477a93a721d654048c890f521f2432c76a90c11f1a31849e88fc917a62efc67e91eea6132efc8c88bd321ea4c227f8cff107de49928e6c5c11085343e424884d29ae343cabe95191ba254ee04796569a1f17044215275a4ea343c8f1883d109654eca8e92d5231621228bccbbf22f2316462d837b239954ee2e08842a61343e47e493089a1f49d441e88491a1e54ec8f14d0f9a1e39744258ff32596136c93a883d109256a48f182791d920b8c9058d131b1e171480f4d0fa4ea3b248f1883d1cba212c13c81312962212c1f782e31a1e07848999153231e399a72ecec91fe639748f1884b2a3a212402891b524ea20f41f792cb2b5219f413c8d3f225252c48c5808f234a3734b3a92fb225e376c0f0904907de45448ed8f571f263cbca915049a0923c5c6e8824328d94b2e7649275107a46d442492cb072e4d04960967326c2478ab39c84924ea20f49658133236a59cc7648f0126820eec1cb81c500a2212ca5291bb1ba204440dc81bb28da490c708826f04e607848f183ef1cde10449448d4924e14b2e93a8ec9109220f442591b523c60fbc96092cb04f234fa965cec910963fcc72e91b524ea20f442495a90cfa581a960c1c500a24b02824d0492595478e2e4884ea39b43bc9688bd31e364bac9e890fd22f2432c62d8ed50f624304ac391ccac0f0714028883d0602023cb2b8ef91ba2042cb0d9607107a04bc8ed87bd1e5e1d948f15607a092581a9b0c84b07de20f46748d3f26c239ba764c5c11085478e4278279011e0c041f78051107a576c06780dd01be39e408291e31d92340c1ba836f2bba3fda69fc84b03ce34fa72ed275107a212472e9281109a3fccb3a9252a50317044214d13909601b468990449cbb213493a883d1fe639748a3830f117a0c4c188884f25021b2490c8ffb10864c0c08b884907823c2481c81f12252559c0988cec9cbb172472e51519cce050409e91509cbb49d441e884f109221341e0933f0b823974421951b10fe045c1fd81312b8a567a93ac5c924e94416692834899fb2b5c72f8cfd22093936b1485c12c653e267c495d89d43430476a528da18239828bcd0ef17a64b4478d9178a07b00e4133903c9fe3211c0f49147063a4b547f8928ca6d72f4c84794569f2b39447c48f94a2f343e49759308a4eb212c93a93250b82210a93acff324ea212c4278279236a3b3c42381e922f2542c9b592d51d42583a9b5d28d1d433cbcac852759096213c42685c124ea210a999d0eb23224b4499952f3a19631849798e609e3f20f478f853f1d424d9a732d27d26114bce7c690c0a1f743f493e8edb188d47369628f8d18764732a72cc3b29c93bce8628beb1de543265f490c8a22f445c62f527da4fa43eaa72d27d18a53c6e5ec8beea1df2f5c87750db97ae2fba731ce6321b5434686890daa1ab435486d50cb9916432a782cc8b1e09430664590c0aba7574c41f567193ae59c29bec4cb203d4b1e31492c6a76b4ed46e7560b8b8a2112983c4d1260d34ce37d8d329fe33fc4b054e139ac2384a772cee5109d5aa6b54884aad1f5a3c420538fa71e21127b3c20f1ecd537ea6f8844ab5b0c34ad65377881a4dda8b4c5c510893dfe7bf883aa64b4c944274f4b9e96210aaa6c5c11089483e72f920ea95f52bc4244e5f9cb6397a7f9cff30b92213a848c9d7148e394441e89c3277242427f9c8491fe6540c4234ff397963fccaa6916926fa105c78d8a49248e539456b92f30b8258b4b199489109234c45bc8aad179631a47328c470b92322c7df8bf5236a30dc6ab8d5f1d9a4dac5b193a71c9a45a49be84172bda212478d883d296222e46864e4d976a3bd487592d11c9a338c7be90f923fa3184628927d25d62fb45eb9231218e2ad454a8a9e9c9b322ca808bd717da4bac72692c317d22f4c5df947d17022db48638ab5152a2a7a7f9d1b5186e2fd49798fbf2a9a45a49be84171e36292492394e515ae1704b169633291257b4424883d1a623fcc5da8ef521d64b445bc8aad18d2104c2078e65188e1724645927f2a06212293fcb63274e49fc6c48a95153e2ad48638b6d170243fc0b881b9037e) (ReplayFast.packedGroup 6 0x3a12ab0d56120c15856ab58fe32c294e4e5568843296a37449c993d6a5bb20f430992dcaca359449229504a327464c9eb51578892455a7cacf952cbd35ee6bd94f0ab77166422795baa95b11543ec8e12a6fb105c9be51c1aa9e47047db566393ae598c52d8a49107a270441d94ad232a4de2920c52d2a5143de99f90f6a95b29244eb89c114b6598cad394aca1ef43dc42788410b922112727ce4f235a4902ab5caad1382292472d8a9f156a210c41e90c7292e55ac7298d5b24994e064e08e5b153e2ad441d94dd2702395485d545b93d6516aad3c9d72aa2569ab0ac9c1107658549934ee99cbe2ad27ecd159149154a64258e0f2a514de69eb8fb929e14ebe425830f07f639249d7520fa64e3f8c7dc8a49241d39ce425873d1ce543de87b8848a86b1824267952d286a3fe29cdc84b1d061cf425191611ba60a1c81d939aa1ef211442085c9108e210442290f71f324de48d79396a6f3210442390f710764de44228f990e7a128c42683fb061e426c8aa83ef1fb2211c42090f7108a3e6435e93969fb33cf432593969dcb0fec1878ee51cee3e6441d873d0946392479e864b272d54a68c2905ca00f2704b2f883b2ca251bc4f689eb257214a4a3f5379908a210c2e08840a82f1e84a0b5505956a525a974c3e907ee3d8287bc84121ee172442250f7a1ee3bb442550f7908a21042e4884b1076211c13c88410c1231a45db8b631382433454a90f729de4ba4425883b108e09e44209505109620ec423827910824de480394b12b0246a4a96952900a253e467b8fd90ece4e5aa82c83d0fb217044219581109a46a48ed952d0cf64e5a974c83f14b6597c8d590df2aae210c556937d07de56044268fdb0fd6451c3b4876725d2426c91d8ff92b2e2f2c9818ad7256237fc31585c7089654b4232948913ae5414793857f0aee2de491f83010fb23cbc3ea87cb14e23bd452496631dd22db45c0967722f22fd439782cd1d6247b477c8d070bca17842ed80eb1e42411ca248e04a6fb3cc43049397099e54b434094830b063fe2a7cd4f91fdd54a6420884b04f2401ca58883b108e13244259581235254b430495291ff217146ed937d0a023fbc9508eab1b5a399c8d25007908217044215379909609e4420884d2b0217044215047a09e42a2b3bc9c1107651f4b3b904729e146968d2883b254212646e78ddb1b9a47c49bc91dd274647b27c6d2c5294e43f48658ed521823e349668c60ab231d5caba5571a22255c2a0fd41f1e354b3e10f91f89a4320ec264860d1a41478e1b68dd09a730e841a3834d1a720dbc6e852bf909629bc53892bf23c605fc9679052acdf083c9f790b29ee73dcca3a8267007659ba7b9cc5918b63dcca3a837701ce5642ab5ce51153e270441d8ab5218e3a2c915956aa41321247ff91432495530e9d19144a86750cc42354efa1ee398a858c847072a08440f28261202949668a388c522730c3c89c5179988e213461b94af22f1552e7938fdeacf3099cb3c53db9e263f6a97cd2f927b6374297cc0e525f146ce6ae8f82ab2303a442c564f9bfe39aab15ca5b2c5620fab31ca5b107e270441e8a492186598ab3cc03b2cf1411e4f689eb257214a4a5e56618f961f9ca885663a8c647dcb3155f3899218a4af98ff89af74abc805944ea54b4a946bd562b907a291c7f1962aab4f532c85a5663938220eca3191a12176598c6af8f82a317518c8fb90baa05f1f4c3e2556b9f0642ea966cedb2599597e866965ea593211c01e92c8ac9b58849174e25a41a469c71252f5909e1b243b292f4a3c729bc53892bf249e05fc8f1550d938654345c05453acb24cca890c64d224148ce2a287d324655a263e99212a41f483c8634e65986e3efc87693c51cc946d635d947a9f133e2472d4ea598d23e32a67c1af234d49d66308e3aa07b40f4423528d9c763c1494652f3989221345e594af23224bac6fd8bbf17a64bca96bc7290c2a4b5a979d2c5294e3b6c97951e385460a9442c55098fa61f647979508a5e743e49794f1f907a3c7c3ef8e0e9fe73fcc8f1831524ea105ca6788489fe749d47f98ea529fa211c26d82e7236a5a241d3803d28a6478c2e4964d296241bcab58fbd228a212481782652316569c1318dcd2266463cb30810b208e46d493a8ff31d4a53f44239689074e0b9c01e964f23c659347de88492b4e514c8c591332ad652c46e6918f2cc2042c6f0942109b61aecac8952523661f5c3e686212a96383c92c5047a08e17040dc95252c8e37fc9cc9019035e5772b27d2751fe63a94a7e88472d1200f48da82e7109a535c99f85c90b82213c83783fb2c9e45148588848ad1349d47f98ea50b8e1d3c26d86bb107a5a24a1085c525ee53bc97891db0f9a5494392874f09b61aec3108dc51c1e530c8db8f0d24124e5aa61d1852986216a8d9c5c709b61aec3a785c529de4bdc98191b3288248249cb8f131e1a1b449da5689a4ea3fcc75294fd1092590c8da84db109a535c08b9689109a401c1fd93e2ad134cfc2e4884f07f65a24a9251b58b82210a732d2d125d63992752c8491d4a023c78485c11085399661b884d18923b6c7324ea5a00e3a948da8ff324ea4734687884917960144a5885c9237a275c6348fbf0d7630dc83795a7011e5864adf96572c12462c1808cf71df6531475a8ad719da1c9c767867d235e42dc2e38a492436))) (q (q (ReplayFast.packedGroup 6 0x4a4e37f86fb2526517a9f2d5b128ae48bca0f8ea0a17b2fd485e94a6aa832edca2b563da5ba58f43af9540ac7b20f496e963d27c947be3e891eea00b3b4ca0d4e6398ba38ea917cbcb24cd4b3654a91aaa9c7538ca80919125d637eca2e945717a64b14a5390fd21964b347304ea1a5a24bac75051ef8cfa1efa724d4a721fa432c76a92cda1824b3495e5287a322432c9758e251da93a869e8927d2ac24af4750549ba1f2464486592eb19bb3984712d3d1257a4302673cce702163892b46cee92d194df69be884499b3336466e949a9f1343347c4965eabd74574b1495ea9e0b318c7824ea598c63a9271dcc631c7555866308f04a57b318475250ef987a313288ccc3b2231538e5b794e2a19731a486551fba3f643ba933d26721dd3bd677a90eea1d747ec8754fb3a4ce43aa876d26721d9397e72f8fb2a8df51bc7d954e1a9c24af2907d4e1178151f6a3e8bc09fab3f5441d4f8f9f1e2122b02d605241d46268c4883aacc7598c41f52ffa5fe43da914d2292ac150d6a1a8844a5234aac94850b1a1624a1a96bc7d725ad58167ca9604a61b0c04986524da49a54f4420505da29654d2926c841249a555c421905d109a09e499f9580a5171344945505da0ba2112946c6bb2765417682e85c11081455e8ab883aa837212c407941aa397312461e8c4d18c6472c946541d909620ec39586bb09a650bca0e4ecbaa9e3eda6bccd791d95417682e8844a1e7184c3959504acf714ac82d505d90924cfc426924d21ee083c180884320ba045c1fd957d038a34248df505da67e4174634967b109a210c425924d21e60c3c72483fb108239dc5da89c123de291c72d883d107e3f8c8668d01245e296c8618d2b1cc64374556946f156a2b5c7e093051dea43dc76d8c370602083c41d8c4929b640145fa8bcb28a650a47018e692b75514e8028bf5109620f43068fbf176a54143ec8b651f8a514a82ed67b109a210c425924d061e39241fd88411cee20ec25190f723de20f441f820f0c1a401482e884d076a0c3c180884307f61cf48ee942905b2026c7018e872a4a39a493d81151bfe424c19995471f414176a8292791b7241746cc87d70f9a474c71c8def1cfd366642584a3107a20fc306950524f236e4742905d0f661f5c3e691d30a7e37bc6cc9084a00b212c251883d0c1a1cac802926f271e54143e68deea1e747bc41f88411076488c41e860d10964fe487992dd1d0636ec35e9438a63b55747364dbb907a1124425880f094641843269438acf7270486691ef148e396c680922f1cc620f441f8fe314b6430c69590dd155a51bc55a830121ee083c926884d10860fec5da884b1076105c56b8ed11f824c1477a967b17ea36ec41f883b23de20f4306884b0fa64c749118e831082128c96e93970d7a3b0a6ddc841061e39a4add84cf1c063b4c6dd933f291d36ee4258dbb1cea20ec425884118d220f43068bb521ee54143ec8b652cb22db47329491177d56ee54a8c6915ae56ec41f4ec38c9a58dab3dd24d107647bc41e8ed121ee083c306884d10860fec42584d305720b3499f934f2cf62104abe8f4d1d8639b4a6151efa49a43dc8f793ef2a3547be926884d23de3b6c75c8841186e2704b2f8a5b2c9a210c929884b1f7e0fec5da8c49219a20ec56b94db200e58b4a4489d718d2585441d884b0946182487b83a7249a2134187820f07f61aec395941127a64cfc7628ee51cee0acc8f49042ac2b2fd45e58e69152a2a7cb0a93051dea4ccc5bc94aea3df212c420883b274a210c4269253249a3ae47df83fb176a2b5ca6d89d7200e31a473491ef1096203c25184d3256e49bc7da95251bde1f9ca4151ef9382597c52d964d1dd62d9486f9489247e3bd45e590eb17ea2de454a8a9f2c2a47bc9795007a1ee4934426831f2a6a4e0c76255f39a42275a75cd24d21ee3ae49f7951a9d73210c426925314b6493456b883b1d7257cc4eb900710822a544e0965f153e5854304957d061e105c866962d2c9a5224634840f060243dc10788b908262ab45da884b16f23d7c6988ef5295e4c9c269952117ea0b747328bbf23de5144b318fe3295a4e4c7db95e7248a462c1d68f24a64f210c426925314b6493456b883b1d7257cc4eb900710822a544e0965f153e585430490f7074e55f4187841718d20fec99f934f2b76426c5fa91551076212c2518609060243dc10786bb05720b3474a8f4d206a4f4c97c869d1f79342e87b883b0e7a342ab0acaad156a585442155bb976a2704b2f8a5b2c9a5224866962d1a623bd45bc8841155a210c42594af1cca2efc8f7945122b2598a803c841108621349298eb9200e292487b884d1ebe210c41d924d082e1f4cadd94ab10963efc5da89c12cbe433456b962d14b65934a4493a516ca48fc77a8fc316f24e9ca8090ed264e2fd46348aad18922a5454f8ab5218e47bc5df93c525d637ec7c68bcb17a5401e4258fbf176a2704b2f90cd249a2b5cb168a5b2c9a522441d8841274a2d9491f8ef521ee3f0c5bc93a72a0243b4421884d24a64c9c5fa8eb92be6275c20b8c69155a31248619007156a525c8f78bbf278a4bac6fd8f8d17962f4a993c84b101e128c20b84d3256e3ed49378e552526520a72ac61f0c0a3fe275cc5c9108134de69b8eb89ed329bc53890731ed149364208eff108956ee30995baaa0b212c2518e292796) (ReplayFast.packedGroup 6 0x83c41d84a31dee4cac8f2933f0132026c720911d1b4e4b54ac58f55202a0f3c1f594ce9ab3356471c8daeaa1f212c37e950ea45f430c9174e2d986e2fd44258fbf176a270486694ef1cb2597cb199489247e4db49688a5b155a210c42285c91c5935fe422924d0fd620ec3048d791c7235fcb3d844f0c56416caba852d2301403661b8bf5108a493442585c9108643dc4248ddb17963efc5da89c1219a53bc56b91af16ca3964b378da92c66522491f936d25a22ab441d8609201a4cfc2f185dd152a3dec561916d1e06431cb2c919125d649f48658e6121824af49e88c4707f63ee2806cad7138243dc42188491bb659bc6d48a47107a0144adf81c5108a493442585c9041e2f2c8d78b650cc21d9c180883b09462fd43048f85267e403487b820f10860fec08b830f213634241f594cf1d7d40368d4900d0a7e4fa4af98dd2a7d330dc4258fbf176a270486694ef1cb258cca44923f26da4b447f1924d0fd621142e4883b094618249f48dd316f23662806c83d23a6212c926883b21063dec80693a31ba63cbc3e687d7245215246f7931eacdf52c4b3754ef952a53ba715c845249a212c2e490f7109250e45e591af16ca401461b8e751f862ab47df8bb515ae2fd44e090cd1076597cb19962d291248fc9b692d11c5635746ab8d5f1f063b348ee85dd152a53ec8b689d7218e508cb2c93d72322395c97594571f4147764258701249a1d9c3f5883b23ca369c3de4e2ba00a30dc5fa884b249a50e48d78b6515ae2704866965f2c5a58cca44923f1f7e2ed442285c921ee21245e5936d25a239d47e18aad1c56177454a8ac322da431cb2c919125d647749628bd328ae2de48e14e2b986e2fd4425924d235e2d9456b89c1219a597cb169633291248fc7df8bb526da4b4452d88450fd6172441d8f85281638ac4eb86291b4229248618ec12cb2464497591dd258a2f4ca2b8b79238538ae41d8f8515ae2a54425924d235e2d943b388450fd620ec2518609281655ac71595b32aea3f4c6d387d71bde4792716cecb291d3e1642586fd1f0955ae61b8bf513824334b2f962d2c66522491f884b1f7e2ed49b692d114b62ab442188450b922924ab5948e9c5749347158e2d1fbd5a3641e8a471fc65a34a474fd993824334b2f9633291258b4982923f1d963f645b25005909639d4424830121ee083c41d84a3108a401441d884b101e39d498a90f71092083c42184a3108a4dbc9cb864d2c6e352c3808e411fca4d729b7c84510922de441d93a516ca212c4078e75262a49343ab8f350fd60c0487b820f1f8617247df84a3176a2b5c5fa89c1219a296cb2f936f2c6658b44eb948921ca4e9ca8091831b9e354ca1c4dcf9b9e376c326941b2c6e352c769870128164d745e5953f23224bac6fd9425188e3b8c87c8f83219649147308ec129b9509687b883b26ba0e9c421809b2266026496a880f108a493410785c9094618241fd929721360d046df8261284a3dac3bc9590a3af21149268757109643dc41d95b32aea1f243e791d71c063b4c6c351d79096128c30494391ff219346f79636a00b380c802923aa6df20fc41d84c9256134864e090c3219a3e24b199489155a210c422884b0b923efc5da908f1a424dbc4eb922f9d82523a6ccc9c1219a58cca4493a71076423c8ca95011ca6464476092eb1b31425e39b918099bb49f41fd90cb188e33726cbc4f70a06570c6cb4d799af238e484b4d879076212c25185c52476361ca0d531ba63620ea970cdfb1c9139be96a8ead1cde4b828acd45728fa2edc8ac9498a3c70fbc0f494c1073e40748f193cea3db13448ab51e3a572532c8f194c0a6374c6c8f650199cda533c1ea901caaf34a74abc54cf908639b408594cf20313e564e090cd1f2a58cca448f0b2c5a48fc5db8aad249a470ca2b922f23ae4f94a0f92d11aae4bac7be8ea52aa258e4ab851d7976e2f2ca8091fb25a2515c9f2941f17a6475c97592bb1a514b7e87b883b05c24b7aad3d0b52b4e464a96fc20f25bd3ae61229402a05f1fac3ab902e9d97296c4e090c32cbe20fc76091a11d954a1ead891fb27ca4b445db90f91f7e4a1a765ca5b1382430cb2f883f155a20eca4b8ec11d963ba2b50cef526da59645ef8be125765a847604d29a58a39267248d28a41f483c886551b9cae58ba694cc371d494706556884313823e2441d8ec1238234a2a4dcc472935530e9758ea4a9233efc8764d99a3863662a6ed1c329ba430285cd24d138230dcaa393d1258a43ec5e990cb28ae398472b90c129e242e495e4d8b9b164c4a742ce851095399642584a326061bac73b926ea78330dc5bc90cd2c5a43945b2963329124e9ca80918325a2275c7298ec12386515c9e292eb2a8e4b145e58bd2acf759ec41d4e859d0a3a0c9e0548f9382430c5fa883b2cb246449759547258a2f4ca2b8e5729e2532c8ca94ab27ae2a54a31567b889e38e46bf967a9b774bac6ccd4571b3142168c892d128ae2f4c97592c51d4b539487d90cb1d4a3b526cccbd3258a551a7d0cbd3258a4772aa3cc3723b9413e2fa87ab209d4f36a9f94a9279a52d2849c7c50f821a1478951dda9ca43ec8658e611d4b430495e8ea51db6311c8d855bb9ef2235471554dda57a515c85e4fb9861e39daacdd2af2016566a695cd2b1f725372a29c5c70b8a50529aec83d0fa64d72a2fcbcb17a5)) (q (ReplayFast.packedGroup 6 0x3dfc41e83a714923774a4d89d71f322d946ea88491f862b5c7cd82851d0e2f2c96a81031c5a46847424f9ba49a20ec42584a3108a401441f84cf1d2e359c9c58f9921ee3dfc41e83a71092083c9d196531492526c4eb830116ca37547e1884315ae3e6c04c92d5207636e4a278bcb1c5935165bc91c2a8cf2704866965f2c665224a808b79274d4e2e425880f2716519c3bb8d449bbb270486694ef15ae211442590051f322d9472c965f2c66522491f8a5b107e526c4eb8849060220ec26790f7041e3f0c55685c91f7e128c5da8bf50c12355c6ad8ddd232a46b4a178443248a3b4c5bc909f23123b049d391c31afa0a0cb2c8bcb21d6515c8c88bd325d64b1485695471f2250945248c4729e2538aa4dc8490602211441d9005099e375487b820f1086212c304949b26523b4c72080c9018e0a1c1419133287e3f9441e8449213e1404a92543f90761824267943f249a20fc3f595c329da37f4a698f632606365c8db944111ba17ec956549b9076133c7f685012a4950fe41d8443287d4e665fa939917960feca4d535fa6be523a802d0051aaa565a802c8490602270486694ef21ee083c7e18843108a493442585c91f7e20ec2518bb515ae2fd473a900511724e5c6ed91af16ca39648eb84c91c0654844eb8ed3283630dc7c481c500a254bc0678bcb1b8220f452390851076212c251950f249a1d9c422860921ee56cc6d38d4b20c653cc4068fd31ab237bc6e98de10a9246fc8d4931ea10b396c52e8b792c66430c872948923824db4b2c91c321093e264258e751076128c4228849200a4e5c18090f7041e475c7018ed3283630dca8788b92a4249348d7876715ae2fd441f87eb2b66369c6a5906329e6202440686fb1f1220fc92688452aea1fac41d84c913ae212c2518e311492158c7e98d7f26e2374a718cbb510963efc87b8fc313824334a778b651cb22de4872965f2c6652249d3950123064b4442285c91d96470ca2b93c525d63a949628bcb17a53e2641e8fd323a64dc46bf8e82a3af270486694ef15ae212c9268845108621248029397235e2d9472c8ddb117239d418090f71f8617247df8bb517ea475c0288f89249a1d9c6ed88451076182487b95b329b639547fc8da71c6220f4a5893ef29f251a27c4ca5d1f1258cca44923f2d1e376c87b820f1076212c2518609101e19347618d4b0e0247c4a589492ad1f30dc6e6883d148e430c5bc93a72a02460c9688bcb23224bac75292c517a6515cb4791c2a3af270486694ef15ae212c926884510924e5c8d78b651cb21d9c73a830121ee083c7e185c91f7e20ec5da8bf50c1220fcb2f91d72b66536c72a96331ff230dc6d389d716f2522487293a72a02460c9688e31107a292476591c328ae4f149758ea5258a2f2c5e94dcd80a2071418090f7041e20eca5893ef1fde37346768ed300ea3c1c7f64e31908a18ac92695751076212c2518fd30fae37bc7185005909639d4424830121ee083c7e18843108a493441d84a315ae50e46ed91af16ca2f2c802883f14ba0714b37883d148e3e142648e0313ae3b4ca97941b2a1e3d9c8d98fcc9f0b43dc42188492872376c802883f2cde291c41e8a5d108a4934425820f179646bc5b28e75060220ec2518ad71f0a35746ef8d5f0e023e0c7618f6713ae4c2ca7d8f0d1da617ec98180c7267e453a7c2c845249a212c2e4884321ee212410794391bb62f2c7df8bb513824334a778ad7235e2d9472c900514ba3e24b199489247e4db441f966f107a291c73a83011f8620ec2518bf50c12524c61b8fcd25a2356c7c2950f1e062de476993a70132026ca8092d52266464473b92eb19b93d9e4258fbf176a270486694ef1cb23e24b199489247e4db45fa8c3725a2430c87b8fc3155a210c42285c92382523cb2c924f23223d9c9758c4721713b0e761884a9f9b212c7df8bb513824334a778e591f1258cca44923f26da430c55688450b922fd47e68ec12cb2464497590ad2a8e34849628ecd17a6515c72b93d7152a518aa49c83d249a1d9c40794930fa615148905005908a493442585c9108643dc424820f2872376c8d78e7506023f0c7df883b09462ed456b8bf51382401471584c91c063b4ca878f3d2cde20f45238da91fc655ac41e8fe3138236a4523884510761324425924d235e43dc7e185c91f7e2ed4304943709c627b49e0556b9f064f0279ec83b1096128c424830121ee083c4228e031da6543c26489d7229a30dc92687eb13824334a778ad7235e2d9472c85c910862f2c3b38fc3155a3efc5da8bf514b6597cb199489247e4db49688f3d22aa55ac6ae94f31f0644746d387c32b165a346ef883b10920c0442590f7041e3b4c4eb8b651f86210c56b88450c125a2c743804d006a3be4b299665249e159c5248e2caad720ec4248301109643dc10788451c063b4c26489d7249a1fac5e58fc309462b5c304940b0bfe35e454a8dd32af655aa79ed24d0fd61d9c41d884b09463cf46d387bc9c57401461b89c1219a53bc56b884b249a50e48d78b651cb221142e4884321ee21246ed8bcb1cea3f0c5568fbf176a2fd441d8e2b2cde291c6d49633291248fc9b692d1201a35746ab8d5f1f063b3477b85dd152a53ec8b689d7218e42ecb2c93d72322395c6dd4ef7909639d4a1c90051c5640343808ddf10862124adf81c5249a46bc3b3830121ee) (q (ReplayFast.packedGroup 6 0x342c97f5199955a210c802827915ae2fd441d88450c1249344e090cd21ee20fc52d965f2c6658b4a449199107a291c7f190c31d824c14b258c3707de5204209840f1da239a44eb884916f23f0ca6890511c06026404d934f267e4b548958eb3188e2f2c1fb91e329e25174ad8928724ce316462d92d106f61ec4ac3919125d63a94962915917a5520680290f7261a2122b25d24d0fd643dc3ab964b29023dc28ccc845107e210c802827921ee0b8441d86091092083ca6883011c06026404d94db269e4664422883f107643dc8028849261a536c4eb94d11c06549431586090b8e171472a8843269e4cfc9268e69013602642078413041e3f0c56b89c1219a597cb1994892c5a1fac52d8aad04f20b845fa87571ede40bcac887cf16ca29243e48d6516f234c476593a7238656c4876912b188e07a41f792d522b63acc131826517960fdc7b494c1232253c49759499215a483c724519983d20fbc1d392d5203a4664a6494f91fde39bc2518f991ea64ff475c915aa257534404d8099261a103c2098301041e210c13c82e1251e0fec89591f1252e4a147a583e900e603148d38ebe99b7336c04c90e89e73493441d8f3929b23b9a802c8450b824012b2dd0c72cb54016422884b0b923efc5da8ad717ea20ec30489c1219a43dc42188491f86083ca7790051baa133c7cc8b651cb2526c45c8413081e3fe499f8dff06023d9402890a5186e406441e8a4722ae112472d87370e823b4c84f9633013214046d2940316f2522496a89d721ca4e9ca80918325a247046ff840f082643dc107884310761824926862b0af646e48418f5b1026202437f92830bb23cbc83b87ad26fe4f0c1e681df299e33b478881592259470652e90c32382470ca2b93c525d63a949628bcb17a5406602883011bfe103c20990f7041e210c41d84a30c120e9c6e681df1b7e4ff42809403299e0f3480c50a580a20c046ff8f991076133c87b820f1086128c304924d25ba0e9c6e690a5063642dc66c81df1c9636fc9fe82430a02500c73694cf2252042c981902d2c3616049b44f6590920c0441d88450c124014267949b1ff237fc45c89c1219a2b5c4258f9916ca43dc107924d0b923efc5da883f14b6597ca6d8e550c5658cc4eb94891eca2fd456b90f710923f0c8028845293620ec30484cf1ff220fc72a94db13ae212c7cc8b650c560c046ff88431172083c92685c91f7e2ed4a338f7f176a212c7df89c1219a53bc56b8845200a3e645b28e592cbe58cca44923f21ee21247e1883b099e526c41f94db13ae519c8c18bf50c123fe472a862b249a1fac1808843267e22e41078aad0b9240bcac8948314921f243e787711ace2de47658e0f1d2e470c39b8ed328ae48b46e293c521ae4bac2fe90ad152a598ca4c9111258a392462383fb214a4a5a7bfcc371efe4ca439b87411da64f348808bcb28b53dfe5da884b1f7e270486694ef108a3e645b28e592cbe58cca44923f21ee3f0c41d89d728ce460c9688843155a17242518f7f14923b2c54a96631cae515c9e292eb1d4a4b145e58bd29ecb20f452392dd22ae11247f190c3186e4ca439b87411da646e476091011eca59645e5945b93824334a778e592cbe58cca44923f23062fd496890f7041e3f0c556919125d63a9493e92c521962f4c76a945721824af49e88c47214a2a548f8916d1e96431c060945b1cad526e4e090cd29de2b5c422884b200a3e645b28e591076133c6ea90f71092083c7e18aad108617247df8bb517ea1824180949b13ae2f2c6ee81c500a23fb49948ed31c8202641418e871fca4b54899883d148e4b742248e5b186e427cb199403291248fc9b692d11ece20ec96e8c3710963efc5da89c1219a53bc4228f9916ca39645238e5b2c66522491f936d25a220f42248843022207142e490f71fc63f5c5bc93a72a0246449759547258a2f4ca2b91c31d82394c9d88fb71d463e6c7c34f6794ba3d9c86189eb238214a49af4fed9092377402888432b7e071487b8845109617245e5949b0602270486694ef15ae40147cc8b651cb220ec2678dd5041e2ab47df84a3176a2fd43048f7f1fda20f45249403074e3f946e68e5b21b20c6c0ef96331ee650046df9489152a0f9ca548e6d247e45b40828ce726da431c19b9659186e4b4499f93989f37040469383cf26fd377687b88451096172442188491796526c4eb830113824334a778ad7200a3e645b28e59041e3f0c5568fbf176a2fd441d883f14b6597cb199489247e37749b68f9b26523b4c7208287050648bc41f884510963e6441d84cf21ee083c92686090eae203c96e93152a7e58dc6ae94252b6d58de87b83a71076212c4079315041e128c7418dd32c6e48a43bd95631b263daa917cc3725a248bc4e090cd29de21144258f9916ca3964b2f9633291248fc7df8bb526da2fd461b92d121ee083c7e18aad108617249e6946723224bacaa392c517a6515c54a916d218e3512917c83d148e3f8c9174f9b907e43dc422924d1096172442188491796526c4eb8301200a3e645b2883b099e37541078fc309462b5c3048f7f1fda3a5c7cd883d14924e8c6b386c311ea4a341d396532716390404c8e2d05ba4b545378a7120e6493ca00903b031e42fc03980e5275607241fc80cd223a38241248dbe9f37493441d884b09462114802883f099e3a5c6b3938b21ee) (ReplayFast.packedGroup 6 0x166473f917ca5d34ba44275645909a0fec18792a32c8a4e1a934d3bf1b1249a4a5a4fd59d5613947ea4d61909635846ad8f3320162ed49e294571a2254cab2ec83d148e597297fc4df09ba4bfa7c0d1c313863e02932c3ef24ca4cdc96a521fa43e55e481e4f1b8cfa45c28bfc7d922fe344277acbd3186e3bd478d92d1298556d6556884314b620f4523927522c656d2688cd11109543ce42586bb21e53a8624d9228a9d353a488751b5a36a212a767ca9528454f663ec93d922e23b3c3e050db976a596486d8ef51d41436e5da965923862ed4425919121b64dac79951ad909646b4ae688091df945f641e84530b3245f48074ecfa6024e1e9519386a01f403c41e4e4f94b6393c41f521d909a0c3c1fd9483243a212295ad59d272d4b9e69c92489dd3597c52d883f248a3ba2a05ca5b107e502c9bc51f793ae457452d883f1b023ba677491f725cd502e8f99422a82f1d5ca0b500f88a6403a688c7271a214e268d69389281545fe8bf883cab37515cacd951aa4eb457452d883f107a291c7f1916325cd40de7df93c4a2e745cc81b541b83e6490aa14c84b0946380c91d9429283547b641d872b23d9569e4eb8a9510822704ad3883aa6a74304962935324e9434670390d0ac4358848685541abd65882b51d6a31f81507e8c8941f1f7e5502a3ed47d283e2f4caa24d0ba5d64b82802d00510813ff63a68ffca00b21148028d0b1076134c30492b49a17493480292f510762114304884309a6342c41e933f1d9e494c87b8849041e17242e285c725ee476c9788f2f0f9a36940f483ef04f20b8499a92df2b023cec9258f4d26364154b5494a12c1e374438c871b063a0c6c7468e331bc220fc98087e923524a2c9cb866119da493441d851923d63c6440986f699db33b46778d1c9b4b4934422900525ee476c3e692f11076134c304884b09461cac35d8e95254e1d343a495291b4a4e3a97fc5c52ba9342e926900525ea20ec42284d3267e494c87b83a70b8a171c97b91db1092083c68581e907de09e417092ff2cf244c4893957f2746041480e8f4d20aa51ac9e192d52d0e1fac68a8cff107e55a47514d0ba1ee210c424820f249a211480285c50b8e4bdc8ed9253074e4bd441d84d30c12212c2518e9527a650549538d0b215653bc0e295bf00a23734a01831b03be36fc821934504c60994b0b907b019d53be87b884310923f0c42290051076212c5bc84d3249a17142e392f723b6342c5b289c1219a53bc7a685671492396cb1990df21ca128c30493d3041e494c1d39653282a275c395942f1f7e2ed42e48aad186e296c54a967127023c2cb2c91c32922515c9e290f515ae598ca4c91111f923a948648bcb221d55fe87b83a710761824abf8d232085494e41d8845200a494c26986092569494e80292532c7a20ea929c843249a1d5c4229005107656e442485c50b8e4bdcad9948323b620fc9298e1d0eee46a49da8dd5260e493480292f5296243dc1d395a119ee33b40ef9344ab43211441d9005249a568441f92f521ee0e9c3ab91ef0b924cfca8585c50b8e4bdca0a91db10961ddc0f4827905c256049da904323524c1aabfd57f2531401642290050b92213a802d0f7200a4c3470194d110914c3641d930d108a182495a530da00a43dc9868e0329a22122986d00507de43dc0f4930d081e104c4229199108609e41708ad717ea20ec30489c1219a47c441e8a471d5e396ca92933f0b8e58cc6ff95812912311ca1a8b6510922de47e1820f2a6253449d38c370132026c96a8eb307ee478ca8490f7200a09e48cc930d07de21148f8883d286a20eca92884929a2026c04c92d51086104c20795310c124cfc7578eb307ee478c9818bcb186e2d9456b89c1219a291c72d963329122de49d380510602083c7e1962d247e56046238dff155a0b845fa924d2412455c22487370e821b3c84f85011b4a500c4eb94331dd2394c79795b51dc23d6c8e18d7d250e362c6e49100a4133efc87b88491f862f2c87592d100a22de45b28c47108a171c2e295251d5e2b5c92689c12a863c4c73a92091d3a275c7748e532b6a470cad892872322316462d92eb0f5e3a949fa92c517a651f4a4c94f114ba1facad98581223d5426a84960f176e5a1cb5495011d564afca7c84491d023d6c280857b152a275c52e94bb1f2953e64248051060243dc1078845249a3c4ca7c91432aea04447888fa5205a44147364e9d8a1a145474e5435908a20eca1a92ff2d3154c687b820f1076182441e933f1d5e07a413c82e125ba15143e993472a8654c49d1833f0662459c809914507ee099c6738dd11bbe524cb5451f1908a4c348cc8843200a09e487b82e1107652c4424820f29a247c480c943529f1406618d827921ee549499f9019107618242e4827921ee07a410782e1074e4054132831b2966449c6828ddb00a20c0442181c52cf20fbc20784132a4a4cfca1095971d66500c85283f72c8e53fc99c91a7288e406c085813f02d9406680c94c8ad334934b4c9596a84320ec87b82e1041e449c9d181e9074e405413486091a0a146428f851b0a3a145c92592b1249a508442182792a4a4cfc6ff94cf249a44fc3ab883b101e3a5ca7586db0daa1d042a1877d0f9248b46e290d6a99f5aa494c94cf22523e7c1fb9647027e420286bc5f521ad4c3680290f7261a212297fc83b0c12))))) (q (q (q (ReplayFast.packedGroup 6 0x4d649f692c703924834a9292911f5142c6858947502020424ab092611daa349c86093c31cc644748d8903529d24322948d11d25213ee68f48fbf16ca2114423962515ae3fcc52d8a47248e20fc41e8fe32bb25534b269489247e4bd45e58279176a4db4b3f913d186e59d44eb95b52cb2464487a88491f865254a2b8bd3277639a445c933f22c647cc96b83950422589c1739269155a17141fd8edb1f7249f454a946327ae171c97b8b792932443c86494e52ac23b548608e632232388c4e184d309464e3c87992a724de187c3e686ff1d1d47a697a8279109559fe422967f0b92213aafec1c92bf952565bc91c2acff2114b3f88451fe620fc42392f5117221249de9675011e09e44258287041e0b9c42683fb292a1824269872b1f6a17042519525254e4cfc6ff861f0c561d247dc935923d249bc37f9181290e456c8fa931ca30320f48c09504a92b52544228ff3107e211c97a88b910924ef4b3a89d7011e0c048f9827910963efc5da8bcb14b6270c922952b2cd255f483793d526b24fb40e4933f204559fe2e08842acd31724422552b908a211cb1288491f862de4872936d1fe6296c41f967513ae55048ae8c4916ca2b5c41e952b2cd259fcb3e8e57293258bca4496592222443c81b8f2921924b82a4ac8451fe620fc42392f5117221249de9675011e0a0c142820f05ce21341da905d107a52549c78dff26b25912a4ad2f5179609e45da884b1f7e2114423962510923f0c5bc90e526da2b5c7f9883f14b622e49de967513ae55048ae884d05060a1482e883d2cfe52245b29495148e458c7f18ec12cb246448e19457277637ec5e98aad1ebe4d5ca5a8fc523e631244e196692932443c86494a721fa472c54a8e22aa97558497fce6325fd4d4eab08bd326a63b526adcd5b1aae03649ac8ef91bfe552a9ddcfc917962f4a6bdd4571af658ba97ac84525ea170442152f5908e4bd41738849041e4eea9e2d183278a4b449758de7a1f24f4486592bd25fd38967128ed4a5eb4bd46f38fe1234e2124a4ec8471f8621147f9883f176a58945e585c91f7e2de4872936d293a5564a928dff0c3e5a2401e9213186e4f344228ff3107e549430f8dff1ffa1aecb3a87eb0b8a4b5c2e3909325ee57543e685630ace1594ad983011bde3804793857f08ca49cc75b8e9b0e923a3c6e29185209e4edc32f877f1ba617e482353cd949221147f98a5b107e59d44eb916317963efc4238fc3176a2de45b28ad722ba5934a4493a72a024644b1290e526da43d41d3803d155a0b9c107808f279a3ef49ac924f1d82470ca2b8bd32a8a526495b93d6ad132f2c7df8bb516f22d9456b883f2cea275c8ae8a5b108a5564b269489274e54048c895250c3e1aec2e487eb107a56d4b4485c525ae470c61b85c728ae43d48498bd30f9a55146f794992cd2128c395926f10125a7a95bca9528c5484e7fe86bb0fd6484c40785c50eae4adca4195c71e5e4a4c75092f6a93b21147f9883f25561c84ad9554597963efcaa2910f21923a9297acde7108e4bd4a4e884899e733cc88452ffa1823b526f3c8471092083c6f38845109a3fcc41f967525fe213c42494d72afa211c1d3803d2ca639e442682e72bfe0c0404793d520de104ca0391451df24fb4131824522e5379e4228ff3107e379c7f08bb51092469c42696751f7e4bfc5b288472c4a2b5c52d89d72a82457467d9489247e291c8b18a95107a3f8cb5196590b8e171497b95cf186e460c76d8fc318922de48e19457278a43d487c90cb1daa430495e93d128be3f2297fc5c9108940464228ff314b636048f989d7107e2b5c54a9604a80f211c173808f280e4042a95c5c91089379e4228849108e3bfca4ec4172bfd35868e18bb51ac24f14a2b959b255e52727f0c8492b523f844228ff3107e379c3f596752a56213ca8e884710920bcc41e968925fe54942e38dff21263cbc107808f26b249926f3d52b109a4cfcac055cf908a520c41e87d32b9e379c26f85792a4954ae2e488449fc3212442382111fc200f4a95826504c6469c92f8295051e0a4c0ee82f326824e34427951d26ee44cc97792e908224b249249099038206e479f4fe1a71a213ca8e8847109208447f088451fe620fc41e8607271a213ca8e88471092084499f8f972a4a4f2494788451fe620fc778913d10794a3e947839524ba0fbc6ef93cf1c2e3d8470c93030af215d4a1d91d2a7934cfc9c695809f2f211441e938d267e4ba44278f9710925474423821105e64f244228ff3107e44f477853c9a51e07a49e493a11c6a098c20681c11ea14a3e42382f3072a4992778c84d1de221129a3ce0309a641129c6c5c91089469e8d38849108e083c9c651a79092212cad491a7109e4d1c4228ff3107e2124423884b05e620f494787eb227a17140f483ef20a65aa42e3921f21264bdc7978e331bed4a3e42591a7109e5474424884705e6213494796a92afa5604736819122663ab491051a78b92211289ec8450b8a44f29a3c84b109256a4422884710960bcc42482110b92213ca8e81e9072a5aa49ef934724c93cfe423839d1e7e469c6a3513da27a35346a99542a81b503441f534ba8ba546c7d39456abcb5474af253d5908e0b9c01e820f27a93cde79b80752695408e42683fb061e426c8738847041e0b9c9069221204649ec1af832f06664b6a73fc83d107e) (ReplayFast.packedGroup 6 0x1aec7df87272c3e59d44eb915d2c5247cc33e966114b62b5c1f7884916f2504483e8fdb1e363ff48d791db255620f45248f2f23365564a928301011e54ec3a4910b155a5934b168dff0c3e37bc6e2910129124d6499891851d1e2f2c6988f2d2892270c62390771c9e17e4828920528fe52f4a78945d1f4e507c87a90f921963b5486092bd27a23b64a3e5411909a0fec1f788451fe620fcb3f92f5228e09e4a08933f1d6556e6b3586bb108a59fc97a87272c3e3fcc41f96750cfa5984adc8dc31bea520c329880f1e621d84426884926021fbc93b83fb0602466caac9525256a023c3a485c71bfe187c6f785832662216c815939125da3f1c6f58eab1faa41140dc933f01be3bbcaae82c92bba39e40f89602acd75044b358bb7109621147f9883f25ea59d44eb915d2c5247ccb3f867d2cc2296c56b82c305820b341718413081e0b241f79147109254ec69d95592a4a2ab4b26962d1bfe187c315948926b251d492d921d1fb63c6c9a191db0ece2924a648f2f0faa458c5b194492bca359491f8c4717965a846f389c3267e50e484d952d26060fdc793857f1df241e492480a91c9634e476f8ebb020a390a6f3cc37176e21147f98e4f1bce21147f98ad7152a502a6f3d6592a3646446f3525b8cfa20f492d8e7127b1379e5e990f51f92379a90ec3ef109a55f490e956c9a7721147f9883f25ea59d4a9d83ef2cfe19f426984dd09be4f6c69d884d2afa0fec97d9125009a20f477c80d927b1579699f9580a24b3384ab6566b909621147f9883f2cfe4bd48a3966b04f221147f9883f25ea59fc83e884d07f60c3c89281912bca21228a3d14722714bd697a884b2cfe361442292ff235e54942e29276a34346848d652ff909a21241da83fb25fe0e5c18a8d85108a3fcc41f8417011e087c180923923f259d409a93832a4a54ec16d93871c6a4fb4a16963b1be6506c0cc918ea45748ac56b93d72cce508aac4d3832b1157060e495c0a5eb55bc42452ff908a3fcc41f967f1b0a4cfc97f92f51ffa212c35d8727108a20fc41e86070b8a4754a928ded24ee192c9c891b51e3e3a9c2cc8e7f0bb235c484452f5907e47544258727109a20f420b93af22931f648be52ffaade21227d3d45d1f4d36165e588451fe6296c41f862913ae59fc6c292ff229229248b1884b235e212497a915d0c4a2ab46ff91f315ae0c040479331138647dca4b8b79109247a497a8d85108a4bfc42585c91fe620fc314953b1bfe023c9ac8e93188e51d47df8bb50c4a275cb148ad722ba58b452d964d29124c149b68c37295e464487a90f92cfe45245248aad23e63b3c6ff88451fe620fc3148849011e4d6497a906f2a760c0420b821f2cfe361497f91491492212c2e49341062a1aec5da920713ae189455691f314b62b5c94f906f082e087c1cb9341062a2ed442591f32cfe21147f98a5b15ae47e454a81352706502c9bd92d3207657a4a02934b16c60b7ca0790b717a63da4a5e94b4a53f4a7c09a938326f64b4c81d940116c60b7c79b940f07ce53dc7b4914b297a2a545e990b729694a7e4228ff3107e59fc8a48a4910961c9cb0f867d072e1aec7df8bb50c52275c3128aad14b62b5c1c5929f223a4e443808def28fe57e4a7892ab26962f4c54a90c90b8e443c7898f8f22ca52aa767d1b12a964f447678fc8a66359fc42284d328724cc42258f271aee473a749c417043e0e5c9a0831507f647e47a4813527063a4caf4941b216e53349ad54b5a96a3bca8a4c84b235e211433e86070b8a1f6493b954322ca452422685771c2615cc2f18d109d9f2f4c9a58ecf26f153de5da883f0c52275c3128aad2386566c54a9422a5eb3614b3f88451fe6496c41f549d96f252ba8f4d67f1b0a21147f99343107d4bfeab788489db32a547c74fa7ab623e9ca70525b908a20f4303867d0fb2496c95587671db2550a902d0eb240a3eca903c4110772481ab2eca5b2cba20fa97dd58125f644ca6c2c84d10920ed418f83fb108a3fcc41f86291bfe0c04047953b1b0a4e1aab0d56123624bfab3fc8452cfe21148f485c1108559fe2e4884ea3d3211c424950323d259fc424949d108a3fcc41f967525ea47a442485c929ed5276a4e95a910915276a4e884aa9ef4d041419133062a211c10883a7007a22e4142828320de4e0ca7b90e724a20ee49249406a3d321244239503107a21147f9883f2cfe47a481785c50fd6171c7ee92f71e5e3a34b3f884925ea211c1078279293a583a8f4c8471092540c8f48fbf16ca2114423962515ae3fcc52d8a47248e20fc41e8fe32bb25534b269489247e4bd45e58279176a4db41ca88490422589c17392692c862ab4b3f8e691f8659d489e89d7186e458cada94952cb2515c8c893bb17a643d47dc8c4727a243f46798e63108a3fcc41f967525ea0b1415e82872cfe1fac4248ddf1ab603649ac8ef91bfe3c9ca92871f2ba5398ea3a95611daa430473191b12192443ca4c92b727ad33ce7dc8c4723d23efc5b28845108e589456b8ff314b6291c923883f107a3f8caec954d2c9a522491f92f5179609e45da936d2cfe44f461b967513ae56d4b2c919121ea21247e1949528ae4eec9e890fd17a60c5473488b919e64cfc8738e8723e60b1415e83950422589c17392692c860a1c55685c5213639dc1f58a95216221147f9883f2cea59fc424884700e6)) (q (ReplayFast.packedGroup 6 0x2d94a1485c110862ab499f93f91aba355c6af87011d9a3e0c96e8ad725620c049f78cdb13ae2f2cae0966d14b6597c7ec8ee9248a026cb26936d1a56525cb2c919125d637ec9148a49238a48a496e89c128223bb4aa9884b21ee4014108953d0b8a20ec9fc841728524fbcb2f8d5d1abe3e0c52d85c110864ac44eb924515ae2ab47749497274a2d945da951b152a598a8e2d1c5217b212c7df8bf517a64b145da9005082e43dc4e090f9217a552c877911521ce443c99582871c82436454a82dd1ed24f9a995c84b200a105c87b883b26564184720911d27065692914c83b21ee401410894111dda105caa985c50c124b7442584a327f2203c1ce8cdb0e0246248309229223a050cad252ddaaa6212c9fc870110764014a088eed082e17142518609107a4b748c48ec328714fe6a9e90f7200a504477684172aa61704421884b27f2336cac494111dda54f4aa9884b27f220ec87b90050422105c92685c5285218241808ff90c56187c99f87570fd6128cadb9315285e4ca43a08ed31c823ce404d8099050641c46fe9584ab135624a9a4cdba00a105c193832927d54fbe1809005082e43dcabb93ef19b63d1a9fcd24d0eae203c41d8609107a4fe49119232a853453414383012851554e80294111dda554c87b553da00a504420b90f7107e54f477690f7200a554ca08553d90960c54abb5561a7a25582776d411200a105ca088eed267e4014a9e831527593bb641d8eed093a377ca0890f7200a084442587010e561aec7a6926f29e63d049d19155223a1a7418a926a9ddb20ec269924d1dda212c7579411082e4012757ceaf235e415a757c83b0c123abc87b8eed1096128c9e9900504223a7cb2a8b6528220c5461b8b79249a1724269872b285e3c0c74a8f4d0d763efc5da8fc31382502441f8a5b2cbe3ff43f585c128a6593456b91691f6a4cfc7fc8843155a275ca4485c7254e37fc30f90e71fb24e9c5e587491cca481ca80936d232243d49da87b51e264c646ea91ed2a5229246f48dcb1d9657348e1948b28ae52645e9910f1f92432493e94e52a9647148d853b5a82240147fc8dff240e20ec425872b094650bc35d90f7276a37546b1906b107e49346d98d9f1ba54ed6425883b0e560c04251942f0d7643dc802839d04224934a1c93b52a1e44746e98dbf27be4d146f082651cda4fb498751c5988e41aea9a813520d53a7e41d860909a63bb44258e950d761cac25190f7200a3abc1ce8211274a203c74f91c5283a36fc6f085c50b8239b442195a30b8e5052ad1c1c50602568a8e2c83b107e3bb48e288430c12134c4258e951d5e43dc25193d31e9a1aec3959005073a08449d2880f1d3e50746df93df25623fe46f08261055e37fc9a292f89ddb4014734933f1dd93abe41e883b09a640149268eaf1096128c39586bb23da360c96b883f0fd63ff49c78fb52a86187c95387670e92479ca944eafa67e3abc7769004a7d743dc802821127d642cc9c193f2a31343dc802821110760a1c73a844923114c56425880f282243dc80282111076374c74193150ca20a1c9d5548ba00a0c5442590f7138220ec4eb94f113d64ae4a65948b01da03bc6e886fd217e577c72352f5ac56569aa08c8450b92213a8f0c83d08a647826e2c8451b8a17044214dc59b8a2124a088bb5108a3fcc41f967f25ea56e461b966b0d763efc393961f2cea275c8ae962923e619f4b308a5b15ae023c18091471fb63c6c7fe91af23b64aac41e8a4923365564a92916316f21d248858aad2c9a58b46ff861f1bde4684a449359266246149c88ec11a62270ca07869b295e53c4a5e8a9516c6460c9a59113218a35847e490c921ea3a928a3c8451fe620fc97a9675109254ec180808f1b8a5044b3f91472cd61aec393961f0cfa598442683fb22fe41bc6f588451fe620fcb3f92f52cd656e4a0888492cea54ec42683fb22fe371454a8ad713ae457452d9541259a5224b1090dd1db655f46248301176a451c61b86bb1f7e1c9cb0f91f32cc2134c4e18d812c0a4c1496c8a4916f252bc8c195fd05924e1c4228ff314b620fcb3a89c31b022b5c4eb91f32c0a2ed47df967f1bbe48ac9a5903721ea2f2c87c8bd321963f247125387a70e3d246e89301294637cc88e8d351bfa4e4475f8def1cd557f6adc88451fe620fcb3f92f52cd6504442496752a7621341fd917f20de55f4180808f1b8a451cafe927b109221147f9883f25ea59d442683fb2cd63efc56b89d722ba371452d95412b724b34a44962121ba134c4e18d81152a47ccb3f94112a7645fcb029305176a2de4a57918325b2292476d8c49186e377c915934b206e43d487c90cb1daa430495e93bb27a149ee9c38f491ba24c041d6927b1be654447978e911d0e01349a48ef89bd7466ca92874d0e9237fc30f8def10b64d64a9493911bd64e1c7a493d91d56128c88e83ad077e37cca5192491d220acc8225349a6925352748ce91280a06640cd9106a4571aec3938a5b107e2b5c85a922b2711535606f80dd29aa492485f8d36a5b3211426f8ff3107e59fc97a966b28222124b3a953b07f645fc1808dc5228e1aec393867d27b201cc06c92d9267e4e5c84d8ddb0c96531c755934705720accaf4517f8d761c9c33e883d23aa1f649ec917f22fa377c46d91609b8b17244225411908a3fcc41f967f25ea56e48a38c372cd6) (ReplayFast.packedGroup 6 0x45be99e884b04f258d48b7884510823fcc41f92591092353c6e283ef200a5474af08191250a21342e393da9a9f21244208ff314b645bc41f8d4f267a212c4228d512896275c8ae96212a824014a8e808f23e658d434092591b8a2fd420983ef20de30dc56b827905c62edca6895e12a760c045b1819102063964759928507ee213462387eb22e251ac52481e719c23fcc41f8d4f1aa2512c304934d099e3c9c9a78ef91a0e4b9a670c9c319c2397c8088d3928ea493c54a9489260a596492490b5208a546c1468bdf27894cbe99790ca99ab335c66a8dc5200a5784424516f9082212499e884b04f240141718dc5011e45ba99ec841285621126b7cd6f108958d6b3f88409ce739cc6e288409ce750ac420568586c65a129cdd67f273639ca6c8d67f1b225042b0fc73b2c3d3f3eb3f8fcf282147fe39391feac6358c4b3f547ba8f659fa77ecefd2cfd56eeadd883ea6fb4df4b3f4e73acfe39cc4274fcb9f9659fa8f0d1e12cfd481e0e49206aadf55bc87b517da2fa59faa0bd4172cfd56d67f995b49f8b3f14427540fa81e59fa6decdbd2cfd4d2e9a58848a74b4e94b3f51d5a3aa59faaced59d2cfd41be83790f6abdf46acaf79634a57b4f44865d0f921964af499e8ed4ac030a1cb0050d1952a21047f98a5b21a1381e54a88411fe6296c703567facfe504299ed33d2181558699e9560a78b4cf49e24ef5a67a3bd286dd33d21b5342e99e8d0aa1974cf48654ea5a67a3a9283ed07d109d459e99e9166a64b4cf499255e9a67a57a2ac0d33d2b014a1699e9284a1cf4cf48735401a67a500284dd33d21353ace99e8eb29d3712b474d533d90821724422510d97963efc8864dc59b8a50428b5d3411d0d4e769ce916b26793a6e37d874b1d35493641f85991aea39ea7f9d4111fe6211287bc84128232124422941121ee4014108924d10763bb420b953d2aa6212c2518315060239a4701914d099a133c76993b305060a1479a87eb27064fac82e95571e2656949f98dd90206210c88e91332b0a48eca6392631bfa48dc88f4f35a8223bb441d9005082e43dc1088e69229a0a0c79a83152a7a554c42594db0602380c9d98ed305a60e542518609107a553442195771aba355c6ef927929e63a148aa911d2c2e569468c90b3009a33bc77c92a51f5d55de79a8eed282254f480283152aa6212c20b90f72aee20f441d8301042239a470182d327663b4c926860909464d8c3f585c52476543c8e993cb249a39a441d883d2a7a504477695531096401420b90f7062a55dc30494db06020844701954d1086171491d8661099a133c78987eb27660e546f08fd72af638a47bc93a31bfe1edc793965520fe341c77c8dd1223a33e29e5cdd3279659ec2278d790f9a1f5c834862b24814d8e80283151076212c251860921ee4754117936322c2417c9e5869b298d39a6776883b2822401479a8315082e54f4aa9884b21ee55dca6d830113ae49343048e6915ae2f2c4e0965f14b60e5461b84a31f7e2ed45fa82110b82210c556964d267e1714ae09489219a3f649b692d12b12311c82b8b651d9635746ab8d5f0e023b347c192451dd2525cb2c919125d64cac14391892a924eac5248a95223a598c8e8951b1efa42f2995d553109620ec80294111dda105c87b831520ae2d9476587011bbe355c6ae90cd267e1704421839509460844995954905064e0c9f595a51c6e040c0f28e851ba24ca49ca5057a49a46bc82b4ecb90761824aa9884b094654f480294111dda105c87b8f35062a55dc7fc861f0c563b2c926883b1e0650bc3a0873722013b2ea6d89d70b82433456b8ecb2b12311c79a8c371dda2fd4a08953d200a0c545e59553176a212c7df883b0c12105c2e090f72aee536c4eb8ad7219a3f649b692d11ff218ac73489c12cbe296c2518fc322f63f8c84f94cb2aa6212c41d84a30c1245ec5b29411200a105c87b83152aee2b5c4e0965f14b61704b269489176a3f0ca808b79274d532e5b294cb21f246445bc93529d9729247659589188e30dc5fa8bcb176a3efc7ec936d25a22704b2f8a5b2c9a522455688431cd259648c892eb27a243ecaa591b1258a2f4ca8d8a952cc54d4e8e192eb28ae4f449a95589a19a50448028315082e1704421958921ed532e5568843138220ec760924529964654a5590c7152a45b284fd24d10763c0c227942f213e1d0439b90cea19b554c80294111dda105c42590f71e6a0c54abb8ad71382597c52d953d107618242e0964d29124334b168aad29b6275c7348bcb186e128c7df8bb517ea20f452395b522f63f8c9828b6526da5964968919125d6569c6ae8d571abe3e0c76694f12a362f4c96294e521f63c146238edb2a962a549e391189e0b2d944eb8bcb1f7e27048d88f051daa430471d9117222a443c54a93e6ab4f3bb45fa94112a7a401479a83151796554c4258fbf082e43dcabb8ad71382597c52d883b0c121704b26948929b6275cada8bb5094620f48bd8b652cb246449758c37219a58b4982936d25a23f8c52388431cd23fe4315861f155a569c41e924d1076316462d8f030f5a4f2c84b942eab4f569c41e8fe3148e296c4e0951b152a4bd2ad3d27d17a64b14a72954b223244548878a952c56569ca4c4f359076554c42584a31f7e2ed4a9e900528223bb420b8bf521ee084492689c11e6a4e942e285c9101e))) (q (q (ReplayFast.packedGroup 6 0x12bc7a28f591a2e5a129d9d56f1095340641e8f271a02401441f88450c523c9c20b954d21ee087c6f1808f0602144c9d98fff26020ed442695bb2b2534065bc900514b620f452392472be25884680883f1fc6553420b90f71796087c6728ce9289a51d461b8bf519d638549578ad713ae47cc9de83012ade458c5b18fff1a5e2ed4a378e59076a5224ade8c47274e4db4a8092d1232243e49759561221a515ca1e950ca89b5134b00827929c236f442054e1a1ee105c424821f29c2211ca2682850506401413c884b0ca60c0404791ff2002553485396011bc6505c6e990f7082e211c180821f011e47fc32988450fa235d470592431bb236444204e0b908e194c705883f107a48948e98453249a183c301905b0c561ac471086b528f21bfc7e3500190920c04423821f108a21341da81f10fa23ffc8008f591e4e09b469e905920661ee47ce5417a89a09e4a0b884a9a5f34bc69a9016a82f505c420544d909243dcaa69176ab27564ca2654e190925534a8190f6a00b3fcc420554d9b8a2102939c04d24e5589e42383952c4d3bfe77f8dc51081460e7df91829edf3dbcaa688409edf3dbc802884329c2023c5fa90dd148e275c728924715ae58b4b199489155a3f1441e92bb1bbe4cf44248b791a623c24a81883f14b649d45b18fb31fc6458c4268c491f8234348e18841152a2ed46c491d52cba527483e8f4327ae566c7d69322a9c353847e2cfc510813dbe7b7969310813dbe7b78c49109a43745239247107a4aeca708ad717ea56345568841152a381c7f9967f1092362430395d1107e296caf894890c523f8cb16916d218e4c147fc94e716f24e7c5da92b1295e518c9a593c4ab1b56344204eff9dfe210286ed0dd10814af661b92bca1bb17045e590dd253a371480288492a062d8c56b8d811cb23fcc52d89d722ba5934a44923f257652e4426884327a22ed49b68aad18922fd46c492b9267a432c61b93a5152a2de44e194232ca24f5cb2c91c32c5e4fc2865d29d200a43746e288491fe6540c5b18ad71b02396452d89d722ba5934a44923f155a52e4624884d17ea36245e592bb26da4b4486553d19b8a343442450cb9db6432c54a93d122da596a86ed42b10814a7694e942b10814a7694e85c110814a7694e94b9109a210c1fd830f267e426a94ed33d253a53f45e594b9109a2ab456b8bf518924aec4208a951c0e43447f98d892ba220fc76d83ef2912536c5da90dd1386597c8b690c7260a4db49588c3725a2432c9e892eb293a4642958cff3107e4ac426c8f31272d4a76b3f88409edf3ecc41f8ff3108152e67d9883f1fe6210283ed659230547ee5e591fa9f673ecc3ab8845109241f43f5933d200a2104b3f8dc50b8a52e47b7929d0d823f3c8534fb3908a21248028fb314b641f4aac8aad0fd62b5c6b79503108e3f6c3b4876710822a54a2589d722ba45b493695b51e16525a936d0050fd655644218849108a35bc047830120fa540c4238fdb0ed21d9c420944b24da2de45b18ad71f66296c4eb915d2c9a522454a8e072bde4cf4b0f8bf5186e47cc55691c31dd6311c3c387890f163efc9ac95251bfe187c3158d0d176a527481f91831e4e4b448438d33244e4014aac884320fa21246b787eb108a023c1809503108e3f6c3b487671082512c9368eeb188e34345da95250c56187c3c593590f061e1c5bc8b6323864cf4b0f80e1206e515c84794bd247a42746ae8d8d101242a281bcd6f10925564421907d17ea401404783012a06211c4208fdb0ed21d9ca258a951c0e2b5c7d989d722ba57bc3f5926d1dd6311c6868bb514b65934a44949d267a30dc7df918325a240dc975910d1d49489e9138eb717961bc48c886c11cea4baca5f952d1d4a45c44e1910d107a29246bd503f8c56187c99e961f200a3be481f8bcb01c24274a2b8ef4a13b52f484e923c9a1b09e468681912b015496422884920fa40146b79503108e3f6c3f595591086023c18087690ece2104a25926d1dd6311c3c58fb32a4a171c6b4526da4da316ca3a878126b303649ac964f1df13bae5bc884920fa40146b7950316c62b5c7d98a5b2ab221144238fdb0ed21d9c420944b13ae4574b269489152a381caf788431dd639645568bcb21d53c2e8b18a490b8e52fc8b850eba00a540c5b191c3274e023c4eb8bf5186e47cc52d933d21d6275c80292bb1b124d6478593d71bfe549491d91c6a1d743ac6f0954f277e436ca738a4922c6518c9eb8fbf1e1543ae99e8df91f7e43acad8932e9adf41f46e288409f673fcc420507da0fa59fc4205559aab221027e7c49b1f9d4d2e9eb934aa9c337144204ef5a21a3bd2785d23f1e16470ca708fb3265d4c8e99190371a154fc68c8910d1a154f1661b8edb278936067f98a5b1dd54af676d92bc9c5f2114717967eaca32b5c7f98a5b2ca220faa08cff314b620fca08944b1b0147ee87591fb1f7e4fc29cfd0c3273e458a99ed33d10914cbe968932ea67b4cf441e884b108235bca73d67f0fb2401413c94e704f255344218db72b02335489954e7909a539c8ed50e3a1c6561ca2c533da67a212c13c900510823714b1a916f19ae3434424516fa67a45bc426884b04f221246db963522665602b1ac841108a1704421516fa2de4cf442596351a9e496441f4d4f84f24014a7394b8a4b33fcc420516f908a21048b785c11085) (ReplayFast.packedGroup 5 0xc04a2155938c52564a967cff31081481e6e288409e5f3cbc7f988409e5f3cbc20b9207109a0c7c42492cf200a0fec99f91669e5f105c903884d063e210442492cf1e5e211441f821f2cfe589c425900521ee0e5c8be91d52082210441f8845082e481c426831f10924b3c1cb91d51e5e45f441e967f2c4e212c8028edb1386557c9cd4edb908a589c4258841240e31244268edb186e37145fa8fbf176a2f2c56b90d11092105cad68b631cb22a54703831f259e0e5c523924714b620fc41e8fe32bb246aca44923f26da4b4487c91d5200a55f4b3f90c32d4659648c892eb2ac2438c5bc91c2a0834104047830123fe4eba903c315240d564e41e95931d361d4476e52079092481c10f96271096105c422915f108259fc42294fd21ee45dc2e288450b8e46bc41f8629200a51149ce8469107a20fc18a87eb27060a0c14290f71e5637f49fd9242a40f087cb13884b200a513420b884521ee54ec820808f0602481c739938522ee429c175915f24a2439c41f885924924fb44205041860243dc047821f200a06444208dc522ee410485353eda7da3be46e8804d1b3a3a1ab13d325200b210442285c110855136424944d07de212c802884521ee087cb138de3108220fc8ea883d22aa553420b808f22ee0c04b0091ff1dfa1f648be4de3a89a0fbc425884107d60f9c8aa8315200a20fc20b884521ee087cb13954d1bc60e5c047917706024d048b593852c020a14141938307a63764081940f2c264944967958526020ee49248859109a37f40dc91af281a3be479390872832474c8104ef99df2422c069540d907e18a4a069444a89b513418a954d2766504c8b5d0f722d645daa09c3972826040cb0853fb83224fea9d9d44d062a401441f88452a9a43dc10f8de3107a4ecc68091770602580414282832c3a4ecc6809005107e21148ce8ce50c4a1fac7064ce5a33a401441e93b31a0220fc67287eb1ef13396a268c372a9a2fd420b90f7179633946758e152ade2ed456b900514b620f452392472be258849de8b631cb25934a44923f26da4b449d98d01255e33a48ce956f176a43dcaa68417277a2d8c41e93b3043e589c8028a47248e57c441f8fe31796296c5fa8de319d62b5c8719163248e57c441f8fe314b62b5c42286291cf6474c5bc955f1f01458e4eb91631d822de48e14ce999d24bac8c8950116f24e9a674d44d186e3394674947524fa467487b954d22ee0a0c18093b31a020c54802883f108a55843f58c4703e20fec1b1935b213637f40cc819b22663cac3149272ac3b210c312961d108a20fc42186250fd63832b0ec84d076a07c41b1961d206637f484a91d30e02)) (q (ReplayFast.packedGroup 4 0x45b46fc95012322342c886945723863a2cb1594972c16504286ad0d51b022a5ab00ce071092211477f90f72c02270c420937d274a023c89a560190823fccb2f92cca00b212487b90052c0221046e29176a00b2104802917d109a0fec18f9325267e426a992d005264a47548aa8ff3107e59fc9948efd2292371479790f7270645da8a4d149107947567f9883f22fa21341da900507f60c7c10f8f2f082e21148ea9383026e57a40f98e1aa653212c10f90f71b8a4ca4853517da2fa4c4c13c884b240e087c87b9329214d45f68be916b259e20fc422884123aa0c5498982791096580468c8f2f1dfa236c1c08e84a2fb45ac41e88412cfe4b3c41f87d922f94c4e87b920722ed45ae90390f71e5e4e0c8bb4d19a40e3cbc68c916b26264b3c41f883d1e5e4a0c420967f108a181c9b385970b363a9c8ea9401200a4c9442583151a32087ca26841721ee58041418e8722a633c4a07915511b620344048e83060247fca3d911d2886357cac9883ea887510c1c0901c9d07212c7418dd322c2197c32791ff2b5e3ddc83a90ab1d8d4c4e903917721ed503e4258e832cfe503c77e8dd311da1cec39a91ff2b5e197c85590752626206478a5401a00a4c9442583151e5e105c4228343101e5004b0093831b7a20f48ea91e12b3a58c47e59140a887) (q (ReplayFast.packedGroup 3 0x460c96892bd25d62f2c8c84ff39fe6296c99e91ab2bd6597c4eb89c3265a38bcb11553ba00a4cf47df8bcb21ee2124a9d9601108a52e442688411fe620fc5bc8ad716c6434472c8f6f2afa37e48728e07186e312477f8bf529b6270cb2f92cd29124e9c8fd92d1257a4bac8c895011a1a2ed2b00d601107e3fcc4205601a00a2114a5c884d2c020fec42185c11081580642288412c0217048028849108a52e44268eff21ee34344215601952a21047f99005108a211ca5c884d15ae5804a448b631c0e435472c923f061e2de49d3933d1f7e2f2c62488491dfe2fd47b78bb5274a4db44e1965f1e623f444218aad2546) (ReplayFast.packedGroup 2 0x845108250ac4228eff109243dca818841200a210c2e08844a00b2de4802884529722134b008c3718922d8c4248eff17ea3dbc99e8ad72afa210454a8e0721a237e472c90e52a763efc7f99489274e54044229005297221244268eff1a1a43daa80cbb52a02)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400080000804000000804000000000000000020084000000410000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400080000804000000804000000000000000020084000000410000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400080000804000000804000000000000000020084000000410000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 52, 58, 86, 91, 101, 170, 179, 206, 215, 235, 250] 0x400080000804000000804000000000000000020084000000410000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 85 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 89 ≠ false
    have hv : Q7.OrbitH7.ext p d 89 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 125 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j10.mp hpred)
