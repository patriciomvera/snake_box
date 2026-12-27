import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x126e46274))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xbcd722e2)) (leaf 0x1da2f45688d))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x15e27c4788b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x12c828)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1d239454869)) (.fork (leaf 0xf21dc39857) (leaf 0x142854))) (.fork (.fork (leaf 0xba13425845) (leaf 0x12589a)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xee19c2b847)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15587a))) (.fork (.fork (leaf 0xd219422825) (leaf 0x10d613266)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1e61d439853) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x103145) (leaf 0xcbd9031e)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x12620c09803)) (.fork (leaf 0x16e27c4b893) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x130830)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x128820)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1de39c678c7)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x11762744c)) (leaf 0x1ea3746a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 3 5 (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 26 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 29 4 (by decide))⟩,(up h 106 [110, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e639c728e3)) (.fork (leaf 0xfe1bc3584f) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1021041e831) (leaf 0xc4581300)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x4f01e)) (.fork (leaf 0x16626c49883) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xfb5ef25c)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1021e42c839) (leaf 0x145683504))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xdfdb836e)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1422744c821) (leaf 0x2b7))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x111e1c436)) (leaf 0x1b635469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xb212422809) (leaf 0x123816)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x4207c0e81b)) (.fork (leaf 0x1762744d893) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xd619431823) (leaf 0x106e06262)) (leaf 0x1de33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x13623445883) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xeadce252)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x11a804)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x11f637270)) (leaf 0x1f23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(prev h 5 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 21 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(prev h 13 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(prev h 27 7 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 24 6 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 16 6 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 31 6 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xe21bc35867) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xc0d7a2f2)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x2023f478881)) (.fork (leaf 0x1a224446889) (leaf 0x14b866))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x12d8aa)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1da3945686d)) (.fork (leaf 0xee1cc2b837) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xdd5b324a)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xf61cc35863)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x10fe18268)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ee39c71867)) (.fork (leaf 0xf61cc29833) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x122814)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x13a2340e80d)) (.fork (leaf 0x1b22644b889) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x1035ff3fc)) (leaf 0x1de37c688cf)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x18628c41803) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xe75c738c)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ea3cc728e3)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x11b62f26e)) (leaf 0x1ee37c6b8c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(prev h 4 6 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 12 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 27 3 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(prev h 23 6 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 30 5 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1da39471865)) (.fork (leaf 0x1021c437851) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xc7d8830e)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x79072)) (.fork (leaf 0x1aa2d44c895) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xfe5f525e)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1ee3cc71873)) (.fork (leaf 0x10a17b) (leaf 0x148689510))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xe2dbe24e)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x17a2ec568ab)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x114e2226a)) (leaf 0x1ea35469895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f23a4738c9)) (.fork (leaf 0xfa1d439835) (leaf 0x1418d2))) (.fork (.fork (leaf 0xd613425843) (leaf 0x124818)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0xde1ac1782b)) (.fork (leaf 0x17627c4d88b) (leaf 0x153876))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x10a60d264)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x15a2744888d) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xeedd63aa)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0xb7d68236)) (leaf 0x1da2b4558a5)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x12363f272)) (leaf 0x3e86e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 22 3 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 28 6 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 25 6 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 17 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(inc h 2 2 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(inc h 32 7 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ba36c6689d)) (.fork (leaf 0xda1ac3284d) (leaf 0x128649276))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x11d88a)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x19e27c4780f) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xf4de2258)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xfe1dc39857) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xdc5b124a)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x20238440861)) (.fork (leaf 0x13e26c4b88f) (leaf 0x185703604))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x10e615266)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1de3a473867)) (.fork (leaf 0x1e61dc39853) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xcdd94242)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1322240c809)) (.fork (leaf 0x16e27c4b817) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x1025fd3f8)) (leaf 0x1a233c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f23d4798d5)) (.fork (leaf 0x14622c41803) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xe214427849) (leaf 0xe65c5388)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ba36c6a8d3)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x13783e)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 19 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 26 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 23 4 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1e6394718c3)) (.fork (leaf 0xfe1bc3382f) (leaf 0x13065927a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xc658523e)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x6a054)) (.fork (leaf 0x1aa2744a893) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xfc5f13e0)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x146685508))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xe0dba372)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1da394568a5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x2bf))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x113e2026a)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1d239c728a9)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xd216424809) (leaf 0xd55a3246)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x14227c1081f)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x152874))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x10960b264)) (leaf 0x1be33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1488e0))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xecdd2254)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0xb5d64234)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xf61b43582b) (leaf 0x12163b272)) (leaf 0x1be3746d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 6 3 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 21 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 13 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 28 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 10 5 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 25 4 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 1 5 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 53 [54, 61, 21] (by decide)),(inc h 32 3 (by decide))⟩,(up h 109 [110, 111, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1be36c6789f)) (.fork (leaf 0xfe1bc35867) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xc2d7e23c)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x85)) (.fork (leaf 0x1a625449883) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xf8dea25a)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e23bc678af)) (.fork (leaf 0x1ee1dc33857) (leaf 0x144681286))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xdedb624c)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x2023fc4087f)) (.fork (leaf 0x14227c4e899) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xde1a433827) (leaf 0x110e1a432)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1e61cc31853) (leaf 0x140850))) (.fork (.fork (leaf 0xa212423809) (leaf 0xd1d9c244)) (leaf 0x1722dc59897))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x13a2540e815)) (.fork (leaf 0x1b22e44c889) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xce19431843) (leaf 0x105603262)) (leaf 0x1de3446784f)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x15226444809) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1298a2)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xb1d5c2b6)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x1388c0)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 5 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 20 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(inc h 13 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(prev h 27 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 9 5 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 24 3 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(prev h 0 4 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ea3a472865)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xca13424845) (leaf 0xc9d8c240)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x640a813024043084)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x168eca592))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xff5f73ec)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1e638c59873)) (.fork (leaf 0x1021fc3d85f) (leaf 0x14968b514))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xe3dc024e)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x17e2ec5b8b3)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x13683c)) (leaf 0x1b235462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1e23a4728a9)) (.fork (leaf 0xf21d432835) (leaf 0x13e675282))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xd8daa248)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x20230440841)) (.fork (leaf 0x1b62ec4d893) (leaf 0x154878))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x133836)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x2023e47b8d9)) (.fork (leaf 0x19a2b44680d) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xf0dda256)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0xb9d6c236)) (leaf 0x17a2c45688d)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x125643274)) (leaf 0x3e86f0dc1b63486505a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 7 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 22 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(inc h 14 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 11 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 18 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 2 6 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 33 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xe21b43584d) (leaf 0x13b846))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xbdd742e6)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x19e2bc4788b) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xf3de0258)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1e23b4728ad)) (.fork (leaf 0xf21dc33857) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xdbdb024a)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1a233c2884f)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xda19422825) (leaf 0x10de14266)) (leaf 0x1c2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xf61dc39833) (leaf 0x13f84e))) (.fork (.fork (leaf 0xce12423843) (leaf 0x121892)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x18620c21803)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x101dfc260)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x2022043c861) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xe5dc4250)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1ba36c668cb)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x11862926c)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(prev h 3 7 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 19 3 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 26 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 23 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 29 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ce394718a3)) (.fork (leaf 0xde1ac2782f) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x11f80e)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x5d03a)) (.fork (leaf 0x1aa2644a893) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xfbdf025c)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x2023c4768e9)) (.fork (leaf 0xfa1ec3986b) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xe05b9370)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1101a1) (leaf 0x2bb))) (.fork (.fork (leaf 0xee1bc33847) (leaf 0x1358ba)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xb214424809) (leaf 0xd45a1246)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1762744d88b) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xe619431843) (leaf 0x1328b4)) (leaf 0x1de37c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f23dc798b7)) (.fork (leaf 0x19623c45883) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x12a824)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xb4d62234)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xde1b43582b) (leaf 0x139842)) (leaf 0x3b03e0700d91ac3204c058))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 21 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 13 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 10 3 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 103 [99, 111, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 1 3 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 53 [54, 55, 21] (by decide)),(pinD h 32 0 (by decide))⟩,(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1be36c6b89f)) (.fork (leaf 0xe21bc3582f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x10413f) (leaf 0x11e80c)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x2023c460881)) (.fork (leaf 0x1a22c448889) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xf7de825a)) (leaf 0x1ce33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1da3345686d)) (.fork (leaf 0xfe1dc2b837) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x12681c)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x2023e440879)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1578fe))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x110619430)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ce38c53867)) (.fork (leaf 0x1e61ec39833) (leaf 0x13866927e))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xd0d9a244)) (leaf 0x16a2944a835))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1722644a889) (leaf 0x1508f0))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x131832)) (leaf 0x1be3446784f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ea3cc72875)) (.fork (leaf 0x15224444809) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xe214426849) (leaf 0xe7dc838e)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0xb0d5a2b2)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x11c63126e)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(pinD h 5 0 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 20 4 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 27 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 9 3 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 15 7 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(prev h 0 2 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 30 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ca38c62865)) (.fork (leaf 0x1021c434851) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xca12422843) (leaf 0x120810)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x610a212422843084)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x104159) (leaf 0xfedf63ea)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1021f43d83d) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xe35bf24e)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1722dc5a8b3)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x11562326a)) (leaf 0x1ea3746c8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1d239c64869)) (.fork (leaf 0x1ea1d439865) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xd7da8248)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xea1cc1a833)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x10ae0e264)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1498e2))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x12b8a6)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0xb8d6a236)) (leaf 0x17a2c4568a5)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x13a8c4)) (leaf 0x3e86f0dc1b63484d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(prev h 22 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 28 7 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 11 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 25 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 2 4 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 33 1 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ba3546689d)) (.fork (leaf 0xfa1b43584d) (leaf 0x12964b276))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xbfd782ee)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x2023fc78881)) (.fork (leaf 0x14224447889) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xf5de4258)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1da394668ad)) (.fork (leaf 0xee1cc33857) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xda14426845) (leaf 0xdcdb224a)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xda1ac32863)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1568fc))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x134838)) (leaf 0x1e234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1d239c53867)) (.fork (leaf 0xf61cc31833) (leaf 0x13766727e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xced96242)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x19222424809)) (.fork (leaf 0x1422644b889) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x102dfe3fa)) (leaf 0x1a233c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x14624c41803) (leaf 0x14d693524))) (.fork (.fork (leaf 0xc214427811) (leaf 0xe6dc638a)) (leaf 0x17e2ec5b83f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1be36c6b8d3)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x11a62d26e)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(prev h 4 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 19 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 12 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 8 6 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(prev h 23 5 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 15 5 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 30 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1e639c718c3)) (.fork (leaf 0x108a0f) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xa611421803) (leaf 0xc758723e)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x73066)) (.fork (leaf 0x1aa25449815) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x12f82e)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x10317b) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x12789e)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x1de39c578a7)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x11462126a)) (leaf 0x1e636c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1e23a4738c9)) (.fork (leaf 0xf21d439835) (leaf 0x13be704de))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xd5da4346)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0xde19c17827)) (.fork (leaf 0x17627c4d893) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x109e0c264)) (leaf 0x1be33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x15a2744688b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0xeddd4254)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0xb6d66234)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0xf61bc3584b) (leaf 0x12263d272)) (leaf 0x1be36c6989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 6 5 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 28 5 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 10 6 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 25 5 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 1 7 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 53 [55, 61, 37] (by decide)),(inc h 32 5 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1be33c4f85f)) (.fork (leaf 0xde1ac3382f) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xc357f2fc)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x87)) (.fork (leaf 0x16625c49883) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x12e82c)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1de39c678af)) (.fork (leaf 0x1021e434859) (leaf 0x144e82502))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xdf5b736c)) (leaf 0x17e2f45d89b))) (.fork (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1de33c5788f)) (.fork (leaf 0x14227c4c821) (leaf 0x2b3))) (.fork (.fork (leaf 0xee1a433847) (leaf 0x11161b434)) (leaf 0x1e636c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xd212423809) (leaf 0xd259d338)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0xbe15c0f817)) (.fork (leaf 0x17627c4e89b) (leaf 0x151872))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x105e04406)) (leaf 0x19e32c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1922a444809) (leaf 0x1478de))) (.fork (.fork (leaf 0xe214426811) (leaf 0xe9dcc252)) (leaf 0x2023045f8bd))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xb2d5e2ba)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x11e635270)) (leaf 0x1c23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(prev h 5 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(prev h 13 4 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 30] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(prev h 27 6 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 9 6 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 24 4 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 16 4 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(prev h 0 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 31 4 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1e61ec3a873) (leaf 0x13466127c))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xcad8e240)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16e2644b893) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xffdf83ee)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1021fc3785f) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xe45c124e)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1ba354668c5)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x116e2626c)) (leaf 0x1ea3746a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1f23a472869)) (.fork (leaf 0x1ea1d432835) (leaf 0x13f677282))) (.fork (.fork (leaf 0xa213425845) (leaf 0xd9dac248)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xbe15c27847)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x10ce12266)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x2023e47a8e9)) (.fork (leaf 0x15e27c4888f) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xf1ddc256)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0xbbd702de)) (leaf 0x17a2b45288d)) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x125e44274)) (leaf 0x1c23746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 22 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 14 7 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 29 3 (by decide))⟩,(up h 106 [110, 98, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 26 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 18 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(prev h 3 3 (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 33 5 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xe21b435865) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x17a1f41e835) (leaf 0xbd5732e4)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x110a1f)) (.fork (leaf 0x19e27c4788b) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x12c8a8)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1e23b4728cd)) (.fork (leaf 0xf21dc39837) (leaf 0x1428d4))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xdb5af24a)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xda1ac2684b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x10d613424)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xf61dc39853) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xae12423843) (leaf 0x121812)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x14620c11803)) (.fork (leaf 0x1ae27c4b893) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x1308b0)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x2022043e841) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1288a0)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1a233c668cb)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x117e2826c)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 62, 94] (by decide)),(prev h 3 6 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(prev h 26 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 29 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ce394718c3)) (.fork (leaf 0xfe1bc3582f) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1021041e821) (leaf 0xc4d82302)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x5702e)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14c868))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xfb5ef3dc)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1de33c5786f)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xe05b924c)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x3403805089e13826048020) (leaf 0x2b9))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x13583a)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xd212422809) (leaf 0x123896)) (leaf 0x17e2dc59897))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1b62744d893) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x107607262)) (leaf 0x19e32c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f23dc798e7)) (.fork (leaf 0x15623c45883) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xeb5cf252)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0xb4561234)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0xf61bc3686b) (leaf 0x11fe38270)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(prev h 5 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 21 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 13 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(low h 80 [79, 78, 76, 72, 112, 16] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 24 7 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 16 7 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 1 2 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 53 [54, 55, 61] (by decide)),(inc h 31 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xe21bc3584f) (leaf 0x13c848))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0xc157b2f4)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x2023e478881)) (.fork (leaf 0x1a228448889) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xf75e725a)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xfe1dc33857) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xdd5b3364)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x2023c440871)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15787e))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x110619268)) (leaf 0x1b635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ce38c63867)) (.fork (leaf 0x1e61ec39853) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x122894)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1422644a889) (leaf 0x150870))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x103e003fe)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x13224444809) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xc214426849) (leaf 0xe7dc8250)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ee3cc738e3)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x11be3026e)) (leaf 0x1be35c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(prev h 4 7 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 20 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(prev h 12 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 27 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 23 7 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 30 6 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ea39471865)) (.fork (leaf 0x1021c436851) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xc8589310)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x2102202402803004)) (.fork (leaf 0x1aa2644a815) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xfedf625e)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1021f43d85d) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xe2dbe37a)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x17e2ec578ab)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x114e22442)) (leaf 0x1ba3646a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1f23a473869)) (.fork (leaf 0xea1cc32835) (leaf 0x13d673282))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x124898)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1622bc1882f)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1538f6))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x10a60d418)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x19a2b44888d) (leaf 0x149862))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x12b826)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0xb8569236)) (leaf 0x1da2f4568ab)) (.fork (.fork (leaf 0xf61ac2582b) (leaf 0x13a844)) (leaf 0x3e86f0dc1b63284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 6 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [76, 106, 10] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(inc h 22 4 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 28 6 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 25 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 2 3 (by decide))⟩,(up h 86 [85, 94, 118] (by decide))⟩,⟨⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 33 0 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1da1b435865) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xbf57723a)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x19e2bc4780f) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0xf55e3258)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1fa3b4728ad)) (.fork (leaf 0xfe1dc39837) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xba14426845) (leaf 0xdc5b1360)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xd219c32863)) (.fork (leaf 0x13e25c4781f) (leaf 0x15687c))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x10e615428)) (leaf 0x1c234467851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xf61cc31853) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xce595242)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x15222414809)) (.fork (leaf 0x13225c4a889) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x102dfe260)) (leaf 0x1be344678c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1f23d4798b5)) (.fork (leaf 0x18622c41803) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xe6dc6250)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x1378be)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 4 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(inc h 19 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 26 7 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 23 5 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1e6394718a3)) (.fork (leaf 0xde19c2782f) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x9611421803) (leaf 0xc6d8623e)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x72064)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xfcdf225c)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03806c0900a) (leaf 0x1ee3d479873)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x144858))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x12781e)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x17e2dc578a7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x63e))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x113e2043e)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1d239c72869)) (.fork (leaf 0xf21d439865) (leaf 0x13be70280))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xd5da4246)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0xea1941a825)) (.fork (leaf 0x1762744d81b) (leaf 0x1528f4))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x10960b414)) (leaf 0x1de37c6784f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x15a2444688b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xed5d3254)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0xb6565234)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x121e3c272)) (leaf 0x1ba36c6589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 6 4 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 21 7 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 9, 5, 29, 45, 77] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(finish h)⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(prev h 28 4 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 10 6 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 25 4 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 17 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(inc h 1 6 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 32 4 (by decide))⟩,(up h 109 [110, 101, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1be35c6789f)) (.fork (leaf 0xde1ac3384f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xc357f23c)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x7)) (.fork (leaf 0x13625c49883) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xf95eb25a)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1021e43a859) (leaf 0x144e82286))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xdf5b724c)) (leaf 0x17e2f45d8ab))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1da3345688d)) (.fork (leaf 0x14227c4e821) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x11161b268)) (leaf 0x1b6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1e61cc29833) (leaf 0x1408d0))) (.fork (.fork (leaf 0xb212423809) (leaf 0xd1d9c336)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x7e0dc0f817)) (.fork (leaf 0x13e2744d88b) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xce19431823) (leaf 0x105e04262)) (leaf 0x1a233c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1f23d4728d5)) (.fork (leaf 0x19226444809) (leaf 0x14785e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xe95cb252)) (leaf 0x17e2dc5783f))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0xb255d2b8)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x11de34270)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 5 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 20 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 13 4 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 27 6 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 9 5 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 24 4 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 16 3 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(prev h 0 5 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 31 3 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xf61d439853) (leaf 0x133e604be))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xca58d240)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x10f195) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xffdf825e)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1e634c59873)) (.fork (leaf 0x1021fc3d83f) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xe3dc037e)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1ee3cc5b8b3)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1368bc)) (leaf 0x1ea3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1e23a472869)) (.fork (leaf 0xfa1d432835) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xd95ab248)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xda19426845)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1548f8))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x10c611266)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x2023e47b8b9)) (.fork (leaf 0x19e2444788b) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xf15db256)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0xba56d236)) (leaf 0x1da2f4588ad)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x125643484)) (leaf 0x3e86f0dc1b63486509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 7 4 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 22 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 14 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 11 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 26 3 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 18 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 2 7 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 33 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfa1b435865) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x11d80a)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xf45e1258)) (leaf 0x19231c61847)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e23b4668ad)) (.fork (leaf 0xfe1dc39867) (leaf 0x14167b284))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xdbdb035e)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xee1cc2b853)) (.fork (leaf 0x14227c4d897) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x10de14426)) (leaf 0x1e2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1e61ec3b873) (leaf 0x13666527e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xcd593242)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x12222408809)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1025fd260)) (leaf 0x1a233c658c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x12622c41803) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xc214427849) (leaf 0xe65c5250)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1be36c678cb)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x118e2a26c)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(inc h 19 4 (by decide))⟩,(up h 99 [100, 97, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(prev h 26 6 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 23 4 (by decide))⟩,(up h 103 [104, 101, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 29 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ce39471863)) (.fork (leaf 0xfe1bc3384f) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x11f88e)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x6604c)) (.fork (leaf 0x16a2744a893) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xfbdf03de)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x2023c4768d1)) (.fork (leaf 0xfe1ec3986b) (leaf 0x146685286))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xe0dba24c)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1be36c4f89b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x2bd))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x11361f26a)) (leaf 0x1e636c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1d239c728c9)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xd214424809) (leaf 0xd4da2246)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1422741081d)) (.fork (leaf 0x1b62744d88b) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xe619431823) (leaf 0x108e0a264)) (leaf 0x1be33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1962ac45883) (leaf 0x148860))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x12a8a4)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0xb5563234)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xf61b43584b) (leaf 0x1398c2)) (leaf 0x1101d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 21 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 13 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 28 3 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 10 4 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 25 3 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 1 4 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 53 [54, 61, 37] (by decide)),(pinD h 32 1 (by decide))⟩,(bitC h 43 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xe21bc3382f) (leaf 0x12be50278))) (.fork (.fork (leaf 0x10813f) (leaf 0x11e88c)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x5)) (.fork (leaf 0x12e25449883) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xf85e925a)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e23bc738cf)) (.fork (leaf 0xee19c2b837) (leaf 0x1438d6))) (.fork (.fork (leaf 0xda17426845) (leaf 0x12689c)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x2023f44087d)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x110e1a268)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xe618c29833) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xd159b244)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x7a0d40e815)) (.fork (leaf 0x1b22644a889) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1318b2)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x19224444809) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x129822)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0xb155b2b4)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xe21a432849) (leaf 0x138840)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(pinD h 5 1 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 20 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 27 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 9 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(prev h 0 3 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ca38c52865)) (.fork (leaf 0x1021c434831) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xca13422843) (leaf 0x120890)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x2402803004003004)) (.fork (leaf 0x1aa2744a815) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xff5f725e)) (leaf 0x1b633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1e638c69873)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14968b288))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xe35bf37c)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x17a2ec5a8b3)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x115623444)) (leaf 0x1ba3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1d239c54869)) (.fork (leaf 0x1ea1d439835) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xd85a9248)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1722dc1c837)) (.fork (leaf 0x1b627c4d81b) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x10ae0e41a)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ee39c5b877)) (.fork (leaf 0x15a2744680d) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xf05d9256)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0xb956b236)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x124e42274)) (leaf 0x3786e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 22 5 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(prev h 14 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 28 7 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 11 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 25 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 18 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 2 5 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 33 3 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ba3546685d)) (.fork (leaf 0x1da1b43584d) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xc05792f0)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x2023fc60881)) (.fork (leaf 0x16224447889) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x12d82a)) (leaf 0x19e31c61847)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1da3946686d)) (.fork (leaf 0xee1cc33837) (leaf 0x14267d284))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xdcdb2362)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xea1cc32863)) (.fork (leaf 0x1be27c4b81f) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1348b8)) (leaf 0x1e234467851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1de39c71867)) (.fork (leaf 0x1e61ec39863) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xcf597242)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0xba1340e80d)) (.fork (leaf 0x1722644b889) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x1035ff260)) (leaf 0x1a233c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x18624c41803) (leaf 0x14685c))) (.fork (.fork (leaf 0xe214427811) (leaf 0xe75c7250)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1d239c728e3)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x11ae2e26e)) (leaf 0x1be3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 4 5 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 99 [97, 103, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(prev h 12 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 8 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 23 6 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 30 4 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1e639c718a3)) (.fork (leaf 0x1021c437869) (leaf 0x13e84c))) (.fork (.fork (leaf 0xc611421803) (leaf 0xc758730c)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x7506a)) (.fork (leaf 0x1aa2744c895) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x12f8ae)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ea3cc59873)) (.fork (leaf 0x104a07) (leaf 0x148689288))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xe25bd24e)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1622bc568ab)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x114621440)) (leaf 0x1e636c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1e23a473869)) (.fork (leaf 0xfa1d439865) (leaf 0x141852))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xd65a5348)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0xee19c1b827)) (.fork (leaf 0x1b627c4d893) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x109e0c416)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x19a2b44688b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xee5d53a8)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x11b806)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xf61bc3582b) (leaf 0x122e3e272)) (leaf 0x3e86f0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 28 5 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 10 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 25 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(prev h 17 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 53 [55, 61, 21] (by decide)),(inc h 32 6 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2023846f8dd)) (.fork (leaf 0x1de1bc35867) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xc3d802fe)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x4e01c)) (.fork (leaf 0x1a625c49883) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xfadee25c)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1de39c6786f)) (.fork (leaf 0x1021e434839) (leaf 0x145683286))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xdfdb824c)) (leaf 0x17a2ec5989b))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1ba3544e895)) (.fork (leaf 0x14227c48821) (leaf 0x2b5))) (.fork (.fork (leaf 0xd219c23827) (leaf 0x111e1c268)) (leaf 0x1b635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xa212422809) (leaf 0xd2d9e33a)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x13e25c0f817)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1518f2))) (.fork (.fork (leaf 0xd619431843) (leaf 0x106605262)) (leaf 0x1de37c678cb)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x11e23445883) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xea5cd252)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xb355f2bc)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x11ee36270)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 21 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 13 5 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(inc h 27 7 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 9 7 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 24 5 (by decide))⟩,(up h 103 [101, 111, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 16 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 0 7 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 31 5 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xea1cc31853) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xcb58f240)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x11620c05803)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14e86c))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x1005f93f0)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1021fc3783f) (leaf 0x14585a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xe45c1380)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x1ea3946a8c5)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x11762726c)) (leaf 0x1ba35462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1d239464869)) (.fork (leaf 0xf21dc39867) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x12581a)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xde19c27847)) (.fork (leaf 0x1422744d895) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x10ce12422)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x2023e47a8d9)) (.fork (leaf 0x19e2bc4888f) (leaf 0x14a864))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xf25dd256)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xbc5712e0)) (leaf 0x1da2f4568a5)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x126645274)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 22 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 14 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 29 4 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(prev h 26 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 18 7 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 3 4 (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 33 6 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3cc45234f339e6628ea793cf3314713cf65158f3d1e4e28727b4cf3d14313d9e48c85389ecb245c11e4f6384761bfc4954f618fe2271c3fa4f5f9242022c19f80dc9ebb09b41ff4f5b8f4e3d6640987ee9eaf248c30d899d0c313d562e086189ea7187c2d7860a9ea324ac37b886710813d3e781852b0f3e148a7a6c0e112413d2e6028715180d3d265f28f0717cd3d1e0ba89229e8b248406e8dd901c53c8e3ce89289bc7249c1528de305593c765288a531e3f14dc4944f2d95ae3c1456c4f2995e62bd4792c5cd124604cc2e7892c9e432c047868b029e5f15ac4924f4195862b0454a8967152d3cee55580d515593d0e7a18abd15562ab479a8f431e723cac55e8f3b14d629ec5468f431e563cdc55e8f3b157e2a8c5528a95152e2a2453c8f4114d13cd653f896515013cee5568aab14c2257c5314f439e863cec7958a7d1e7229bc79a8a5f1e62293c7978f211e4a3ca47968f1f1e3a36a46d389de9e3b3c744f64f1f9e3e27ea796cf2d14093ca67948a129e4b3c945114f219e4228ca797cf2f14813cee7958f391e6e3cc47998a91152629fc5408a7b14d629b45308a6314b6292451d8f3b1e4e3c8c50d8a1d142e282c7458a089e7728ac5128a2701b23cea7a1cf2b1e723cdc5538aa9152a2a5c79f8a8d14f629b47a0ca5914a225645294f3f952e2a5453f896315013cf679e8a071e02282279ecf2314153cee2c489209e5729c47858a729e733cdc79a8a5c9e6f3cdc79c8f2b1e4e3c8c5168a2f144e286c50e8a1714163a245044f399e6628f279bcf3114953cd679a8f331e5e28fa79acf3114993cce51a8f09146d3cc65218f0314893cbe7908f2b14613c867928f2114413c967948f2514213ca67968f2914053cb67968f2f1b4e36944ee4f2f9e3a27aa796cf1f13f13cae7908f27143d3c867928f21141d3c967948f2514013ca67948f2b1b4a368c4ed4f2b9e3a27a2794cf1f13ed3c9e7908f2314193c867928f2113fd3c967928f271b4636844ec4f279e3a279a792cf1f13e93c8e79089fd1e463c946cf8d9d13a93c9678e89e29e473c7c4f84f219e423c8c6d08d9f13ad3c8e78e89e49e4327cc78fc91b13dd3c7648b89e09e3700244cc800a9e3300244cb800a9e2f00244ca800a9e2b00244c9800a9e2700244c4800a9e2300244bc800a9e1f00144a680069e1b00144a580069e1700144a480069e1300144a380069e0f00044a280029e0b00044a180029e0700044a080029e03000449f80029dff247448c89389dfb246c48b89369df7246448e89349df3245c48d89329def002c48a80089deb002c48980089de7002c48880089de3002c48780089ddf002c48680089ddb24240054eeb920e002a774c8ff00153b9e47e800a9dcb23ec0054ee391f2002a770c8a700153b7e452800a9dbb207c0054edb8e4a001a76cc723000d3b5e39080069dab1c7c0034ed38e3a001a768c71b000d3b3e38c80069d9b1c5c0034ecb8dca000a764c6e300053b1e37080029d8b1b740054ec38bb6001a760c5d9000d3afe2eb80069d7b17540034ebb8ba6001a75cc5d1000d3ade2ac80069d6b155c0034eb38aaa001a758c553000d3abe2a880069d5b153c0034eab8a9a001a754c54b000d3a9e29080029d4b147c0014ea38a3a000a750c51b00053a7e28c80029d3b145c0014e9b8a2a001a74cc513000d3a5e28880069d2b143c0034e938a1a001a748c4e700053a3e27280029d1b138c0014e8b89c2000a744c4df00053a1e00384dd00093a1600384db00093a0e00384d900093a0600384d7000939fe00384d5000939f600384d3000939ee00184d1000139e600184cf000139de00184cd000139d600184cb000139ce00184c9000139c600184c7000139be00484c5001539b600484c3001539ae25f80089cd312f40044e6789760022732c4b90011398e25a80089cc312cc0044e5f8942002272ec49f0011396e24e80089cb3126c0044e57886e002272ac4350011394e21980089ca310c40044e4f885e0022726c3510011392e1a780089c930d340044e4786960022722c3490011390e13480049c83099c0024e3f84ca001271ec263000938ee13080049c73097c0024e3784ba001271ac25b000938ce12c80049c63095c0024e2f845e0002716c22d000138ae11580009c5308a40004e27844a0022712c2230011388e11080089c43087c0044e1f843a002270ec21b0011386e10c80089c33051c0024e17828a001270ac1430009384e0a080049c2304fc0024e0f827a0012706c13b0009382e09c80049c1304dc0024e07826a0012702c1150001380e08980009c0304440004dff813e00126fec09d000937ee04d80049bf302640024df7812e00126fac095000937ce04980049be302440024def811e00126f6c06f000137ae03680009bd301a40024de780ce00126f2c0650009378e03180049bc301840024ddf80be00126eec05d0009376e02d80049bb301640024dd780ae00126eac0350001374e01980009ba300c40004dcf805e00026e6c02d0001372e01580009b9300a40004dc7804e00026e2c0250001370e0028023000d37060028021000d36fe002801f000d36f6002801d000d36ee002801b000d36e60028019000d36de0008017000536d60008015000536ce0008013000536c60008011000536be000800f000536b6000800d0005) (ReplayFast.packedGroup 6 0x35a2838d07112613db66c58f191b1943fe6c98f1b1b293dd67b98a8f1eea43cc79c8a6a9ee73dcc87f8f1d1ed943fe8798a689e3b294478e891f00f6294a87ecb0f124a17a45884f4b980e3d2c4968255180943ee03c89291006247a87ccfdb1df61ccc3f750f792560d547e450f5971a07ec5c750f394c240cc53150f198a6319c6348c5918b631344c28c44a1df172c3638fdc9c13248c0ba8e0902f143b649384f510124042875ceff21d33c2c77e50e7849a09dc11850b792621e7485b50e58dea1d0a871cd2307b23492870c55b09da13a286fc2df0f06249a74dcd230796349275cc9230c2a3ae474d8efea1bb24a486c89cb0f95436e4958841137e210a86cc7c312513ae649190891d72185286bc2e105ae3bf286ac9230dae171484450d3995632b43f08928a1a324c445e89cb1185433e6f78df1039543366ff8df903953d76497841b1eb9432e23a90c9a17a24aa863c4631261431618c8e35063d430e12983aea18317a449250bf8d4a249285ec8d508ee24c2856c92703c2078c0f38efd05a642b449d50bb8322064c77c50b5924e0ab46f1892b072a0e3472090b4a173010406550b791a2208446250b59c263bf2859c8d1125542c67198efca15f1014206893aa15b249c20282d5055942ae2858055124542a61e083c31df9429e1bb83751df1429649486fb0ffe1e74468909ea14724a43e489bf0f953aae49085951d56164a850cf9b054d427e3e28928a13b20f4495509b83ca3bf284cc2010d45425e44e9088a12b348c4358d24a1273ea418d90918fbe1f8c77f508f8396255c0e7508d881624ba845c27b07f542263088922a10f248404480a901c54216496824b0782420e1dc896d076542064088817127941fe125832b063541f63d785790fdd407e2948580a0f318dc31d893c9fb71ebc7ed507b924a179432886a2a00300e401d900120f6249a800c039123e400483c89211bbe37146e38f4d203e039a800c9210076249c01c891f1bbe37146e38f012002416407389250d9a1ae449288090ad20d0c35390770fe541ee48f88090abe206439587f2a0f324942b486b90bc21b4c35250778c92191c83ac72f1df541ce3d6872f0fe141c66b48d6b11b224a2837c68d0d0e24f282ec41b20b941b649286c90c961a9a835c6b90d4541a6348893ca0cf24b4384902310da21c449e5065968e2d6a831cb8d03d22e3a830c5df1f7d417e40c87faa0bb094c15d504f925a1724827505b8dde1f2a82cc0e51241415e49285e10d5541563e68928a0a724bc1b4841d2085400e4729002a0a3248c7fe896d1f79413e49688ef1f6e413642d89c110bd412e20a893aa0931794823c5ad0b4d411649783f5131a0fe2821c3f5125d41066a98f151aa940b6404902ca07f1cac3fb503d9a46349443a88771dfd40ee0738920a0731b5c36d8f4ca06f23944758ff2a06b24844ad80e0a06702342a489209d3f31f46494ff999ce3c4c674500b9aea402a800c923203e00ec4938039123e377c01e8dc51b8e3c048008925101215a439586b91ec23fe474f892101c2084435386471df61e6c494503186d21172817c7091dfd40b63958ff8a01f403c6bf500ba01e35f280fd01f0076249c01c900b123d40ae4328863127940a647488e31279409e233897508b9409637d8928a027404c4935023925a21644e9885ca04316c477f501f92ba2482802c8f5200940762f086c50c42186280dc923084a3ef280cc6210c4a24f280acf152029405e69183c51a49405620183bd082210e2809c74d0eba1cf2808c9270e76270c39c500f9af23c5c6bd500d8e5e1eb437486e6a01720243958ff8a013194c3288efaa00f3edc45e50058b9619ba772c9270efe221c39e4ffb9ff619bc772900391d624f2800cfcf12493ffe3958fe29ffb05fc4914ffb8cf226ec3384ff98abe3fde40c87f29feb18444d786129fe71df43bf893c9fe31c3442b4fef8e2a24b27f3c931032a3f9a76dcedb1dfd3fb67f189309f9f247c35c8fce9fd7223444a8fcd12553fa637d88d110793eae7d589289fcf11cc2324fe5876a26041db4fe38f4e204c3fc4fe18be617ec7ab4fdf8d9e1a927eec64b11de19ba7edc7ad1df53f6632589309faf3c5c2514fd5823e16dc4954fd388c224c27e8c6ef0e753f3e48f88090ad216027e6c35507f53f2e137826b1df13f26495838d072a384c1e08efc9f8f248c098841d1e8d3e9e1398fa69f8b13cc311860c9f8704c41d74fc191ae22fa7dfc9230b8e18427dec17912453eee78d889b11d2242a7dcc77313821dda7dbc82d105e3bea7dac7810ef63bfa7d9c8ed12613ec649384f30f021cfa7d7c35708d13ea63eb8fa89f5b20043fe893c9f573b4c3e48fa98fb23bfa7d3c2711df13e962e3882f0b4d3e8e491861b135a18527d0c0e901d63bf27cfc45d1f3b0b941718ef89da724a43e28ed30f913d663c98f589f370af41618efc9f33366c6d54f499e922fc27cbcf4917dd3e567a48bec9f273d245f54f919e922fa2790cf2116193e3e7908b0a9f1b3c845844f8b9e422c1a7c4cf2116093ca67948afe9f0f3ca457e4f859e522bea7c1cf2915f13e067948af69e5b3cb45714f7f9e5a2b827becf2d15bd3dee7968adc9ef33cb456d4f779e862b4a7bacf2b14f53dce7958a789ee33cac53b4f6f9e5629d27b6cf3714b13cc67988a489ed7)) (q (ReplayFast.packedGroup 6 0x3da4884526189ee458448f525f86de24b41b18827125549766a491311a95496e6688ccf100a24a292cc81d06862482858cf07124e0ab46f190b104614446239847d22213e7e498848d1f3d495e49884911f3d495678281490256045a89fccab195a434c89f52539e0e1ccc38686e6a4a33c0c2928522a49f3c0c2968522a49b3c0c03b8070a49724943679136a49324b4246912ea1cf3c1c87352479e06028c0438070a48b44dc4925097809e248c28590969e333c6410184b6a1c33c0487050b392523d8c11b90b30f8d411e7829046a4873c1c11b83590461407e48f8561203d41868308922a01b3c1c8064f1b9e36242a920c2751eb548fe7bb8212a47b24c44698829117d3e967828fa4a2334464497523b863e260419052398af2190c7a752378646257418e52358fe2269c3fc5035a06a416280ed01d124548ce3528924a4633c2c050522f8c2a248a916c61b124548ae2328930a4531174498522788ce24c2912c3af1259488e78886dea443185c491521f8c32248a90ecf070dcd486e78a88a8a43320fc495521790b224b290acf171201484e7878726a423215c496520f90be24b2906cf19096d482e066891ea413160448f52078b06247a902c6a71249480e3518924a4031f2c49451ff8f8e24a27ddc8171f7547f67838230a3f71f2449451f98e86249a8fbc741124d47d61c6892aa3e73c1408b4f139e260d4a8f8cf0d0bb947be7818070a3db031c48f51eb81a2247a8f4c0c9123d479e065891ea3cb033c48f51e3854a249a8f0cf01006d477e0bd8922a3bb0a8c49351db872a24aa8ecc38b1255475e1c8892aa3ab0e3c49551d3872624aa8e8c3b11259473e1dc892ca39b0edc49651cb876a24b28e4c1771245471e784806aa38b0ff449751c387ee24ba8e0c3fb125d46fe1fc892ea37b3c142d351bb9e22089a8dcc2ad124d46de1558926a36b0a9c49351b387fe24ba8d8c841125546be421892aa35b1ce449351ab908a24aa8d4c73b124d469e78c8904a34b1cfc49351a3918624c28d0cf1b1215467e45e8930a33b1aa4492519b907624aa8ccc8c51261465e4608930a32b22fc498519381be24828c8c0dd1241463e22f8930a31b165c490518b9e06148a8c4c5931241461e3558924a307165449051858d4a249279ac6a11249443678d84c09e630f1c1e6893aa17b24ac44690bd2139458602184f9124d3df67be916115962b345618ac11e823cc48b08acb1e822b045618acd0b362ab45588a9b221a29fc7978a809e63247c078892115562ac454d910d14fe15dc5405161a2c23cc45568aab1e6a3cc4555918522c2460c8868a9d15063dbc8798f1d1ed63c9c8848f69142a254450b51859e622aac8b0891f152e2a6c8c1910c9e6b2a5454d8f352219460e53f80a7150146065dd86bd177145fe49286a313661a9a8bec9250d7241ea8bdc8030ad23d828bcc27704f23be28bbc93111de192c8685175925a125c4968131218545ce3f789c50fe944ce497913307f545c64908209009e03728b7cb410c4e2d0a7f4cfe9125545b61b08ef8a2d7038c49051699e021cb428284e89eab248c30f8f54a2cf188c77f51659bce3bf2884d10914513cc67988ab4a0e341c46b75163a0e235b28b0cf31156d3c7678e8a54a1e743cc53250ad83ca078c4938efd047242b4156515f8c26248a8aec73d124d456e0e6896b03a1456637d87cca2af31641628c5aa2ab2e343428b8ea2a732ac3ed8caca2a32e343458b8ea29f3ddc1a1859101bd453640490730fe21cc477d514b924e0a9471c82a6a2931cdc3f8514792461b3c27e861aa28b2f2c7bb8bc8a2872e6c5c68977171d450662c878318b544fe3ee893ca27b0aa4493513b923e03244b080c6a2731b3c35051378aea1a8289ac6b30d4544ce39b87eea263227c20f892ca25f094c1dc512d82620eda895c92722530ab44a782a8a24f380c7008f46a24b42ac2848920a247107488c50e59f6a439477f512182fa248a88fcf770d8e1b2449189210856014c7a3511d825a1b1c491511b919e232c49e511987fa260c1fa51179f5a1fd288ac92b04720f041c85113923e03444a780cca22323043cb8928a21f13bc39d4f77924a3ddc10886d312453dde36a89209e77151c2c95027a04e24c279fc9230b964222795cfd5211d3ce63ed89289e6f24ac1ae840907193d0e1d9892ca18710ac8614f739e0213a27bac317192d3cb63cf879b1df53ca64908f4d12ba039a790cc5905a2316a79ec7f313921fba885d10b1e7a3c847948f7f15e23cb47ba8f731e863cdc79c8f2b15a62b0456a8a7f1e7e3cec5408a7f15862b045288a53015e15fc48f4f3b94b229b479d8a8114fe2b0c5608a6114c6034c2c389209e7729ec5348a79151e2a8c79d8ab89ee73dcc5448f771e822a7a7bacf771e823dd45518abb1e862b5279ed0fd1635442e58e8b2a9e6743f458c4f7f9efe3ccc7988abb22163dd45524f3395a23cc455a8aab155a2b3c561896915813cc68858aa1153e3cfc886cf711509442e7b88f7315153dc67b8910b221a3cc479991091e79443678e8a56a21743cc5335109a21224845128509144d442651290ab144d441e5eb8f1117b144166098f0f1829440e610873718454406880892119ba0d0c66d510199b6207466e50cba19624ac69f88911a81432e69f908d1a8141c68388d6b2196) (q (ReplayFast.packedGroup 6 0x24f29b5cca3196d4da603991eea6cf32dc66353659c9e24ea7d8c88d1f614d8e9558cfb1f1e3df66848d1b1a553e3e9599101201e49ec7c7900b1ef94d861de893aa6bf1a0477f5357a6ae24b29aec5df0bc63bea9adcb6d17014bee97d892ea34b45744de91a4a6b314ac8c55357877a105c8e653559242206c49085470a0e46229a9c52723153afe84e8ebf23554d4637d934fa3523a5c8fc534d92521bec470909ea697249c27a888d23514d2648f880d09ea247c29a86bf24114d1e35c9336a19311f48645345925214c498a53439d323a5c90353418f1e1e2c49e533f9ec624a299ec78d1dfd4cee77d932b1ee54ce62d9888123354cde2f086aca66b1be48cd53339262124481352e59f6a1a349725331821e043449d532f9e6a26c4902532d9246227479f532b8bda17ac77d5329925624f4815888523614c9e49188990c4a48ba826d04d1259436e30085fd21b53b363b787731d9a3ae2992c5e70bca3bea991c4ef1ee54c861ad83591df14c7e09691f2a63b46d44bd91b6a63724a429588e126294c664488de2a62f1794823531592521bec96d53139046209477d53118de24872872d0e5124d4c3e35990c1230d4c363779252a5fb208c97e4de19bc237948f2530b9df242ec92a530990ce21a477f5307a18241aa982d25f06aa0da449588d323294c0e3789252a6033c7c48f52ff9eee481297ec6f324a54bee8e18971236545b61af916ca5f323bc49652f7a066150c18e52f584a247f2979c37306e23be2841d08312594bc601f92ef82964782976c56d23154bae4078928a5d31ffc49452e7905220ac77d52e59fe61a1c7da52e390524b86385921ca5bf20144944f639ec61bf449352dd9972327c6408c8aa5b724a43ff909ea5b324942f086b323394b5e49285ed0af63cd296ac409125e0d547ae52d3925a0efc24291cea5a3102413691c0a59f24b424b812f24494b366818d18a597340c68a4f1d99ee334c78e52c9995e3302938d27119414b1e6438ca0a58b321c64d52c398be31d2960d10318914afe61a8c48a20b30d4627526ba4d64412883d10722094af65c98ba8a5772e4c5d75265a4c62df2936cb6916f93e4e5b48b829ef33de45ad50fda1fa2ce27c8cb2116713e3687e8b32a4e72c845995277a4ea49dc6585275a4e249d464e5271a4e249cc6445271a4de49c463b526fa28a49bc6305145a20645146255103a20649ac7c68f9117f5440e8818c36a4d749ac7c9926d178149ae934926b175549a693392691729499e931926716fd498e931926516d5498e7bc926316b93de67c08f7916913e0687e8f81166943f67c490fd164544d6492814d22694ae66d78dad1e0201447e580369fd73fac49750eb85c21e243c882d721d5413e73b8e73209d4126782882b0ca2412295bc9030fcd4ad648185a4a0e30d1c0564f6d885a0542865c4af06693dc625782149eff3dfc7b850f39efe2ac487990cb15913e267bf8f891eda2aca820d04120e149e693c9070a4fb410493e52b3a4f249f2958cd211a614abe68f8d30a55b348469752ab9a3e34ba954ccfd1a1d4a9e67e8d0ca54b332c79352a3995232f2950cca719794a7e6548cbaa53b329c65d529b98fa325294ccc7f19294a5e63f8c92a52b3154635529398ae31aa948cc5518d94a3e62b8c6ca51b3dec6204f4b9e96310a7a4cbb51e914a2e5db8f48a5132e2c5cf528797122e7a942cb8b17414a0e5b18b74a217442c5a94f7195623e227bfcf7f1ee22a1a7bfca8315393e666c18f989efb36047cc4f879b06361a7c7cd811b0d4a069408b3c9e674a0459d510ba502442c59f4f8b9f162c92940d2811e663e3c7c38f7d1efe2bba940cf8b165149fe7c58b269f3336147cc500f9aee403a838cd6720e149f66b29070a2c7358c8b1527b9ac2458a820cd3d208149e669d9040a21334e488451019a6e44227b4cd351ed13c9e66c8f269ed7335c7b54ff999aa3fe48808ce09ff33fe46765277993249d6642927398e649c662e926f988e45168818c329ef730047bd4f4b98063dea7c1cbff1f053e165fe8f84a20b2fe47c651039f22440c8828bf71e963022882d105182d440e8818c249e932f1c7a44f97978a3e5a7cacbc31f29441e5df8f929f2349b47c89107177a45145e65107a20e2f6a936cba724d72e44934cb7b24cf2d9c932cb5924c72d147bccb311f0343f458f4f89958e43ca87ed0cb21fa3e247c08ae9158a3de287ed0fd1625432e5578f6d95062a627b7ca171edd43fe50a8f6e9f333e6487f8f6d1b2143fe87f8d989f333e648658f6d1b1d432e87f8d96a08341046a890cb1a8d41068208d5aa21344246a790cb1a8944268208d589ed33da46a690cb1a853da68208d569e4f3c9c8808ce49e4f3fe46784f6b9ed644046714f6b9ff233ba78ecf1d2202337a78ecff919d53dee7bd8f1d1e96304278ed105183d3dee8818c2c9f073e0c7bd8f4b181d3dee8828c1c9f07440c6154f859f0a3e0c7a58c0c9f07441460d4f85a20630a27c6cf8d1f0a3d2c6054f85a20a30627c6d103184d3d267a48f8d228a2f527c6d10717c53e5e7cb8f8d228a2f4a7c6d10717c13e567ca8f8d228a2f427c6d10717bd3e4e7c98f8d228a2f3a7c6d10717b93e2e7c58f8d1efa2bb47c24f8ba1fa2c5a879d0f31f163e0c7bd8aeaa1e743f458a4f6f9ede43cc78e8f6b1e4e) (ReplayFast.packedGroup 6 0x4e662b485752732247a806c7012019523636392d8a917376c89054899c6a390c8ed8821239d521e2bd8fdaa90b52047a290c51df9520e053857712413b5e6228c6318ca450461892bea69f47e49a78ed71dfd520649080e9010645aa8f4d1e91bea479aa3fd3e9237d51f619f947b81160c62a3ccf3324fe4a048b78b4e9c23072470881cca8ef3c942e58f42a8eb03b4077893aa8e7046409191f2a8e3390c77e546f92560f0411c91d8a00f24c44779006a8db3dfc7c4920f15554f4e23993d2a36f15c42f385032645477649391dd130646daa35c8190aea1fbaa34d0352826519e96f92590ff149ae7c58b3716962d7c5b68b81172e2eb47ca8f8524d64b0461d92c3189a318c63c8c91191a4a7c65292a5196e4a9ca32ccc725563dac959945d201e34249ff8d1b201634ac880927a9fbf15d47ef53639c46386c7de54019e1a3bfa9e5d2e726214fb649493ed23fd4976492856922fd3e3e7c7925d27953e3e495925d1a3a4ac4a148f8ea7fb43fc9fe525ba4ba496ca008c6918f6318c9b14f33a1fe3cca9c3d25d270d518e92e8f8ea4f3497493c52a5a4b64a9278ed40124b63c727b4d25d1ed13fe692d8ff8a4ff43fc93f5107a70a441a881d0ff270a3dbc8818c4e9f0b4e147c25269a1fe3dbc9348bae9f074e147c1528da70a4a327c5d0ff1f1543f67b790ff21f94a0687f9280a28b43fc9c28f6f228949ae7b7938521fe49aa960cf6f21fe4e149605265a1fe3dbc9325267a1fe3dbc93352759ede4e1487f9274a4df3dbc87f938524de31d27c6cf6f21fe3e32a30cf6f21fe49a45d44f79a1fe3dbc7bc4f81a1fe3dbc7c04f89a1fe3dbc7c44f7fa1fe3dbc7bf5263a1fe3dbc9318b82a507442c9415271a1fe4e147b79270a56749749595041a4ba410293ed25d24f9442692e9108a203497488052a9a8024aa2953d401254d3dae92d8f6a9e4f496c6668f26a8bf500467c545da80233eaa2dc5610aca3beaa2ccf631251515e495893b26c2100c8e95455825e47caa29c251063144e689c8924a8a324ac77e90a904724752a27c355125951364948efb288a1bbc84f544b8d321a5c77f5449a83a3c4c49d4fef84aa3fbaa23c70d271d47ee8ff89bd23f551163d187a51df5510e20e812d1e8d5106a1a8e3b1df950fe30689a90c0d43ae62c90eb18b550f649784250296410a9f7c80327dd50ee493803f263950e6283889d0edd50de5c681f9171d50d6193832d127550ce49382c3008246daa18c9310c9623c48cf542f91de172c33b542d9586166c560542b924a192c492906d0d9226c43505403a5ce500c77d54299a5634b484a8d131a2d509e35f8604a84b348c9fa8d24a8473dbc87f8f8120ca3de48b78b2ea843200c2b387f0a83f46d4a0ec2bf058224eaa0dc8130ff53c7e7b18f1f213d506603d909ea82f1cc4a0ac7ff0fe1504e48f91e712ae4792a08d157189a30bc61c540fa4ba34749e492b124fa4404a06d00f281749ec80593fea81319c44da866ea80f1ca43968efaa80b21ac1ea892ca80724ac46886f32139442e87f8b1d27fa442aa00c92f19e6497c67a50ff95ca3f54573525da4ba24ba7b7cf6f24c243fa9c2d38512514ffe6c48f98a7fb3e2c94053fb925a094c9fcc41b24494fde023900123c1430e861892ca7eb220443f8efea6734ce449553f38dd21c1490e520f958603c45604ecf9d9e483a9f8c04f1032248276cc92b124e1bdc8fc8ed923353a4e2b785731df54dee494937b124d4e3649387ff27193a262d586049d173a2c7449188a31b46347499188a7df14d484f53ed933e41529f5c41d08014fa644793e7a11a24aa768d15d1da246a29f2c24f23f93fd67fa8922a2bf248c30f85c122bd4f8e8548fe49d9f3b3c90853e19246187c2df922ca7bf48948e6824b1c2e3bf29eec9230c3e16fc7ab5379924e3ed49bc536398f232446519362a7b73c947ab51f7a3ee47e29ecc92727af1e049c453d585963bf29e9c48f08d13d4e30f85af1ea6266c30653d180fe4da29e7c40312754f3630f8efea79734749588f8f279334ac69690171a22345a9e3c6eb24394f1668b8d26a7872d040c68b42a78324b409383c31fc94efe5c6868f171d4ef65a58b4d277745bc5979272a773049c8e650f3969a2c749394f41993e32ca7bfcf7f1e8243ca799cb2f1e662d4459b8b1d1f154ede61c8c4ca76b2d0431a8b42a767140c87053b19a46220469253afa416377c8f453ad99560cc465653ab924617049078ec3243d4ea69b0892aa74f24b47a1897f23994e966828d16a74724a47b18917047d4e8603c81ef22b54dfe4918f3f0b964dfa9cfcb6516d93b0649185bf0cee3b0490f539d88e611a29cdd059218a3e829ccc0eb12413aa65c68693171d4246655909119593abe7578ea923f54e5e75b8eb323f53aee33a8ebb0cdd4e5649185bf0cf23b048af5393a0aa3ad484f539184a248929c7c6ef24394e367b1934ea71702049185389924e13cc44a91a4a70f24b468990172556346c6958f8ea70b2fcc7b18bf4a6c30efc9b053838b764e062d491bca6ff3a5490f5363a5464b749528cc7254e3dac9b1537d8cde40cc18c536d8cfa4db29b8d37112594dee37a91f91dae41529bcceff21ca1bd48fbc99b23ed4dde2838920a6eb2b0c560810502163bf29b9d1bd1df54dc61289082a6df10a4886536d8d06)))) (q (q (ReplayFast.packedGroup 6 0x23bc463508d9e120cac77e537d8de639d473c92e70f3a3c143f787f1243a20049be8e0507de3fbc9299224a6fb4df47008fd5211a1bcc73a8e7925ce1e74929508da11a0e0c3878f42a11b23443798e751cf24b9ca019219110a42329bece751cf24b9c8f9892524a624b488e864b265d423649689250e1e48947a1841d10fa248c840864b0d6245faa4dd1f3124a4474a4d530d9cf2534c494879d1e0a249421e844f088e1154229892b261a423445888b9105a3b2c49687ef0fe249643ff89270812046c8e994c326fa052449186c7265d423639994d312521e7421e844f088e11543f787f1243a4b7c3ff908d124a3c9492987650ece24b488e812d1fe9423649589270812494c38792251e860fbc1f691f3070242d29bed1f328aa3c9488e839f26f9531e491841d29254c36495811b27454286493826d2141534e494879d1e0a249421e857b0af23beca698fb7261951ce7d08f28a7471bbc7b194db9e6e249a986d2fd24a64c344958f63124e046c79b54d3a9a624942bd8579094a129c21e844f088e1154229892d29b60fa49d1911d025a51cc491864525b151cea3989250af63c142bc8efb0aea24842b4891f0afa24a43ce8f251c024474097812d211e248c72f864b26ca01eca6389290f3a423420489270e5e1ffc377905b25b61f8c9a788ab2729531e49586f311a242948ff8927080a51d41958e1b1df94e8e7828efb239a47cc1be892b25ce4e8aa6dc92d124a15ec78285791df615d44908569123e15f4494879d29b64b9c37988d127463804091911d025a531c4928645125a447409692d91245531e491864b298e390c77e8fa11c3601eca5e54db925a24942ba8569123e15f4a6d807b1bae191470e911d025a4b644914e1d924a15a42be85751bae24ac4968921239a396c85483bd1c3a380c6f089250d8e4b626f0c923297237840c48e489c3b24948f9814912461b1c96c54db925624b4492857b1e0a15e477d8575124215a448f857d12521e7408d91d323ea390c72d90a9077a3d8ca6d83c31f4238149128e1b11ae423c70e905b29964372a6dce5b1c8624942bd8f050af23bec2ba89210ad2247c2be91f328aa3c94091911d073e192c7d091c10e6e3c2448f89290f3a386c46b88ad1156423ca6d921ca72b1a3c33b5365924a52f6a5385e123394e8e49486f30f3a4e8c91254c7a39e4e8e7f7873324393926724893a9baf24ac4968921123e36dc08d91d323ea07247218e5b21520f0c1de81fd1f4224ec7228e49282601046eb93a320b23d3481a82411ee248fc17a933f825a489270ec7db06520bd4177893b1c3a5212a6dc66f0cee40cc756868f03e23bfc49d87031c8a0c6270dc91f213e4b6ca65d2df124e3b1e0209412a9a724942b4891f094a129c21e844f088e115422983ef07da0f8ca69807b1d8e15ec78285791df615d42b4891f0afa24a43ce90a525ce1bcc46889272252427c8ff92df0fd648747f7832f0652494c4938921123e24b4a6584111dfa3e8449d804123ce46d470d94da9d8f24ac76389290f3a15ec78285791df63edc4959253267e046c8fa4ec7925a046ca6854d3924a15ec78285791df624a43ce94d31d8e24a43ce89250af63c142bc8efb0e5e1ffc3fc86ef0aea2484a6391310ad2247c2be94bd125a10742088fe326ca49644928fef0ece1c0418c90330116192c3639395296e532c4948e0102363d0c4958e432992533c77e54b7a3e63c947fa5365a97e487445688b920aa0cbc1949475222652349b24ec7924a15e42bd89290f3a3b1ca5b864511ae52ec4968fb711de231a763c9250ad2247c894857b1e0a15e477d8575124215f4494879d1dfa3e84020911323ca392496f8ec7065e4ebc7288411125a3edc929933f22794ebe0fe893a9d8f24942b4891f008215ec78285791df615d449089290f3a53249b288d720aa3b1c99f91db23ea44f472d8e4f1c0237a449d93af1ff9534e493872f0ffe1bbc3fc94bd125a104440b881129a60cbc19487e112763c44a6f93cb0e9653648fc54df9256046ca6854d3a992534c495505b92521ffc82d54dda066022c87754db9bba3ca2a6cc889110624f2a6bc92b26ca535608d81c8a9a7046ca68d1f30732474aa67c7e3299b3c2477f54cb925a048c8f98e131e8552f63ce8fb7261952ee20e94bb12454d960fe9364a99324a437988d120a94d96495811b0396474c72f9364a25338ec71f9128a75f24942b4891f0c964ebca3394c903fa52ec0e653af924a15a42be93af0d7a1784a5e54c9a73215d42be8e211c3a52546eb8f4ca98f3c1477d872f124610744968fb7288e24a2a62c9250d7a52f27fec9230092081c7fe54c39eb6204c87cc73521f15306359811b294d52fe4149310a97b2494363864b233952ee49286c725b152e649191df12a64482a5bc11923e6382c0e554b5924a15d483654b38ad220243f854b1823647d2988c72f262152be86091c0a95b0b3c49d54ab924a1914359917ea953375c79454a784020722a52ce111f41528e7bb86c72241528635e86b923da010448f549f9c9a394c49d549d924a3ddca4dc64b265d52662f08fde9bc315a42be8de0a91b52344925497924a0484a468922a92b15a42be939923d54be609692f8a927248c7bb892d223a510c89092251bb638d477e54918aea24827e7c91f09ea3f3aa47c6c725ad) (q (ReplayFast.packedGroup 6 0x4e8a762cec52912249448f8f051fb645ec494530d863e25f418e5489a9124c34775945902364862775d4891d8a3c147ed8925089e115477581491246192c363932e9dd72494a4d905b125946be399946aa61b52247828ec51fb62494227844708aa4c34a448f051d8a3f6c49289291faa046c4959219235e1bcc442888b2012231c99786c31dd54c3698694971c66526c82d892c9c6738141f98e3325be3d82986cf051fb624a43ff8f609c6747cc1f483ef2372378c77e8e3320b64892a4bc925087a113c22384550c96525c463930d0d66046490190c123e54c3608c908f11de382c70c91cd07de47caa44c44f08aa22bc455892512524cbca4488d11256046c0a491f329363c9482654898d8e248a762c9291d8a22ac457844f08aa2344492892b02364cbca4481490d8e248a835c925264a41aaa44d1f329363c948264ec59cea39c44928455089e3b1432589249d8b4cbc99292031d8a1aec494879d29121e744638925265e046c7ea892b235e22147755489a9120524a478922a72b39d4738939512493bae775879d11ca400c4089116a91347cc46392f9291e248a90cd219125542b68568926a9a7022c18f4eaf924a192c494879d124a3abca6989290f3a52243ff8f60a913534c494879d29124b7c7b05489a9122494a698455089e10f49868ed5265e527c494879d094a129ca498f6329ae2494a69932f02921b1c49154d7a3e6525c77e8f0929ae235c3599203264a14ac91c853d23fe196c3ef93ed0cad535e494879d23e6525c77e949b125a3d847848f25124a4cbc84786c712464954a1586cb0d8624847d094d70d261a543478fad1dfe1e1c90954d7a5f219cc8269033115a2084a1589210092249499786c30d96397c494879d1ec21ff44008927125a3b0c20480411e123ddc782914f23261fbc8998e450e6e1cd4898841529ae46d477d906712764c04170924f03e247fc29e87e11dfe3eb4319921b23e217c42ff9202a9272494a698455089e10f476a8927265e24a43ce8f37292605243638922a9272344492949b125a208482d4eafa2f6247aa63c9250292248c35c917ea947012c81a53ed8b5e3bfa909c7090fbe484a761c92b11a2208490c5489924a111c227843d1daa249c494879d1c7638d47218f3711a252241f191cf1042416aa44ce431c6a38ec493892522520fb4a44905b239d3b56a4f94d31252113c223811b1daa4b7c40187ff125224ac4688e010f3a24947618119125224ac468891f27da24949978e011c063bf4a518f632432208436394c69dab24a43ce8f609d8738d47218f431042416aa51c9271bc601041f691dd1bd2528a9f6c925265e24ac7ea8e03112246bc41081190d8e531aa4fd49f124a534c98688b908aa111c227843d094e129445693ed023624ac4108e03265e046436394c7a98e24b29f6c925265e4fb40a486c712454fb6494879d1e0a24948f9949b125a273c49593ed0806102449394170ffe3bec7618f631daa475472188771d5e3834a494ec392521ffc96d9055260214ac0e481cb1cbe388476153ed925247d48e98e3b1ec6383443b88751dfa3c2477f87e323fe4fb429893010a4a247c84c81c8a927533477e4eaf92523abc9284ec3865224ea84cd32521313b7635a85352411527ea6989290f3a249421e844f088e1154a4f83e70e6e0fb41f987ef0fe23b743ff8801124e205c761949311a23af2a49c64b20b64cbc08c86c729253b0e3ce892523e6526c4968ec3125a1e74492864b124a4cbca6286c5205240ac76f4ec39246192c761932ea93f534c494879d124a10f42278455293e3804702949b125a3d943ff88010ffa249c865864b1249432e9978ec30d8e248a7b2c9290f3a534c7b0530180f64c0298cd3f51e123bf2a47d48f12493af608d892aa15b4c7402090ac9d87380497c88c70d861b2c46888c9125624f42048edf90de474aa4bce011c16525c847549fa9a624942278455293e47cc0a489231dbe192c4924edf8d8e4cbaa62c925118e4cbc46888c90da21b148e9886f1279527ea4f89290f3a249408d892b11a2416a9cac6b3264a480a788c64511ae231aa4fc43d089e111c22a892d293e24b498694d312521e7421e844f088e11547888f630df64e548f983e907de48948e68e3507aa3bf46f192df1ec13c46494879d1e223d8408c8fd51c0624a4468892d124a53143f187df0fc2046c195909d1dfa224476f8f0923823bfc898841d1d863af4491901d0bc23eb43688f56a98b24a43ff89271006247c96f88d1125a1e746db892523fe01eca6289271faa390c72d83831dfa42740208891263246d47b28e4d21960902a62d1cd1e860f8c20e8e3512463bf42f08041236a379ca6291ec9e2324a4468892d0f3a3c1449291f302920fbc8608923244a4734a558e3507aa21ec43e8efd1e124fd43f193ed20aa47fc48f8533294e461478889250da242fc3548ea70af63bea788c6c51f59527e49583c5239a0fbc1f1811b29a14e56a6989290f3a249425284a7089e111c7018119272a48948e68e351cb621ec43e8efd1ec2249c49292df100620046f1891f00824774a4f8ddd1bd23c448ef8fad210222843688f1b116a4cba9cac92707c63d848bd92df123e378c8948efca6fb107449150cba1960cca986d4d31252113c2238455261a1ccc9be5219a43226a48d5505b8c96) (ReplayFast.packedGroup 6 0x41d63989074a96f2494902917f1eee1b24491892100a6464a86ecdfb0395532e498918f130e48aa879d27f165e2cdc8795189924220648c44e49924a3cd44d0919c9bc303c42d0891e9c3b24a43d0917a9baf4d840818109215152f671f8efc9e3707246fb81cea3bf2de48aa8b81172d509e27a94269d4f24b420e91cb1302524a85fc08b12ee077aa36c91f152e51b2865d1011efb51747be4f659eb6268c7f14edf8ffe249a9c5cfa12715426e0f1909aa053507478f54c5a44a38dc8e64ebd925616c484e511f8f5215148c5511da23a447a8a8cb8d171e454434a893ca133249c204823904e600fc8f14e1b924a3bec80485791e69514607680ef1e623e82702ce051b9a053a9e7c407279d450e5ce914316f22e02839c7ff0f3a505c8398efaa82b1e74a0a546f86d64bd2a45c5050bc613b47b94ecba77e3aa477f51698bc645a2a44c8030fe14fbe1008fdf9fbe2492a25cb8d28962e3a87cd0f90fdd40961f483e31f7942864938409214142b68568f638812249a762c08923dd3abe05180a51df147ee8fd892b0236114c223844f087a24947578ec51ec647ec81293ef291215d449085791e0a15ec77d892b0812474c1e2892d1f6e3baaa66c3c507be24b477e88752999419e19b893aa7df24943259025125610249f7811b12554fbe8e983c5125224b44378873124a4cbc36186cb1f5a3d828fdcec51e0a2494227844723f64fbc83388bb1fb6521c765948aa0cf111c22791fb20ce22e4a3794511c35419e2298447089e10f44928eaf1d8a47ec9f78f0520ce15d42bd8579291224847758efaa0cf2494325948b0d8e4cba9f7d3ef124a273c82d879d1251484e65b8d2b27db331c68d8f6b26cb517468451fb88a610f47578ec51e0a24942238455089e47ec9f7931f125a273c82d879d125147ee49191fb290e15d42bd8579291224849738eeb1df547ee8fd864b124947ee49286c7265d3a4612992369ec7249c7b1879d12513b2e36392d6a04b1e74494549f8d6e22248d34f639ec6527c7b04f63924a15e4782857b1df615d44908453088e10f47579489290e3bac414892b023624942bc8f050af63bec414892b1ec6409284fd0730fe21cc48044f1f880a42bca3a8337067a3c4a9f7c8d1125140964929025123d526e21292d0a04b24a43ce88030ad23d8297bc92d083a4892a49c92d083a4732a63c3d310d624b2762c925087a113c22384551d8a22e4a638ec5117222dc4568f05124a10f422784552926249c97b90251d8a524c97b8f63124d40964958829104224b4a6b9024a98f247c2b494c72936380435c917f240a248c7bb811b12562084496841d2886473491291211c2638dca60cddb1df9526e492891f0ad222e445b88ad1e0a526ca6089250ad23cdca2c892927de200c78f87f1213e072476585290d7a3a4477d54c1924e52cc4e391729d233a44901549b924a15a4a638821293624b2a6bc57b0af23bea812d31f124645fca5594a7204a4b6a7b1c8b9116e22b47578925087a113c223845508a63d8c49294d729a253042958928a9833edc496948d263e248aa6bd4d70af2462c8b9903324b2151418f54d7a9a23edc496931f291a248a7b1cf6329ae24942bc917322fe4964a609301125247ec8c590330f9e0c7aa6bd4d729124b6c3639364a9af3c14492917f29824c0449487ff282e51327b1cf05124a248c98f892d105a3d8c77d857b282e24a296dd30125b53d8e4928579293e3d82a5ad19112c2464a98fc149263d527e3ff8928a9a324942bd9394a5ef22dc49292f70af615e4973811b12554bde4938f610ffe24a2811cfd52335524e76288b9089e111ca49946f28a2386aa49cec5117222c445b8eaf1e0a249421e844f088e115422994931ce215ec81194931d8a22e4a4750239246052492a91f329363c94090892d104224ac79b82391dfa179c9ca932f2856480c84786c312421aec7d080490e6a530c3f79497229e485c81988970ce61a548404e1b924a1b1c9975451924a15ec2bc92e7023624aaa37c92528de15ec2bc92e7023624aaa37d48b1042046c495548b924638047018925125a10748e692251c2638dc77e932f1eee522c89354939d8a22e47828925087a113c22384552926052470283e907de248c2f7946f0af21b1c997546f9172492c49088b7115a249477d8fb725ce3b2449691cd125651bc1e18fa128a224ac85489250d8e24942be856925b24674a5393011c355146363932ea9273b147578925094a129c21e844f088e115422991f3292651448f98f25124a15e4a4d9241125a20844958409238244c43899022a8a33edc973892d12563cdc091949b081251442b4857d27324bdc1f794d0a5ef01048e082812825524e8f98f25117222c445b8925292615e4a4d892d104224ac79b82390812474c4948e0d1dfa4bdc8f98e0d1252102411c85791e4a44c48e091330ebe51ac44e8281050609f492c892112460c7c7d09255009240cc78991c7247219cc72b8189293e423a97bd023292e3fbc49092f72472493ca5394b4a92747cc7928fb725ce24b44959455223a102433791d320660e7c18e549f83f624ea762ceaf1e0a249421e844708a63b14a4385750af615e44908efb29123baa76ac64b1c6723c446354979fde48da775c733243a1c2c3879236a91315ec78285791df624a4379892b0236))) (q (ReplayFast.packedGroup 6 0x433465590cf1b7e39446388d711a6652dc6228733224a51e47bb89b90d921b1c9018aad22d6248c5978f3321823dfc6e58b6121e62dc45af8b8516da2e6c5c08bb1172e3e5c5d68f831f2a30f47c28c5118724a3c62690f118f64a64a6c893b25de3c4c63182db18f2324494f92a51cce2a0458e8cab1ca231c45aa8409125233fc40192a7152e537c6468ca5196e331c7b5945d1a1232049638cb319863fe4a2f940b1e3a4b2493a8b411f3a05648f94e67a2661074898892d0ee21c5473354efa30a26e49014e678e260c6aa6cc405082a44caa3cc925240a46143249324a96f2494a5b94491372104c20294af23094d9e65193671ed5540621d84512a02114421d8df70392398c5aa8b65250650dc0f28b79250e37ec56081ef03ee07e458e8f8b219a32ac8678f0b1b7e394463884431ae232fc2298d5f089624945d18579230215d42bd85690afa1af47a48921155a2a5c53f8f7f21fa508ca3c93bd24da2d845af92bd16e22db48838b8522862e045d88b971f2e2eb47c18f951e963e1461f8c3b18a64a3ca6c8e6729de49643f4916b20b23ddc855895312462cb491f85e122de44f410b8f7127c2440c3238f6d095a31a4a6b84a918f64a64a7892ef26f653ec728925912464dec8b78b2d14fe2a5c5608b1d29ee3bfca1294f922ce34cc4968d1329e953ee49594fb0c463e8c916922f125a344c7929131202e4894a7e8d3324d553ee49593e124b23944221843b1dfe53e4a7f94fb1a22344c79f884f243a4fcca2c94daa9f7110c65f845116aa114c6af8d3329f553c65d18b7908a22d547bf947916c22dc45c28b1d1f1643f49de8b5f16da450c5d88f971f062e045cb8bad1f2a3e1461f942324da4af48838c3b18a62cb4491916f220631a494192871e923d2c9478e5118e231ec94c89250bc24f846558443197e114c6af843b089624ec69994f12a063a6ca2b841122ce344ca828d131efe51e45b08b71170a2c747c590fd277a2d7c5b6914317623e5c7c18b81172e2eb47ca8f85187e508c93692bd220e30ec6298b2d124645bc8818c6925064a1c7a48f4b251e31ec94c8d710c4650fc916922f1d2e3c9462d91cd26c233fc73255059dfe1bb490e95050c4e53d467f93cf077a405441891cd072e437c8fc8e0504fa4702a82cd131d362cb46b8922d245e3c948e693611caa33fc62c8e64aa074cb449654ef887611446fd89250aea15f46fb81c90d7a53642b48a97123e39443fc92df29de4792a80d08f123e15a449254ffa02e40f449654fd85723112a7dcb2d124645bc9f094f5265a24b29bdcd0129ee3bfca7c8d0119fe247c376921d106620c441b860522c2479419b937aa9f31c0c383831aa9ef247c311943f22c213cc8f28337124d53d67bf947916c22dc45c28f8b21fa4ef45af8b6d22862ec47cb8f8317022e5c5d68f951f0a30fca11926d257a441c61d8c53220631a494192871e923d2c9478e5118e231ec94c9259195635c4409831b04a624a4622937921d649aaa79cc5921be316a732d26b0ed631128b3c9231f46459c98986ed243953c692c94f124b21044387831b0e223992a78c92d0e221c5418d4e65a4b20c6c91287d10fa63c943384e679cce39948b552ef98b6316416d94e5a282249aa77c925230207945b284511bf650dc21d90cd1bee072473181ef03ee433c6df844308a6357c225892f094e34cc72887f917462de45aa8a7f155a3dfca3c8b6116e22e1458e8ac11f1643f49de8b5f16da450c5d88f971f062e045cb8bad1f2a3e1461f9283250e3d247a5942324da4af48838c3b18a64a3c4908cab18e235c465f892919021ffc74f8c31220a31a463d8c8f253e4a94a778cbf19562e8c5bc8b5514fe2ab45608e5118e232043fc89290ffe30c4493803f1a6624bc96f8921124a35c485594e50bc21b1c977826d00a62554a0e916b28923c7c91f8413042e47047b68e05265a4fea977d16f16aa3dfca3c8b6116e22e1458e8f8b21fa4ef45af8b6d22862ec47cb8f8317022e5c5d68f951f0a30fc94192871e923d2ca11926d257a441c61d8c53251e3a7c8828c6918f6323c94f92a51a66311476b8c791916329465b8cc71ed6517495492ef02de05948f98f9ca5df2cb49f094df21d64b1c93a8cb32592330c78e8ff925dd53be82c833f188a3b5c95f8c791916329465b8cc71ed6517495494e3193e32cc6618ff928be342ca058f1d25924b149618c5918b6391c86f893aa9db31648a0828f124d53ae62c898518b553a661887ff1251539e9648f1ca9cb29fc5568f7f28f22d845b88b85163a2b047c590fd277a2d7c5b6914317623e5c7c18b81172e2eb47ca8f85187e4a0c9438f491e96508c93692bd220e30ec629928f1d3e44146348c7b191e4a7c952892112462cbc4a9805322d6311476b94df18f2322c65292c7196e32cc6638cc31ed63fe4a2e945f2552342ca058f1d25924b14a71c301192d5386a2e8ff925524bbea2f8d0b2815536649285790aea15ec2be892f0ad2247ca6c873712421ccc3958efb124e3c147ce803f009e4bbaa6cc923227a191c39994d6a797248419f805320b1537e58e942324da4af488392bf24de4b0c7fed3b521d544f649285e10d8e4672a05cd071a3a503c9588cff25664b348078d2d281539463d08928a75f3cf4494540ba202502aa5dc925230a26e490154cfa966) (q (ReplayFast.packedGroup 6 0x450c5d88f971f0650dc225843b088643749f0892b125e129c2528f6d28f22de45c08b97175a3e547c28c3f25064a247a48f4b1242248c69990c1247e36fc7288c711ae232fc2298d5f29b206c40db8dff03ee07bc65592c9125e12942538443089624a449285e1124624bc21289b1218239448a494af1cce496419e94fa9ccf24bc4928e671ca253848bd82b3124e3c7c48f4e67924a399c18d52c9988a5384628892718624a3c61c8c4d21e231ec94c92c919fe24ac20a841d127624b468892ef212a318c63c8c91253e4a9495392ab2566403c9ff900b24f644046958d1b1a1251747b58cc7196e32946408c8aa5934b2492c9133067642ba964d4e1124e39447b092df125e249496490af1e260a54494917b23d94b26a708c31124e39447b092df195646045d18b651e662d845b88a81155a3dfc8798b5f16da2e1c8a18bb11f2e4a0c9448f491f063d2c4908b2f124634cc497892518e232fc8e0913304e6204c64b8e1d1f3a320454b913b1c024b2413f94b916863c4ca7b54d988a224942f08aad089610ec22190dd27c224ac49784a7094a3db4a3c8b791242248c72894d9084a014c8b392592326081c494937b24620ba4a1a9149295e394c15d5167924a1784491892f084a3db425284a72182394421d8451089645cc3fa9133124e43ec20281cd24624d8ca1a54d9a3022e8c5b2845116aa24942f08f3316c22dc45408f7f21e62d7c5b68b8722862ec47cb943725064a247a48f831e963db449784a5094e2cbc4918d331ca2110c6b884531abe10ec6228f6129c243ec4938c31039a48c41768ba3124a48fca1b8dbf23022d947288c71197e325c9d68e1d1902247c54b81fd25925364a1a54f990f63492a7bc18f127553ee8b990af124d45261368edf22914dee87d8f60a9e32d0483c8b42a9b32d040c78b42a8f3248449285e1124637046dc8e512136020410481df1c0204c4496947925fa24a2a3cc0811b8236e484d89250bc2248c2f389b12182394499294791ee219a48c59301039a48c4a6c914f009e3e72a6cd4e1124e394449794d91c3a247c0fe94349edb24944d88dc11b7e39447b693af0fea1ccc6fb89211f42247c40189289edb37046df8f6d29e23e8448f8803125153c640c89209edb39447b053e19ca24f847b04e258612325a6fdcdf91bfe07326facdf51bf60732a5bc6b929754f3631193cca8cb32ac6b88c970636328c1298cb71a2251926e3cf3322de2d3a9f0c92f21f64b7c86e8e51088610ec228844b094e129449293e1218217844918dc71bfa37eca5b81cd123e389406080e9020624847b687ff12513db64938409103251aca6c87371276478c1c08fd69b8f4f8486e811b1ca224a440187ff123e249c6e3803f1f39371e492891f124e10244d890fb25be046c8f28ded1f4e478c7168eaf124251ac3998df79bee24929f0c45108764f84228843b21f6433c96f90dd0236502c7ce89291b8e200c90553e1a96e43ec86792df281647b2a5bc80312513dc632486471df554064928dff2a01433e4928dfb2a03073435e94baa71737046df8db9271546068c08924a717426c9c54df78d9251e291fcdc11b7e2b0c560937501ee247ca168920a85324ac67f8d051a3a4ac4959900f27fe402c93d94292201437649284510876437478d8e63247e37dca8084430896114c86784a7125d433e8c08ba3286e2de45b28b551e36502c2f08f3316c22dc45c28b9b17623e5c94192871e923e0c7a58b2f124634cc49790c10d7a2a048668cab219e36fc7288d711abe3dc478d940b0bc24304491892f084a4d8c35e90cf219a39444948f6122f64b7c87d87ff123e072c49381f704da5074a5794b71e3e496449093af0d921ccca3c4f71988a3d8487d81cb03ee07bca70892718623dc45608e5118e22d5465f92591026206464b8921155a464c82c82e31c3a320448f8a971d5e4b248f9815716813dc69d794d90e6624eca3c8f770d92248419d9192a1bb37d486e54e19ca23d843ff89289ccf24bc7288f6110264b7c9d7917322661cdc3998927215e52dca3c833d0d92248291fd501087611446e08db91ca2426c0e590fb1ec137dea80843b08a237046dc8e511bee426c0e590fb1ec137de497843b08a237dc0e58dfb158207dc0e48e631c4248fc8608b5516ca4a0ca1b8b79250e399ca808a81219a32ac8678dbf1ca231c42218d71197e114c6af844b094e24945d191810d7a17847a48d3312462cbc79993f116c22dc45c28b9b17623e5c7c18f4b138e1fc4a7092df24b2014c490881506360adc49494b71dbd538662288131032325c5568e1d1f3a24a46408a9723e61ffc0ac8927168230c4964cb1d1f162cdc7bf93bd16be2db45c08b97175a3e547c28c3d18a24a3c74f929d29be4a948a292c525923c7461c8c4d21e2319463d8c79191e322c6518c9f196e32cc6638cc31ed653826fbd5011ca243ec7b0523faa02114421d923f1bee502c0e7523f88a2540421d940b039142ae46e91a6a817249435e94ee9ccf5404228843b1ca2110c65f84531abe112c9d791730fea249c61890fb0392072c7108e6303ee24bc25389250d7a399ca7789251ca243042f0892329b224eca0586c906762482a05c73328f1399e5aa8b65250650dc87d81cb03ca2de49438ba3124a46047a4928d03921af46fd8ac103ee388496f87371502) (ReplayFast.packedGroup 6 0x497c4975221924613fc9105557aaae273caa95561968218e45a1555f98b21e4462d555da0c62e5aaadccff1a0955669f4840923354c66a029318a6ab4d5436b8920a41b11c490655578f761ee48cd55558e6a14143b755538f761ee484e53e9881e4fa44935551925a48444e79216aa9f1ffc39587f8aa9b18f4a4653d59a4e34a484a8d01259553366918d2510ee5332790cc5918b63c849ea503f8ffe40faaa5c6b10d7624f2aa4c4ff0c4648baaa3ce731ce215eca6155459e1e3bfa98cd4c726314cd67ea9334aa8724b49fc841b2a8338348e7553f92563cdc2048e1323b554f6492864b2a314e2e03c938aa7f34fe4496553b9ce639dc2ef85ad0b8a548aa9cc82b208d54de496813125ed40fe409903eaa6b079c0f0893aaa671b1ca82919caa630d14a0e552f923e03a486e50678672419aa95d52b237954b62e491bcaa573c942e285c9124624b42159224aa533e6c4935281977654145dc52a9a5524a04a938b36a5034a045a7552796822d0c5978973165954966388c6f0f4224a2a66cd23299a3492a91d2e726e5548649585b50df6547e8cd951d939e4272a8dc59d0b3e3bfa974c92725d247e28c6c5472319546649286c70bde3cd2a8bc24523f954564938409046e478a7e1c92d091e3f0aa89c529231537d66fa8dfb275e48c28e8c92d218610ac129898b23a1544665b90f326c952267969488aa1f3944a448928a3431b6440b88f3234154363778f2d2439542ea5b9509996632d48a98c9725893a562788e94aa0f187c2d8860aa87f1e744944e959d2a50fa758c79d1d6138163d388150fdd437e5c681f5171d3ac64689198a50b24c423994caa5134a249428b8d171e2e144bb8b78a40f481c7589208a0c3248c44e9060a33324c48ca89bb23313e16a419202a8bb13bc3a24e899e02478477d91611d11507e49390af283d4a96952945c9e4f3c9ca2e52a79e4e4a9a7cacf951f094aa69408b50a8bb51749544f7ba8ba342a7c1cf83270a3dec62150159f0630faa2fcf8318793fe67fc945e9ed733247b54e6592524244317862d227d541610086c1123d4f7e9ef892ca7cb36d49f25403a80624aa9d5d3ab12593c463ce8f109e3f4b7c78f549ba93624ba9d1c6f32745513e49788a3113a513c8d954478e52511aa21c14928854b8e3d592e2a5db190c29592eca8af24c44688821117d4c0e4119302a5a34b4449752f184e64bc2896c92d091e44b2894d129124d3a6e3c490d70f225002a5fc7ad297d45a62779168a99b0f84a66531f86da4c7a8d2d1a5124d4cbe9978924aa0719042d585e523794c7698e8926a5fb1e6c97e52d5a5aa24ba7b3d3011ecd3e4693f8f90a9b7200c2af87f4a7e72484040916a9edb18fc7b6526b91ae465aa7ec8f1232d48b61b5836d1df153d632291949ca7429c8fe537b91a224c28b3c569268f1b1c3259346a9ef0da44964f1f8ffe200c8f28926a9f71bec4934e67925e3e9c964c409238543ce6638f6aa533141c84451e5923e00fc8f253e5a5e64f92a74c79712613b3e7678efea443188c9104f4b8b724e029dec36506ce3be27b6c52b223d3cbe93091a8a907520c797891e9b8f24848b5895320b14ff695292a6a8cb0c6ca328253230342544965501a5864f8697794f3127540ee490916b12aa40ea9d7cdef1be2073286ec91f00f2444a799ce511ec23ccc86e8f35124a4ebc21d93e108a2110c7999501124a536435c86bd23022e8ca1b8b6516aa2c749fe8dc716c22dc47b68b79170a2e6c5d88f971f062a0491f8a971f123e2c7c893bd16be2db45c08b97175a3e547c28c3f25064a247a48f4b29d230e4629928f195633fc7288c711ae232fc2298d5f1a6620648788813155a31ec64b942325324a749368c8121e54ebe9d794df8e661cd47b850dda7c233fc65f84510876110c7999501195639446389181174650dc5b28b55163a4ff46e38b6116e22494a6c86bd1eda2de45c28b9b17623e5c7c18a81247e1ae454b8f891f163e449de8b5f16da2e045cb8bad1f2a3e1461f86c9155a508c93692bd220e30ec62986c71ec253a48828c6918f6437476b8c79192236fc5978c4529c2249ca6f8c8d194a32dc6638f6b28ba342494192891e923d2c9479299253e4a949538d7108a6357c6408d33258e50a4867ccb3296f517c6618ff8a1bb46045d1943716ca11445aa8b1d27fa371c5b08b710876110c79990dd124a536435e8f6d16f22e145cd8bb11f2e3e0c540923f0d722a5c7c48f8b1f224ef45af8b6d17022e5c5d68f951f0a30fc3648aad284649b495e91071876314ca8094b71ca2433c0e68df10d8e248c7b094e9220a31a494192891e923d2c9478c7118f64a647bb8cab27c233fc6b88cbf08a6357c0299193229e538c8b9929d124e32049529157191e4a9c6318ca318f232dc6458cc7193e3dac659945d198634247fc945f1a6650a2a6cc925230a26e490154798d7253baa5bc92500f252dc48f4f6d924a37046dc909b039a52ec03c86b9123d43764908f33124a3944a3587330e6a4372a80cdf92a0143763648df79ee23cd2799cf33124a26c472891af1bed43ce64792a5257a328c9539107196e44146638f6b28ba3424a14945f1ff2330c6598c9f191631e476b94eb18c53cce490808323022e8c5b2845116aa24942f08f3316c22dc45408aad1efe43cc5af8b6d170e))))) (q (q (q (ReplayFast.packedGroup 6 0x12447675663a57e3a6c961566198763132a00c7e32801597e64f965d98c657cc64553aba6fe4eaaae6d5cd0635596e93b8f0f1d955966626925aabbb2dbcaee5463a426518ab24d3651abe5922b2bcf9516de2eb4aeecb7923be2e04aee5655993e433ab29c8d1118d59465d68f94ac9f01d48f75471864655d4a38564d99464a8c96e93fd2c9743cc95593652c93346c6959647a2025032b22c0ff1275590e0459170ac8306642268ef92c7f09348fe563d9c9a24eab1dd5751f353b3e9de939ca7574eac767563987be0f8477e563792461b1c9ee56358df623449c955e19a465784692563385c651baaa4d549124558c627f922eac5f323464f8c812a1158b60d481ad23e958ae0418dc6ac53013c05292f0ac4f140c7b95625840e3d32873d0e71df1588e0448ef8a57300fc95c5621811652d2b0fc03f23c148360ff8339241952c64958473296144e63679139136e4612b0ed2c124de4b0cb0dd157185d5866241846d2455585e95f92c2ac2b52d449054f59262235ca7a5613924a192c89e5281a50249d464b915329cd5846491850720c1583e08d91f2ac1b020c07a832724614f1e38093c6a68331649a08c5aac171c149e356098b8a46f2adbd5b7125558163249604ac0f4a749fe56058a8a544ab01c5051ee54b8637992e0ac034eb477e95ff99560cac65655fda7263ed2846ccab195a4eb48469090abf738fc18d55f98de61c3490e52e38de64b8a93bcb8d2b7e2e3a87fcf0b1dfd4e5e2e490469da73b4c9cb8efeabcf4004af34f6fa5824b0a9c2ccab065232b278ec86f10e624f27fcc8751dfd569e3c48efeaab71e4c40987f6a70f1a0433f936d0f0e3bfa873cf9d21cd4f564968d111a2e4f5293dd27b20154a5e235846f12754ffe86488d123e9570eae193feaa4b5494ae19296aadb570cab64f8fab863dec7c793872ab556eea9295bb2b4e3fe2940d5252b4e56ec9408f1d270a3dbc87f9277198150a6ae19428abef570c7c7540fab86503a92dd5252b86496aa11d5bb2b4e508aafad5c3270d518eae19462a58754949615103ab76569c9409102a4d3569cadd9268a537549494d4e9faa4a3a7a87ed5a721f94516ad395bb22894b06ad395bb25814996ad395bb24c9499ead395bb24cd49d6a9295bb2b4e4a0493a4f8dab4e3e32a30d5a72b7651827bcd5a72b763de27c0d5a71f013dfead38f7ea0cb56ec8325263ab76569c9315283ab764a0a885d5bb22162d8c5bb5271aa4a56ecad3928124e1403eae1900ea017570c80555f3aa4a31e2af8d5bb16c157beadd8b5eabdb549463d55eba19211cc8ca55e98a061dbaaf3c04523c1579610281dea6bf19fc9af53f3840a03cc9f9526fab765494ad3914525865714937540dab8649f4a0655e3a0c62de2af0d5631e164fd2aefc931204e065c7ce55dd97322d9493655db91a224a2aecc4972a6d575eadd95a7163a3de2aeac1f112754aee95d8f94aba72064aa755d1a64a4c8aae7d259102a0c6a88bc87d222d4146aa789269bcb390c70c8efc9bb337646f29050ab9b37f46f394bcab971504ad74ecd9d563b32ae4c6fb2b31571e498879d24d55716a758c44ab87570c4968d7111ee35caae1cd71093235caae0cb87228556fe0fc95bd83ea3bf2addcb5516ae56e63268924ab3b567494255b7a3b625ac8eb55b5a136456a975d2eb124d56ce68b958b9966562a865ccb7219556c69b28d1aab5f1ccc39a8efaab5b24ac49884731fa6474c08d8f9cab5703c42d152bda57a441a850c9271dfa0104850548b8ace1cd4a4555a9a58a539aa36d5a712422ab49078f80ab2f15a4acb5255823649527c4d5a71f1251b2ad3ca7f29062a02aaecb6f17025572ad2c7ff1e5a48d2ad1d45f18a1432e87990caab4319043218efaab3f0d74942559d8c9a2492acdcf9b03de507286cc92921b227248ff542d823a072a7c4cf891efe50b4556559992521ffc82a55978d724612acac5470fa9564e49692f304a64cfaac8c0fb05b23c4a88ac92b047244544b591daa477020c91d540186561f7ca00547b892e51eaa3ec253092e51f2ac7cc5921ae316aac6cf95172e2eb274dcc591d36316aa80d48325be3d8291dc33124754ffea928c6518f2322c96e8c9f21e64d9468d8d2b2202410480793ff2016458c7b48d271a2e3414a5b8cb3196a32ac962832f2a01385670a8efcab1752dc6825589923e504c8f592df2831561e0418efc9ff34a047fc90ff270a3dbc93b8cc49f2b4a047ca5107a502441a7cbd2811f2d4a2e940928a9e934a047a45145a5024512960d281258149be940926eab0b44943ba5401a8023bf27b1c72b1ec624baac1c24323f956068b68409080155fe4968253249238349124ecd90323b32abed1f32af73e747e95579925e0da48e050778e6241da719c7a71c6555de2e48f250b8a4bdc4915575864637cc18c4f7d891a12648d152979872314c878928f18f64a5c647929d19464ff465b92ab21e63df4a314fc192621e747e0557392621e9c8cf5571903215d43ff87f2a49b06641728089249955be495811d0786474aab6cc8b194a4a8c9fe92ab2566403c9ff900b24f644046958d1b26ca43cc65b92dd2ad7454c64b539f9736450c8aa939eaad324840298f28aacf4eb48488f0921515596498864b11d6465a872c9271f6a439427991a4aac7531ca028efca4bf) (q (ReplayFast.packedGroup 6 0x5d7e2b49202aebb24c44109176a523311494a929118b2316caaf8c510f12517c765975b972e3e5abacc19f03723f4ababc1c303563f4abaacf7f1f122ab4b608a96ad4f11b4b535705a8be5c12ba9ce7f0b665c62ba8cf1b1df95d3e3618676abeb327c61d95f4a26344c4497574d923e2a5ca36574b98ce57b2ba4cc8125895d1e95e915528c15d164988357091a3f4aba0d46124ca5d02ba1d14118615d068aa92bca9f753ec8d4573f8df61d12b9ec35d1ccd3b36493872b0e9e47e2ae5cc452282585a9c3c785270d435649186c7124215d428390d52b963b32b9dce7d21215ce68488cb2a31315143ea55119a0224ac94f8ca527fa54429bbd377231157d6626965ca3334b9c8cc4f999d963c2493b500fa01e3e62a88d5112be95cde0419058ae6b12447ce84689ba73edc82d4dcf9b9e374c81a5733abaa4af2b22d64515855cc68aa92baae5f4e4c9a79054a0bf15d482f572d99663daa766c92312421b3c40c8eccad9b248c36796ccae5740546285535866e54d2923c19b248d5ca67ce8ec49e7f3cfc491572785120a1c89d5373a6564dcab80c4712e015c9698993111df55c8e46896f4ae43248c2e5937f243e5c2477f571fa7d247e2af2d5352bc9534e24894d2ae3b432446894ca9e7f4cac79f8efaa5c3204caa3907d25ce4b8477d4f3f8a0a1b1c79f56f19242028cb78571ba90615d4a978920ae3318f49af8656ae2f234482d57159e02429ab77c92d0b965bbab89c5c1242d5b9639996e52b5d5c469269629214d572e49095cb23115c3e4688e32ae1b1234aef8f9eae17477cb2857098c5218ac49e57079efe49cab82cc512e07319caf8570188da51d2b7fd26d2d0a4af4882533195864cc4560544bad0a57ccaaf92bf28964af2b7ecd071a2e34b48809041201e3e64b328f691a4e34a480b8cff25955bee61796e6adf3493487356f78a52533aa85d2c72a155bd6410905aade7204caa756f181124162b77c92d11ea1c4caa856ed8096471ab26d6e32c995a865b28b6d1f265a82b75cca5196d5ba60458dc6adcf44148a09684a83715e4a0d546196ca499c95e95e328c15b96a6b8f6cacf354d416c9678ab37566c0f6941cac0b1584b0255d5971a2e3c87a95d4ab6756cc693529b9a464c646924f8396f249bab23cf7b2852346c80b8d2b2562591aac9cdb31b5e564aa86c72f1cf65432b39ce712ce554ee73d864f2a754a2e9458f829e933d247c1528da5164a327c3cf492519403e8078f86abdb57b494d56e3abda3242af8d5ed191d4aa695495f09f2f2ecc7cb55ef969a57bab70c49911ee24b2abed57d126140a620690289d9f06547675691ad222492b5ad6b5125144de89b8924a27344e449255f9904657e2b1ad63512514b863ca92e0ac33586449855d9abb224b2aabd55712554f966d893e4a34322848d04eb19d6224c2b60d6c112494ae605292b8a49b028c9264f4b8bbe3d2aaa6d54d12493f967f2892ca36f1cb48db5443a886248ab6fc647104a172498b562fac5e24a26f2cdff1bc95576aae95dcadbb4d94a1456db87b60f747d051d7a3ae24aaa0dc7ff2835589649094752c4a24ea802c6490a8a1b1c80254a3924203aca5156d9833201dc0e4551b95862b04a8d9374adaf3ddc7a64f1d9e3a3492b6ac473231d441e7d08f4cac9f01f4b275461a8c2441ab37d66f1a45592e9fe8cb72c955b4e5d19650ada318f43564f95972e4aea9f9d3f3124159e6b3c909aa4d349a47ca4edd9dba247ab67d0651f255b362809088ad974d946828d1b1a2e34ac6939163a202458ab64c921290252147948efd0112011477c56c782e605c479456c5840e46eab61c0451df957ce63295f2ad8315743649690ad7f3ddc8ce56bd9f42371ab5dd3652be95ae62469084a01745545cb568fad1e0c8ab1dc2532c75458e8208f69201e458c7c3900b1f315ade19f9670ad6b1bd43ef9598ace739dcb3956b38ffa20443fc52ed8a824bb2874cfa122d5591656080fd2c895a0eb418920a07b348c692903d07c20f7c874551b9e1e546aa5ad4b512415886b108920a96b022c10494b4ad63311462656afa1e64d94a0751378d9244dab56cf7b1a355aae62c878b18b54766ab68c8b25ba348c6928c9f21e60f8443b9365211a562ca0751d7a3ae263c8ec55a798b2316caaf95a6ad531c34a1c56a789023f4a76bd5f329d63b5ab52cc4d2d095a8e561810f15815a86aee9063172d5a7ea418f34ad3b32ac656969b86520cbc49d5659988a4504b2c5699820e375ab4bd47528255a565d88f96ad27348cab18d24ad2318f435a9204a8030cc4a005453891a3be47ce9452ad1f55d4a5ecde929795a365a595eead1733fc64b8ca325464ff44958c8b25ba327c8798cff2ada4d946918d25276250a41ea9689a11a433ab38c2e52ce15a1e041833106355a1663195f2ad0708247af568180f23e6ab3fc53d24a159f64908481062251d46e3567b8ffe535c7b0567985a654d2b3bd27320c94c360cb81991df137c66f88dff261959d692c87f8aaa71ffc91a5641832e1144b20534d92561bec3ff934d11c21954aa99598ace7158ca444f4f8c7e3d3ab38c089063159beb1c8d24a8c7325c875908d18ce4a74af693fd191e4aac6519462acdb41945b7566ba18a426a94cc6cf253159a6832926caccf32ac65693ad280159968b1900a9d9f) (ReplayFast.packedGroup 6 0x481e401892b1e5a13b4903920926121ec490c51adaf1a5dfc490979f123e58a492690a6af1b5e7c1b4892d24be24aca2c8927111a5e348d694592f3e24ac493888d06ee38bcbbf892100a63abc3ff924d1df2052c8f09261202146b648f86b9101a13d48d6901f0ad25e2c90393430b5a3d4477f579f92565164bcf938d04da3b7c9a5538daf3e37c48138cff12565dfc5568f7f24fe4aa488589211abe1094246848109124ccc4968d1116f242549c68b1d2f364eec714831305e62dcc64b8cab25122e149cf8cbf23660a7c202840d186259149468d33287a2e8c9269695152a517c6409656a71b1094bbc9459124e203427a9010af3f37c4813892b28b21094bcf873704da5664493888d091a4e3449696df2ac55e7e48f977f124237c4813892b00a610942408489067e4934bcc96292f3638a418882f31df258540a4820720521002bcec671137219cabcdc33f00a6109415d828d23655e66212977928b2249c3ff943d1c525e5e15d872b0f0647e2a7cd4f91a455e5648f828f05825a5abc9c91f053a1014b4b579180f247aabc7c57b0af25c92bc6c92b0b6221a48d854db8aba1ae440c94db0f361e7c364932523094d2e39b826d26955e2e493907526955e26adc91869beb01e46fa532992564ca4445892b2652237484e5787911a558abc2c48912755e0e2ba94df265d5b766468cff2c5e327ca5b8cb921e64a9cb6e5781925a12349fd576baed63bf2a94c5752a513fae4958927111a5b7cab1c92713921e7c7969075221d5dfebbf879f0f364c942ba86c910323cf4a6f8f34aa4b249c3cf879b264a15d440c8f3d0e623dc489b53f58f3e1e6c99285751e7a41dc89b5557832a12447e95529aa524cbabbfc5752efe26c42f386c9240a46bc7b85599832e06648bc538da71a249c3ff945929964a14864892b2b324c549c9972f0b62466caab93f52491595ea1196572a495dfe40c85751e7a537c89b55a18d66568490155298c8e15d4a0b90772b494836206920ca7773e44b4693bb2bdd46ee0c191baaedf065423992552af53cee3648f3aaaf71244abd4df18f3a37c41b4835d125a5c8c4954df18f3a37c43ce976f2a5217948609459084a5dfca4194d72ac61cdc13689270ffe1fe47f582791e0e56f27f5d1c527d21d548fc5563aede2484a9485e52efe535c78394832182109482195632ede248421280532a5243042f2977f290615e482194af27d2535c78394590ffe41d414f91a924c24784ade5563924e58a4ade4df1a2f6247a883c9211c12441ab8fc7ff20ea59d2bbec9211c72441abbfc79d2ede2484a9490c100a610948a4949d208652bc223977f124e25ec49597232ef95dfe3ce87ff1ec154a6a94977f0ad2520c2bd85792e3e249c325891f2ede248402992f104da1e74a2c8425067e49346f895811eee24ac8ce88d12e464b9ca82892d24924864b8d82532ac60b0c15d547f925604748478e1923a55c7eb8f977f2ede15a448f89210f3a109492691791e0a535ca2390c2ab7f05240cb812d2c1d430e496848d2b255c7eb8f87ff2a525dbc49080530f3a5164212833f21865dfc2b4891f2ede2484926833f0c965c7c7bb919d0d621aec2bc857b2a52014c3ce84251f6e416c46495bf1c5250f2861c92d091a094c861954f0e560aec0af8755052251fc8fc571faefe15a448f95292ede37c43ff879d28b21094aa7872b23661d54b8f4e399c6238e415d577f8f3a5dfcbb79529293a3fac493879d229237c2bbfd17b123d37c6490962900a61e74212924d2b0224acb91892d091a5df2bbcc89123653fae3ce87ff1ec154a6bb78921088e54a42b49483123e3faca94864b0f3a5de47bb919d2a0a1acc35d86b12de637c27f5c9272c5256f43258f071c5208dca6b892b2aee54e2adec921249a3be48fd80e901064f2a9d3d3a7125937c62b4891f08aa10f422384532ede24849268df123f645e4ade4df19be201e407480831bf648c2adec569123e5dbc490924d067e5de41048f770ffe115421e844700a6516421291fb2b7a24b4924957f2186094c71e8efd02be1cac15d82d11fd60a448fc55bd8c9615e42bd879d084a3edc477905b119256fc7188569123e15eca418fef1c52543477c94d702961724a9693f70cee56f479555bf8ffe1e74a2c82bb2a9e1cac7dd8ff30522420444391f8aef315a448f85790af6520cbb7879d2de65de29d3c12707864e9ab87c64b25ce5c3a748c1e32ed55de622a843d088e114c25284a71242014c2129683067e55a4b0a80eb20665de4325879d1f6e23bc788954f288e1dac3b4967b0b9254b490886731e563a4471d95beaef324b4924957f28a15dde2de9380aa53115421e844708a65dbc49080530f3a10948a4949d2a525ddc495879d2e4554a6325940b24061ae4359891f2a525de4bbe8926aa5324b48a48e912afe0cfc1298dfb1ec20aec3ff9528aefb24b4490957f067e094cb0a82bb2ef7020c7cd5777a93a192c90186b9123e1e744908053067e4934b0a808323f63d843ff9776aef31e74b795777924e08dcbbad6291df15dce75794a2aee3248419f9620a87b1094a1e976d20855b2e64b962f25ba52dc7b596caaedf15d4a155581846e5604bb6c1491df15dae08e908eaed30d748d95767a376060c0c48efca88f20b4a235765a32e274c8ca5763a40626948ce57618d6a))) (q (ReplayFast.packedGroup 6 0x422ea2c8e29046e3c82abed0171a4d53fe495921910ca4ca2a8ed51d2ab13dd640c95af1e795df677e8f9b009a0aea8d4d615123d3c8649387ff2b0156661048fc69edb15e47b64e2bab5e3d629e2c92d1a26405c9e25795a42a24f2876d0c120894c3e2ba930eaf3f4f3c8e9530f8c7a1b249874df19be21ae4bcf8737100615a43f896730f364c9483589b923095e7e6f886b92f3e0d7421290ed12f652bc2b4920313724612876cdf10d725e7c1ae9459084a15a487690c12f2a4c1a876d70121d95e564dc9184aeff020cb0a4df1a8b237c4a41977f0e6e09b449387ff0fe61d548fb577faefe248448f924d2f3e0d74bca82372eda526abcad77f1242247c6f89483249a0cfcbcf835d00a6516421289270ffe5604714976d1d5e5c0478295631ec137c6bbf8921123e2e8c9268a972f3e11cc1ae8df128b25e5439b8e2b04da56648bc976d124e4a1478295bf2c1e046c3ff83e7024247dc6998f211c7a474c3aa888d2ac61fe2790c9270ffe47dc7928d11155a3dfc93f8921241e4d0cbb88b7925522dcc5c2939f2d2a30bca2f8cbf22164a2494580531abe3e849e5956901063ddc0b581571dfa3c845978b411e120b448e392932bae4984aee91a9163a5944446926518723404ba390f12dce57b4bbe90332dc23dd4a0486712c9a423c34994feaefb3f4c3d087550ff15e56bbf8921123e493419f979f06ba014c2128e392f2a08dcb14976d261a3be4b0781212efa3e840ab93cb1c96564c04190a11dfa0a648e357959be25dfc490979f123e5e5425284a7084a014c19f8e39249a11cc1ae9459124e1ffcac08e292afa1094a2c892100a60cfc49387ff2b0238a41ae930d029647849309701202155f6bb6957d21160dec201967d1fa60ba418193cb01d6507ca3a557d884a5e7c1ae89272efe2484926945900a60cfc6f897950ffe5604714976d08e6470421294591242014c19f9581094a129c71c835d07d24fa42018385235259f49308fd323c20c0c7ce957d279604847d0541fa6063f5abb6c14b2ed95c069f491c0ab03249c15d872b0f0647dabcad24d067e0d7402984252f2a58a4ac05795924e1ffca2c8425236650f49f48e292f2d5296aa692079c1a385ca5c51f7a3ee249a9a6cf250c1e3d1abccd1bd262e3f548e954a78d66529aa32d3612925564e145828f2825392e14d82a12825589648f89212c4a51d47259412a60707dc0f98efcaf172484a3a893b040e40eabcfd45912565e7c3d0978b0e6e09b4493888d0ffe1fe43aa91f8af175e7c70e978b2606455c5d189912f3e32fcbbf8921067e261c64087a119fe24ac5568f7f24fe4aa488580531be2357c212891f152e483cb1497711f3a2de49a18f050292564c5b992fd25122e1469991c12cf64e7c58e828d18624a34b4a94230576517caee830505d20c0c9499651192e32ac74f8c39253a43c49fe95f128c95e2ebcf977f12425164bc59799123e4d3492f8369240d4d36bcf82e51c5a50f2bccc2e51c5a5c44a1e578b92565164493888d2f161094a2c977f1242014cbcf892b124e223419f87ff2f2e0c0c71c82e50f4238b4bcc925f06ee115c21f90a7269a3abc0a591e12796030405e94a49ea352bca05534b824a077abcfc92b2efe2484a2c979f0e6e09b4493888d0ffe47e49a5891f249a45e478295630eaa1fe2bcfd79f0d7215a48bd879b0f3e41ac99289b923095e7ebcf930322ae5dfc490833f174632fc2528991094e33fc4958aad1efe49fc954910b00a637c46af8425123e2a5c9079629249a5dc45bc8f511c52094c1598ef9125a34447828149032e425497e94d71a66470458e829f052e0a7420293bb284630c45b98b6f2aba4a245c291432ca23e1cb4a8c3928be43c494995ed2f2a2584b80977f12420cfc6f894591eee081ca0f932f1e261924179969b264a3f4ca0590c92dfe44eab80d615062a0bd41888c97235a3f4cb2695d508da5a1449d910503fa4af489d926d038a2d92bcac405052e248448f9629249a38a477c81972cfa5e4c2368fd29ea35e7c981977f1242247c9269629067e2644029842505760a347a8979f26065dfc490833f084a014c15d829118622e8c48f977116f22ab47bf927f2552442c25284a7057e0b04aea92871f0e264414694af05860a3c145892b241e2a5c8ab8e39197e33fc6f88d5f1e0e3204bca940b227601e47cd96931a662c749dd942316e62dbcaae8b8522865944b4a8c3928be43c494995ed2be2507cb808961237611b480f5701abaa247c4908d5f28265894b80901e9ea33be40a491c0a6872c749dd56ffa602436280fc481203e3f4c68881af2ada2d94b7f541f9eee081c997941f2b725a9aabfc92d091a55fabcad48329ae5b7cbca5303a60624aabc5d0ed123d4c0e21294592efe2484029833f124e22343ff979704a624b4b6f9563260659eabb8c92100a60824bb85797af2e249a8ddd59b2376507280fc47f024e0f3c1dd4e2faa964826361919ca35b03bc789578d9a664402bcac92d123e12944c884a705160a3cbca941308fe3e8409383cf29255cce0939492a9e753ccb99579f92565dfc49094592f3e0ddcbc6826d22f2249c3ff934b249a247abc6d79f06d2497cbbf892128b25e348d69711240d3a56b6f8efaa40f24b449596df22f624ac97e85690d721e7c79692072b5e4c942768e951ee5) (q (ReplayFast.packedGroup 6 0x14cb5f8f4caf1f5e3c2f285e7084a5e0c796835d2182526c49394af06fe439c92488232cf5536e3ff8f60adef247cb7b8fcea1cf439cbc784252f060d74860949b124e52bc9f494daa1cf15d4364932eaf1f5e0c1ae84252f1e439c21295870d665d8c4908053233a5e3c9a692030af25344bc1835d26224c4c8e0837f2491439e9688926a62315e498b8f2d2622535abc7d5872ec2247c359976312425e0c1ae8df10292052cb7c5587af060d7421295872f1e561cbaf9137123e439c3ff9783106a20c41ae8df12ad25e0c1ae84250af215ec98991c106fe4922ab4d32f2ad22094a4d95631ec155a67bb87ff06ba109449695bf2ad23d82bc7d2d1124d55a649689210f424f947579569278212348428fa0ab0f5d7c89b891f124237c4bc1835d0292052cb7c50e7af060d746f8842521ce4fa48e0814b02925d7c48f91372df22482873d1371242014cbc1835d084a439cac3978f094a129c89b89212f0611cc6f895050d72247c8ab90e72f060d7421292d1226e536a8abc927081258a4b209680ab0f467490185790af64d3498b94d71e5a4c449688926aebf1ae4baf575d8ad24c1a988c7ff20ea4c443b487f8a69b3ddc9a654db8df61ffc8878921084a3b0c76682532a1a24b4b6f95632cf5439e6f8978306ba44dc490814b0292439c90185692df2247a873c149029644dc490978306ba37c435c96f9123d5a06493912b2b36423c8ad811d2d015e3ebc1847306ba37c4212978f0f3a411446888c72dc2052c0a490e71f3a11a2873c19921cd5e3ebc18425208a5e0c1ae814b02924a146f8978306ba066487351e1814a4782b68c6c92da15e0ebc189312f1e200c2b4879d1ec15e3e49597832f1e536cbae925f1d615d76490833f084a014c48f975d125a094c15d82bd058624c432588d11d621e74414882b232e535cb70949d2a86561cb0a54dbaf0624c42ba942aa86707f449d578392561094bc79783123e50cca6d892100a60cfc8ab85690d725b7ca7785e71e5a45eaa6dd78329b6247a80dc19516f1455e496836904a61234abf82bb1c3a58eab91c79d2e4550f674f929ca8675e0c48f879322f55c463c9917aaf075e3c906892b1be21094bc1892100a658a4b88833f249a439c0a490c3032e50ccbc1892b084a37c4bc789212e224934b1490e721863c1497e94d6a86750cca1e84a7197e4bf48e08b1d27d2455c7bb86c72c2a382480d80831f3647ec15d824705ea0c0c77e96a7031240a28abcaad1efe4eecbb88b7924fe4aa45b98b85273e442c9448ba32d2a4a2c4098c97125634cc408876d0eaa205c3b589c7212a248419f920f00a6455c67f932f0c96192431e8f711abe4c945b29323230a3dcc61886b90d761ac42fc945f152e40ac90d9293284642048a8955d24da3c5cb2892bd283a30e488282bb21e25a1412995ed1c7150f66db943ca86737c44909711249a58a487381491e0a0cfc02984251e7a537c39a872b265e3cb47bb86c70fea585470492df010650ccbd8541d8582248419f8053283a51d40fe820723765decb0a57b19f363bf412382baaf072064bc157afa5465b72a94c405058244aabc1c5750d925e0c79e520d894a483284ec92b0b5a209484e559b857a0b0cacd51179a4a53e488b5525841e4432a7fc6c929fd5e3e4958927111a1ffc37d84252f1e249ca9286c92a515e3e4908ec31d9a094c49696df2ac65e3c7b04ec380a60cfcbcb54ad971a2e3c87a927703e20b34a5650b7926224ac37d90b728ae3b0c410884b2a1a40228d3c6bb234d53fe324932ea65324ac99488db29fd3fae49589270df63faaacdd3032b355eb6245834522195eae9e6861c9dbf1cdc1368edf0ff13df63118608a69f249c37d88d129f64d3c27792e71d794d469a88926adab4c34b6a552191c25482a2dc55d152d4f2e986960eaf4f1724a814df1a8b237c449897a70e6e09b4493879d0ffe1fe43aa91f6af4f37c4bd3925f1d6224ac1aa917712593f0649886451f815486495888d2a415c9649387ff111a443cb92508b9262191446b97649beb426c6fa8efc9c733444b26525583224952790c0792461511677c90bb24a95e9e6f889312f4e43042f385e5288a3c84bae9177125620b4a4d967b124d3c8621297a7295e26c46f89459125a094c79089310aea41b2790c92100a60cfc15d828d1e415ea640684f52021466649888d123315e9e6f889310c961094bd397a91242014c19f8e392eba45dc495882f105a422ca6b949d27965854a2d891ea7970224bb6967b2936249aa2dc6b928b538e62128921067e014c71c8df11262192ca2c892d04a645ec48f93cb1242014c19f892d22f6247c12989310c9610944688f7d1d62465c41496e12cf6535caa18927293a5dfcbbe53cb92564f048458fa12de25db479096292efa3be4041911d2d3e4f2abd4cdf11262192c89b57a79be21e744984f7daa7220ac7be95769fd324ac44685ad10563fa2a7ec9310c9653f2bd2c92d0262524aa2dd45b24055e8e0c38efcacaf078cb2b57a1aa8e4b9ab2bc1e52141469e40591a6af37040c0848efca71b0f441e5893aa4d724c4322926aacbf52dcb2f8cb2ac9730e48788c532be24a3c65195ed2546592a8d3c8cd234d443e4938731221d407e0938fa0adff5afc8c8569b9f42392aa0fc6b90aba48cab3ec921233a5db47bb80892c29) (ReplayFast.packedGroup 6 0xf0c1e08fa1084a52bca41954f24b2094cbbe5311a2563e6ca97931103fa07fca985683a9065c0449080532d065602bc5c93111a25e2aac0cb652e022ab47bf927f25522dc44908569123e483c54b934316da2e1c8a19283251230bc94689270ffe15ec2bc80532dee24c43ce8cbf1aba5e0c6f8842516f2192c8cc90071a0224b46899017067e094cac082bb29d6557439587830dea325c6998b1d28465a8493693891f2e4aeca2f8c39252643c4af6964d2dce2e8c95e5389a86e3b2c7849389215256dab80c5752dee50ac498518f9d2237d2bbed3112ef9566eaea82c72959455e7d4930124015e2e9739194adef1094bc1835d2dee249c20494af2f16247c2b486b929dd5a063d0879d2aad5bdebc5891f0d725bdc2b494eeadef179c2f28f2d2ded5e2ebc5863d2d022484bc1847322ae5e2cadc835d1be21094acd978b0c8e5e0c8ab835d084a1ffc83b918f0f421fe43f894d70dde4b443aa91f6a31f5e0c8ab835d084a4b44bc595b90c965e0c2399745125a5a041ae918f094e3f4c83b842522ae5c043ff86490c8e40a4490833f0ffe014cbc18df1084a520c2bd94d71e5a1bbc7618ecd2e4a091c1888f16a0531fcc3f8879b1e5a4c943b69322ab37249c2049629241a44ac20084a72b36423c08d96f8a7eb046c8475681a2ae5e0c1ae84252d0215d440c93f4ad034b4449351578292052c7ce91571be25e0c860978b2d02455c6f897832f16430431e9028ad0318f44908927081244acb409505241a11cc15e82c32b720d74325864729de463ca6b84a71e0e566c9a6976aa05315d4a059681924e483423984092b720d74b4084a70c96463a8abd783029643048ab9029124205241ae8df12df140a62ba94eea2af05240a5978306ba37c48ab978b0d3e20649fa5157adf224829fac7ff27ea1fd2bc5d78306ba5e2cbc1835d22ae40a43d0978f290644d4a4d94db124d5e3e81487a12f060d74212978f2cfa1794a57949b27d2249c3ff94db0af2535c83a86ef0ff21d548fc567daf1e5e0c1ae84252cfa5e3c81491570d66561c49080532f060d7421297012dfe561c19f8920adff5bfc87380d71d12441ab3ed2d1124d5e2e48f86b90ad25d7490185e70bca526c79696f7124d3a2681992390ffe014c21294e106060aec15e8ec30dde535c7448f051f395e3e814814b02923e72a94c3d707b651d2814d1570d665e0c1ae84252052249c20494af1f0a40a44938df12f06102489582c3057a10941ae94af2a52455c35995871242014cbc7978b2052249c6f89783081244ac212835d295e54a48ab86b32b0e5e3c8ce8f772cfa0afc16182bd08122484029835d084a0d1415891fd2eda5bcca9f92970306553470691c8af17100425384a5233a5d847bb978b27ee449c7d091fd0562439abc5c2bf1242014c23592972f1651d46f78f9b1c2e060cae891d69bdf37bc889954d26c5449e490962900a610949fb8f372de63be4aa691269c1b383470391d6ade724847d08efd00fa40ea883c92100a61094aa69106a7ef385c8ea8e0f2ba3381c0c0567d9242014cb1f967ca053455c35994d12052520cae85029a052455cac389212f061acc029978f06ba37c421293f72de655347de84252f060d74814978f2b0e455c35984731242534471f903327ee5c0491c87ff00a637c42f290ed264a526c83a8f2f2c813ef68ce90e71eee03b407791071c123ef412382bb2d1e390424084892089574690185e51e5a536a822d3cf2b6d3cbe3778f2f23c15bce3c996f2abf703b4077941d1f414fdebc1958712420d746f8814b02925be271fc92100a65e0c6f896152dfe083c2f28e3f1e5a5bca814d587067e2482a0ec11d23ea47541ee93cea2af561c490978f2f060d746f8842508e6455ca0e902927ee5074afd948329c157eeafd842522ae5e0c1ae9701205250743d095871242014cbc78df106060aec3958783208a1ffc1ae84251e0a52c4b3d84090dde3b0a822d6f925e241148f053f7924e1024a9f94af080244ac7cd975f01d23ccca419310a08b49848d255fba0525074ac389212f0611cc029978f06ba37c421296151eee083c99794831e2e55744c382472bf60aea814d587067e2482a0ed58712425e0cbc7835d1be250748ab958712425e0c2398b652f1e0d746f887ff20524114253872b2aba325cb1f8e3f2066020c9fb94831d5e3d8479e8f050f361e7c3b695d11e594fde5568f7f24fe4aa45b8977116f22e1439587ff084a0d74b80910b251224845d18cbf00a63404b2093f725e24784b378c2f163a49847c393bb22ba3b445b6939f0f061e043aa8ecb17025a5415d96670ff22e5ca2f82530f3a59446888d5f190234ccb25541d924e1024b1494b12df156f6437921aac9f593c77c564186ba58fcbb884a5094e11cc49080532df25904ade941d2962583cb5396e108063c94a3a96d70cdd38fe4908053084a58547bb932f29063c5c12383211c7e0aeaa0ed63f2b7a59047e94f17924258546e3820701de03ac7d0811d23ea475479093cea08b10948ab90452f0555763c996f2a053561c19f89209c2f385c70681809e430f7472e8e5b07b63e847908efca2af5e0cac3892106ba37c40a581492df155a67db952ca6232484a97950521cd4d360a4814b2eda593e9868eaf2c9d5d8e2d79718ab0f15d4364932ea37b20bc8de50e79242)))) (q (q (ReplayFast.packedGroup 6 0x54bc72d8e551c9a50ca83dcf07124a191435994d111ae4cbc83d8efb0a5648e4ac38fd50b6a536aac3c65b0cad59f67ea94db925608dc79b578f81463b12bb5d2ab2d953b3632589249e2f2494325845508a624a44c8892529063b14b41891f2c5210f478b88ad11a2235c4958ecd125615e47838271046e4c94a6b8f371faa54b497a892c9d9b3be48fd811b21993c5e22a84532a6224a44c8892529063b14b41891f2c52111c25284a71e2e24942bc8575290615ec48f962901d24da46f991131b8e54147228dd32c2624b47118ecd1df13c5e8fd8ef91f4e4c5e2bc857b262e58cc6e9892cae4b4c5c8fe4ecd9d9a4c5e78382371c52535c495957710564c5a711c92d083a052409694932972396c72b8e2312753b3677c8fa72c654ea67db92e7125a4ea48414ec383fa07c40e65733925a3bf48549732a05332d4a5b564da23e530a9c4d5af28d55e7e3ff8f609cbf397c49580eb01de3794bcf4ee7924a15d48b98591265d4d2e0f1934aa29b4b7c7b054d9a9b254146fd575fa00252528bec9250ad245f4baf865322994846b418924a09b24b482692111dce225c49e558185ea371aa98c79d1251526e4908eaf29355dfe8ce8f851eee3ca2a4dcef9009e3ca2b3cc1e303ca59e416a82dd1df95df6098820903bd4c462bd857924a73edc77d8fdb24a55a0e3ce917aa6d301f49b452ed91a64b9c46356f181060224b78539ba7362482b9bc92101d25cdab68d5472e1d532649289290f3a3d842ba89210af2114c78291fb2b5e535c7f1967524765322822c9250af615e4973857512421e7422984471e0a47eca6b8dff0de63baab78d1fb1df14d663658fbaa2c7171c9b950ab911642aa9eacd111a0e345c9ea8d2d22c55dd69269774af075e0c49856818f3a5a0449850e5924e1cac87253a796da2e1c9cf56ef925a2274b7755f984a248da8ffd45923fd4d261299574a0173c9432589212c563e8477e8dc7009240cc7948f77233a19bc47288eb2a954f7e9ef94b8a4c73e2493f8b372d1a2dbc931900b20c95766496825106d65762a3dc25128f53b7e695940da2025032b7cc9310f3a4652b98d2672e6158ae49080e92c553c7678e8d22acb3325cb2c570192422ab49078f8ca88b45b4a2255718d124b92b6ac92f06aa10748e25795985e572a913ce510f3a1234913531b92521e7c98d4e0f86d24bdabd1cb41168645bc49193c32f45381e7038e0f297155ce49888ed2ae55cf6b9e892ea237446cbca5563915622b482650c3924242a49b08049040e03e47a64feb9ec21fe46f8c73329ad4aee54b891f12422ab49079460ac8f344cb23892ca157200485555e3ab7244f2832cf8924fe2cdcb46927320ca5a845b2926724d2578c95d52d1ab724cbaa90d52112555ade24682532d6e45e2b7bd6f704da249c39b92d1229250544988df106ba0da47f5892c9be35bdc13b827904da249c39b92d1282a24c48a4879f0f364c943d087ff1be2430cab196d507ce53bc35c891f2ae25c04b7c84ef216e52c2ab8c9272ae22482ab1c92712561bec44696df2ac5430eb7b827704f209b4493873725a25054498930d22921e7c3cd93250f263cf492c87a1084a24b4861848d04a645e47e9967108e6248449591370df622343239562a16f249c44694faa5a315e42bd92d124be42dc49691772dee15a448f8575124209e492690a6a5a35bdc2ba89210ad2247c2bd857904f237c4968879d1dbe3edc9a4864b22ee57acb7c8f050236535c9d19252a16f0da41aa893112561e74325978aa6935bdc2bd826d124e4d2485b4edfadee4b443ce8edf24b215d449080530ad2247c2bd857904da249c3ff82790e6e37c4212892d2bf2192c9d382532f164b4c9ac8569123e15d449094832de202249cc80e901da03bc8c890a9041e41129acd1791e0a535c377875523ed57e649387ff12561bec3aa91f6a5a35bdc2ba89210ad2247c2bd827704f21cdc6f88931261a5c049689349250a5be41f38f05296257e4a6b5349adee37c413c857b0aea24842b4891f2e023b7c13689270ffe1cdc49586fb0eaa47da968d6f71be209e42ba89210ad2247c49893a7884a430cb7c5783891e3f4ab80cf2d1e0a5be2b7bd6f72e025e0c92f8fc0af075bdc49897012f061e748455783adee24c4b8086452f0610949d3913525a24e9cb7b89312e021914359934926b25c049d386b32dee24c43ce96d125da179483953599242014ca4e833f2c2a40cc3ce935920f641ca968d2d1124d439e8548249239d4e9e9d38569123d4e9ea41892d2dee24c4b8086450d665e0c21295c70aea126449093a7210a014c19f82531f420aec8e792d31e9a439c6e38207041e52bc04193cf059a42a2b80d6f72f065c0492f835522ee24b2b80d6f712625c044909683293a014c3ce97831be2192c988892708125df4bb293ff29360474983891f22563e6c15a977eaefb5e0c988892708125bdc498970112425a0ca4e80530f3a37c42128f6122f64b7c48f91b9057a0ad4b0a93c101064282988d6f712625a0c3959414a33304741e191d4ad075bdcbc1968324be0d548bb892cad071094bc19683081252bc2b4891f0af615e4a41970112425bdc498879d1be2192c8cc90072b6e24b41e083bf07863e849888569123e5c0449097832dee15ec498879d0af2192c803892d2d0610246f891992b6e) (q (ReplayFast.packedGroup 6 0x129c91b881327522494b7b92371a663d843e08ed524823d6447888132a8e5e7c6188ba31f164aa4b418a971f124eec5b9891f241e50ac556942316de2e1c8a1969528be442c9448f87188a31449478e9f0c964cbc3638b2f0d961b0c3db8cab197e47f483d8233046e57ec5b296a119fe4b9cb7a96511d3a344ca9b908318721f545bc90f1189a1d1c93695f118b64a7cb4293fd1916329465b90f326ca346c9589369257e4b0c9639509296e341468b8d2d2202410480796651ed2445c69353a9ade247bc19291fb02920cec6dc8dc101d248c40f79303209742bc8255369a5764af4a1b97a2a3df114c22a8ef92de23abc8f74ec5a1623c5c492892913225a0c48f953108a610f42238455094a129c2bd94830aea15e43258ec526d24ea48589301124a24a44c896832906247c76280e9222615e42ba857b1e2e58a4a988453087a111c22a84a5094e020cb158de32462496419d8f05208a38847f5892b0f7e494c496812d28c94ea691b881311e25c3c9809683123e03a48899629010658ac918833b1c424ea446387c11fd606c47829725a9b63be2762d0b112522644229843d088e11548fd89250c96520c9809683123e58a476293012c52378a762cec51df23e9cb924de38c9615e4a41857b1d8a3be4783825129ae4c9449697232cfa55a2858cf17124a24a44c88c812a622c74229843d088e115425284a721623c1c138864b1bc624a48588f17124a2644a988453088e3b349d78e771ec22344b7a964d2bf224b29d7d53113222494494844721623b349978f1708a64ebcaa3923704a25c8c49653af91a23c1c9738efb118e199c8244de3a9b657ec2bc93251e0e535c2bc857b125608dc7ea956925ea24b2afdc9252dee5a0c48f892b046e10248ed827123fa38dcafd8fef29b634043258cab1f164aa48858a971f124eec5b99289241e31145d18cbf293a5e7c7b0907b265e30c489592df16ca3e1c85a8de3274e2db403c938b286e5a545bc942b0d8e517c5c08aad165e2e5c94894232ca23a7c9368c39257a43c462692bf2be257cc94f8c8b27fa329465b90f326ca4ebc0d8808324614ebe556938b16f250dc72a8b65241e311465f93af27423c849f0893b2586391c16d92c7063e5854a848813224a52dc69987711a0a44c468e93c923824ac4880815520822d0480792812cca4f54966957d1ed13b3678394d720923c94b91892d04a24bda858c9292162234449289912d06247cb148ecd1e2e54c42298447094e493477c976d1e0a47ec07480792dea24b420e94c92c9a5bc4918831f03de07dc8229259067642bc899564da5c21facb2650b1924a24a4b41891f2c5210f449590b11256249449489912d06247cb14845323fe42cc492892913225a0c48f91ff01d236e4a2c892b081258a47668f172a62114c21e8447094a129c03c964f269a3c1408d931123a65934b7892311e420c7c0f792590676412a859c92d2b7e593a858cf370236493477c504ba09644ca8ffd1fb124a24a4b41891f2c52493477c4f17924a24a4b41891f2c523c5c6fc91fb23fe3c5c6fc9301124a24a44c89683123e54c422390b128b238ec11b8e29216624ac3f187e10fbe2344a0c931904e23c1c2bd9009262d4c66325932f0d861b2cb7a892d25ee420c0938efd1f5a4c6478488852042466a858c99108a609c48fe8f171bf224944949683123e54c421e8447094a129c4ab90b125be0cdc05f80b51ec215d4bc7892b29b654fc20481b723b6396c711912b1caa52f4b62893aa1633c5c492892913225a0c48f895708a609c48fe8e351bf254c421e8447094e42c4a41978f125654fcafd90b91df942c678b892512522644b4184532a6210f425284a72f3e42c449289912d06247c22982712a6202cca8a9433125542c6a1990b0a3ff01dc77c4e23aa9e4964ac0578f9e0e15ec804827111a24c5a78bc92512522644b41891f190254c458e8453087a111c22a84a5094e3c5cbcf8f6125be5e3c711827120f647fc4b094a104e23c1c49282371c5224ac67f864b265e234471d89252f3e30c45d18f8b25525bdcb418a971f124eec5b98b65274e5a54a2f910b25123e1c6228c51251e3a7c7b092df293a247c9078cbf28565bd43638aad125a344ca9b92f721062cbca11841d2bba049c72d9651187243c462695f129b24c94a578d332cfe101414e828d227631640fe9685288242bcb4e8c8b1e124f0c0248e45253e3294a1294612c2a4ff495f82fd2556561aa50d1fd1c6a52841388dfb286602dca8a892aa9435284a19953ea3ff09c44928f6125be5e7cb41891f216223448ff8e292dea24b497b9083083a049c72d94512f263d4488951ffa8662492711cf17124a24a44c89683123e58a4766932f2a623d84a4e843d088e115425284a71df25db48fd86c70d861b2c1988327065a37fc48f89251c46534446b91ff11ae1acc40087fd25be247c7ea811b1c0206f4495913b2dea45844969493083a448472b893b0316180c442936d1f5a400c43e911aa3ff4c7c0e9892d03fa5c8c6e990af0a5647fc8fa4e239bf64334711811b2e4624aaa50c2712a6224944948f6125be5e7ca4e9683123e3bf4a509613008201246f191dd1bd24092ac3d2c32d955366492920329b2528477e543384e247f446896f504a224b2858c271123e24aca6d8409046e047485891db2256) (ReplayFast.packedGroup 6 0x396e49294830ad24eec491952f2a0a584ab64d3bb1246584c5d18b1d27762cb4491916f124a15a454b8575155a247c90794231d8a3d2c6188c3908aa111c229954d257644149268c971f164aa459b968d16e62dbc5c391432d2a4054878910b25124a2c629928f2bda249c2bc85e1087a32fc4c895052e3647ec7d396c92b5e34cc72d952d125a094c20d963b24920aec0259470aa5b320462295f1257e328caf992a325ba43cc79396372a7654b2b64cf4b124e24942b4891f08aa111c22993bb124624b4aa6924d2a0a5c6c8fd8fa71862520ca98843d1746129425389912d665b2496f8eeb1c463bf4125923728e244a41f191cead935acc2b495052e361a7435d8b1d165a248c8b78a970aea2ab448f920f28463b1461c92bb220a2d9464b8f8b25522cdcb468b7316de2e1c8a19695202a43c488592892516314c94795ed197e1fe4b6490df1c224c046998c812be2328c95195cb190236ec64b8d13125a022ca3e8e9103c604a4622892b19fe077c95f90a32d264ff410292ab2b85572e5bc926f228a57cc96e90f31e4e5b2c468953b2b965062b64c8170ad2247c9078575155a2a5c6408b1d1f164aa4491916f165a2cdcb468b7328462dbc5c391432d2a3b1480a8c3921e257c488592892516314c94795ed192e328c95191051a2624b42f0963721d64234b428cb7191643cc64f8f27196652dc7bd8d1b256234ccb7e94e7258a4b0cb6492bf16f251f462256c9924645bc5968b1d258649bc95f9151188a1db4993552da1d64b0cb654e5baa76396a711c91f008203ac8f34eebaa0a15a448f8dbb1c224c0472d869f0d3a1ac435d85790af6248c2f088d125ce54ec46394d720061bcc44c90d91dd65524a0056f191325522ae5c6f329ad3d2e49693bb124624942b4891f241e15d4a4185e12a62114c21e844708aa129425389910ffe1cacaae96b32cea55347a5924d0c96584c36395050d761ac4b8d91fb1f4e572c819808b2de2541470893011c455bc6b7889231f42514412594772a5a3feab78ce4b22264bd498096f1214a00fc495941308120cdc1498fc92b6e36f402293612d92387c8e355cb8ad25414b8d891f249a15d4a4194532d8638449808e229e972c747c592a9124645bc5968b372d1a2dcc4928569152e15d4556942316de2e1c8a1910b25122e8cb4a928b228230bca2f92931d8a30e487895ed1a66557464b8447197e264495d96e72dc6328c95192dd21e63c9c7a5888d2d96572c9fd96130d8e3c947f04f4b997e1ffc39589252aba54c4aa789230af615e469985750ad22e8c596916f163a4aec6178a97155a508c7628c392dce325c7c592a9166e5a345b98b6f170e450cb4a945f21e25b8c65192dd22164a249459141252657b495190f31e4e3d2c6178d13125a1d443b591f72b961bec4958d01202e5daa7a5c44713223d2c617892512461784ae5876d0eaa4fecb0986c7234a3c94a4b4f4bad964b9ca9889252a9e1cac3ff857b11a21bec8fb874b2a1a535c8048f4b2e5d54b63128f569c47429472dc92b081251fab61d0c52d864e6ab65cc9725ba43cc689892d1a024d9468d892b2562405cb6554978bf21872762d2632ca14eeea988b1d1f164aa48858453087a111c22a8ba3124a32fc25284a7132224a464096f7188a5a0c48f8a97241e3e249dd8b7325123b144938c2f2f3e553c39591412ba655747c394830af2496494a8aad192e58ac74f942323f62dbc5c391432d2a517c6288c672be2328c95194971cb6388c32592590af2520c2bd89272e46374c7db944711ae535c992952d1faa3cac72f85c9124e511c992903301165e9a72fced51b8e03b472f4e23925a344c20e824b2f46393480b93c12e663e840248e231b8e5b2481a8cab2de22de4aee8cb7200259448798c391e4e34cc62692ab2d0a322c64f8cb3296e3dec68d96fd29ce4b14ae59741165e05ac0ae949326ae471c1df96249cb7264425384a508aa111c21e84532a6224a47629497124a249cbcf94832aba574cb41891f2a9e4964b1591fb0af215ec18c90332de2022c72d944729ae4c94abb97a69cb7013c91b892d25ee420c0938e431cb65144a3896c92002081c0ab963d238d393649489270ffe24ac468888d2b9258d49a7563d9caa58f2a4bc925124e5e7ca41955d2ba65a0c48f954f24b258ac40885790af61cac3ff8f0729ae4c947f494971c9a3fa4ae98e351c520944711892d01de03b47d097232839393618c95772066022cbd3892d25ee420c84297332186049ca2880491c9a3d3480581571fba3b92a4bc64b1022205c92c8ed5292e48dca69903304a224b46e98fb70b9223bc466866f0d8641327eed161238d5e9e32589270ffe374c7db97a711de55a4bbb8fdd119223343398f2b0d864204349888721c93b164949531132224947628f1719022c74229843d088e115425284a7275242c4128892d2e4657ea858c925125242c49809683123e58a48f791fb1b824ea47f78929216254c44c889251d8a3d843e087bf26023c5cb41891f2c52114c2238455094a129cb7891ef1e0a47ec0a48db901d248c40f793031daa412c45892f911e223bcb07831f125a524c90c833b2719412e7b087b721f23a743ea831f0676412a76ad25910260c7a9d4c929216254c44c889251d8a4c0478b9683123e58a46408b1d08a610f42238455094a))) (q (ReplayFast.packedGroup 6 0x47a68f4916526395b6eb6d9474a24344840938efc9e2f3edcab9578b92621e8cbc5504d925a0d5420e93c112424214b998fa11fbb0124794500b8b965eaa7a6d25f25f55076498879d2f1538d63138f56ac7b34444248d12a7c724b41aa93e2ac4b13ac27d8f72a71f501c9c754c3ad5643aa865d0cb1ce639c4a615357853a44eaa25d68528961e2462c50cb8af62492991c5e72645557e95193fd25563204494956d25665a14807955f24f6424486554939e4a04c433755dd911a5cfa837d06f24295e9e7d39060aaa35b8424695509cbf1bd43a254978d8e415abb5c92f083a0da48e24e1f9fb624c2bc2c4812f094b3e4968253259d59de7c49676ab871e7449455cb923e3abca975129925655bc4bd9198a00745fc901920512463ddc02990c11e8d5bc620d892eadfb1574297880d0b3213d435c8584a22311cc8888930a56316c44408846aa5b497c1ae8369125624b4468879d20b62492ab8d2a9163a3e2aad5c9212b56247a931d48301553f1e2488fc6a69f4d3c4955731ae6241928b1ce7322c55dbebb78930a8371e64a0d52699ef249a29e9c19527a53de67bc9262aad339ccab44ec59ef23b12abdd57b12615d4e7439752ae2f1e74b8b570dae1a24c2778cef12ae146f632891bcab3356644914e0f9c1e24b28ccd199125553fea7f8924aaaf555c49856a7ad4e24c279dcf3b1241507ea0f8924aec35d8449255bf86e656fab8dc5692e355726ae48928af335e644924eeb918a24c27d2c5eb1f49469e44991a6a4ab0d8492a54efa9de2492a23c7a3288d58163cc9604aa1b39d4a864f399e7232aab1dcdbd1b725e8ab55cdc31b7e5e8ab21d64312415aee4958d012d755ba6b748920a9230824a4892feacd759ac0ef5401a8021f92b7dd6fb124d4b86a2c9418a0a75db482955a1ab422492878c8db11ba24f28a1c6b91fbd38569e68f56a24344846ed8e14aecb5d9449851fb8e6e3d8c97d56c9924a37ce99295a0ad3324b48e7896f23953ce679c8caca347191446991a29baf375cb4c81012151487e49185c52c1217d490f54278b56509a6ffcdff1be6077a6edd1211bb63d1abbfc57510323cf2bccd185136e3cd2a18d43112614e8e1289242aa0f1784a8356c3924a1914a6895a09fc724c43d39431a9fa2744a1856f991a25be272dc92f02920ddc88c5061925e10241ae92fa9ca7394c77c4edb92420cfc8c94ebd9d7a3b6c8d555319b6e36c47ce849106314f9e44893e69e9717bc4925677965a248c58e916f2ced5506aa09224a9830bbc65553bb924a4eec4908575285546f62f291bc9f8f248caec976d124624b420e81311f8e44b4a6291211c325302adec8972b79439e49690e71df9550e49682532a854eee49293bb12463d2ca98864b124954c6363932e9e9724949dd89231e96537449495310bc241847d294d7288e249c97e892b0812264421e931128b254fc78385792b5e15a448f85752906114c2238e5b249a52c47d38ef9216a4b7ca338fe32d853e963288fa4a0c324a49dd89231e9624942bd85791f6e1784a988453087a111c22a89911faa41849d186510b5a171c79b892b12f65e644928455088e10f4229953127763d2c49490610ad23f549d185ab0b5a3cdca418e3d123e3cac70c8fa12b26536c49185c70ca23c142ba85e11cb6493477e8ef9008201148e3977f0c4e1a747ab53a3a9ae4e8c98850618ad2247c2bc8575290615ec49189270ffe1cacaae94472cea3934a6b900929ba16ac79590611d2207d4363942ea0c352149cd8f77224a41827a5c9291e96249cb6491fb17462c747c592a92776248c8b78b2d166e5a345b989250ad2247c9078a970aea2ab4a118b6f170e450cb4a8ec5202a30c461c90f122164a249458c53251e57b421e899125c1545e1199516a2af24ac77e82391f914b868a98c31124e344c49689250ad215e42ba857b124617848b78b2d174632fcb09954d2c6e5c3ca8292bb125634048828409202e55bc87592e10812247c3c994830aea5c6c4908f9b2256516411c90a11f423bf496f91131e12455a970d685188a5b8c95f929f25864ff464692ab194a32dc87993651a3634ac64092c7196652dc68293c52212410480796651a663da28fdc7371fc64b7c138827307ce24942b4891f2906114c4c891fb01d2593ca098f0505064b84a5851fb924a15a448f91fb249a3e9ab64cba3163a4eec596892322de24942b48a970aea2ab448f920f28463b147a58c3118725b2419f8c45189a264422a8447087a114ca9889271cb65aacb428c971f164aa459b968d16e62dbc5c391432d2a405487896e319464b7488592892516314c94795ed254632fc8798f272c763bac95d92bf258654b44c88455088e10f4229953127763d2c49396c91cb65aac618833f188a24942ba856917462cb4491916f163a58ec77592bb257e4b0c54b8aad123e483ca118ec518723134b428c971f164aa459b968d16e62dbc5c391432d2a405487896e319464b7488592892516314c94795ed254632fc8798f27190232fc64b89250af215ec49185e1258a192cb0996372a761aecad796b30d6234cc64b92dd21e658bca5b8f7b1a26346c958892d12465b2cb7e88d125ce539c46390912de2400a775c9250c8a4b62b55c923124a316462d96ab21ae584caa68eeaac7724949dd86c7124554b665f8d332d95) (q (ReplayFast.packedGroup 6 0x547abcad795124d4d9e680929f27fa4d9cb5d52eba2264bac905522192462274910560ba4b2371ab3ec051206946f60ca8e90a623248c44e95491eaa3bfa8b1c36729615c5eb8b857512415c5eb8b892e9e23471c77e4e199c32423ab8bc9292e2e3c442b4891f0f3a458c788924d0f3a58a4b9185790af6374c853892b219210249888f050b9246f4b3e8ef8a2c723bc32589230b961b1c8f79723125610241ae857b0af2374c46488cd21923edc9ac889d22c6535c6f8960b2d661784b9051639246227432585cb0d8e47bc4958e7b22c617ac7ea90ef27560f148e95311a9ae4c44783945929623be2788d7172776192c4779483124e1ffc8d38f11249a54b49fb879d0aea5c8c2bc857b1ba624ac7db90c91192511c9ac872b29ae4c942e491bd2eee5d3c7ea91f728b24ffc8ea93e9080e100c8728f0b23de3ddc36389232c7203b407796db2f0a4432b1ccf0529363ca4b1980492c7144362118341221958e6b1c904ea7ef1cdc493952d0ffe469cb8b864b11de4fdc7398e772dbe20bc2e491bd1fd21794bbb8fd508e61e746e993592a9e2324ba791f728b24ffc8ea93e921ca46948f785f70d8656f484053f7924e511ca6b4f118ad2247aa84d2c72a11402e44e86c720154146491889d1e7d5c5eb8b882d105e535ab8bc79d2e2e432482d5717ae2e0d74b91892aae2f520c9dd8195092211a417182e50aea5c5c4958569123e414449185cb0d8e23bc788857b0af2192c44e93f7124622742e586c7032a15a448f892b1d2215ec2bc85750116192c47794830812472448f93bb032a124423482e505c60b9c9c5892b0812247c0ca8e9120b6248c2e58f2b1b7a08e487b91db07be558a795c9230b961b1c92c891f0c963e8477e804128264b7ca338feb0e663c148b185eb1df23cac84b81d51e5147268e48ff5224a588482c81d527323cac8ab8ff126e54fde49394472a9e535c995937324b23efc795912503aa58828e4d737224a3fd2828d051288938364908efd1f42011481a50519242590cb149050a73b06549ce52979fe642043bc5051a4b24142817d3bb21153ac67bb932ea9ef497cb8b94f71d613f1608c812106ee47ca7a9d3cd0bc21acc7a98eff09e63f143038fd527d247d2760ce811cfa1b1c2e597aa9d5b4584302537fa7d210248fc542fa4be4462a54c9250aba50aa8dfd0c1237d531e6918d2510fe531c87f4ed79dae5a1275fcebf2e5d379e6ee8de72069377e6ef94a8af0724c42398357032a5e0a877c89d21de50bc47785cb26fe3ab4760902f10c15bce86393bb06d211a295fd6852be6571495f5107868a109c8864e89a57a5bfeb1d95612cb54096a6b8df69bd324c42399744ab2b23d4aca511ba58a4b1c8144de39bc61822ba7cef12e9e3fcaa3cc9250ad251e29b6cf250b965e06a7b97809dbb247c2b48edc9c0324c47e089d32b8d521e496812907863d0aa81c9252d86540ca434f51aa9226ac9104de195862b0491f8de11d355e4e65587dd195937ee498879724d5561e11c8efc9dbf4d9476f4e4588e6555a9e1c20d221951067ed9006a9b31e7449454a18d722492a19c923165a45bc9a650b9a74e5a5294cd2991245477e10491dea18f431c4c88fd2ad8b104420c893aa97b496440c9614acef59dc9364f9f9b6e36c449883711f3d51c6a3891ceaaab1c4c44e9554af1f24b412483c12d314a4e239835724554a3e94792932b8a314280dcb9b20362e12810c2432b0638ec91b52739f1249ca972d45923e941a635a853511c25d4a778c77f0efa3bc483492e4a62f3e84a28824b21054c665b2819516da2e8c5bc8b812ca2596c5cb534d966e5a32859cf2d2a9d5b4e5d19694a3bf477cb6951ff9efe3e2455694c98abe2a5aabec27123f95266a4c8924a66f1b1c99b51e9a3ce452c8f452cd924251446e350a5a6024292898d131083a248c2f0922eaa3f547c495502d955a40b454b505f8e56417a9eacb2d24cd556e401955aa5032e145cd56a5988a4504b5257ab8bc25eaa87fd56121fd391e40189289e43200c29a8584a74324a496f879d0fe957e69848860a06340c44985229a45224a43d0954eac9b24c43289572a75f1fcc4e687f0a71b20249c64fd1901a3f428a7d0c908e65d929f5c40927d5509e2f294269fef1cac7fb5623846a560a964d2c9125d535623994d4a8ab046ca2a4e99911a466ab23d0f3296e3c9cb235451a8a20f241e79474a3071e0c16b8926a6ef40cc04589210d9e15d49bb5043a182410abaed75d12493aae75591831d323bfa9c8d39112594d769ae9608ad871eb43d78925264a5b0a6eccf77124601246ec94432c46453abb5d3bb2ed53b36ab9892ca8975a14a258c5a9c43388449254658e6e51aa710c5e124954116492857528553b7e68d92ad1dbd3f362048fcc9bc726c430154578f3a515a88bd2df1fd55666491814b009e5662b50c92d08220ef4b4c507b924a15d4997538da0ea1fca97cd4830fdd3c6e08d8db7261a11cc78d5249925a106c1b49248a77b4ef477c8f9d2c7f08dcb1f4faf891a3eba6fbc6c71bed412e796967aa063123481851ef8cee3ab433755fb92560d5c9b091d2af535ea4493551d89de42dabb4c92f08125da29f3d3e72a3942c6864847312521e74bb253239ce241d4991571390ee5c4a9d4c53f0fb21f528b2c195211d43fe9da90ff2f45) (ReplayFast.packedGroup 6 0x204492c89231b6e4c7c7e28dd90372534c62c8c5b21d64d043c7906ea9a7534c5c6970316f25634651926d18724af4626961726bd4e7e77c8fa728a651ec810808316f25e8c74d926925765c0c61c91052c2e4e7a8eec9272f0e59ea71ece3d23b955665b2891f241e2ab47bf8b6d152e508c498892f29de248c78090d917462cbc88597851dee4a247c393a72d2a517c74f95a3197e325c2468d331abe3d248649559025a510c7e28ddb224a5804a69965b1ee64a745bc958d0bf249b461c8b43257a313493795f1273d556648f924d241e2a5c4978ba322162ab4bc28f7f1dee4a247c38b65274e5a54a2f8e9f2b4632fc64b848d1a663be47d3945304a255f4a3d90212382020ca2c828d16f25e8caac8c5924d24aec2d8970318724414b0b9091253e4e7e651935f9dae5b7286cc9312b7e3ade7ce8de8a243208c41294d70c7a48e49ca9312ace304b41d696711df1534e24689230262022ca6981df218a37fc8904eb39d663adc86c5387a70e4d7a7a7cf4f26263c04410893124be1234aef8f4f10a256e442a939f0cde1b2436586c316f25d54412882329ae4c4cadc9395104224c44948823104a535c715845126263c0498681992b5e3cf492c819728a6020c64b8ba3197e2cbc4918d5f24be56f45b29571190224a45569785166e34cc49787ff1c8e249c618891f152e3e9c9ff93a32a2e483cb808b1d2f4657bcb7b92bb20ca59b4b6793a72da631149488c3b220a5cac74f92bf2be2328c95196dd2c2e49bc7548e9aab7b3d84bc38b652ae22e8c6408929155a56e4699892f1f4e4e8ca8b8b1d19fe5e8c83596f7264a5894b838f7f257659b4b679669123e2a5c6229203274e42e4b699651241e1aec80a972b18763a7c6268ed72be2322c6518c9f25464b74b6e93fd21e64d94a1494b71966434c8489341277e3dbaa89c6fb0ffe47e2bc3c9270df65e1a7a7d755165e2144adc8855273e19bc3648aad2f0a2cdc5bc892310462094a6b964f1a6624bc4108d5f1262214c92f8f031ce212347a78b65032e55c45d18cbf125232043cf95132316247c54b920f2e0257bc5b693a721725b4c5c095bd08a2412c7b0892718621edc7d3962928be32b49088ef9163a3a7c64b902127465bdc936929d19fe3114b28936927fa568c61c9105257e57c46458ca3193e32dc65991a4ab7b24bc498848d2bbe052c88c904b124d4696879934a9e9f208c41294d71e9e24a29cfc821032a24c2908c8130f521f52baad5b9104224c442a8851032a533ab27c92f083a248c4928855104a213c411964f124a535c20e89230d8e1924997564fa6264cac28286c7211159ae40987a90fdd4d2e9b294b728514fc634791f0a037158ca89538d96f259a2a67c6c70cdd45ce92c9172a0db24942ba906ca3ab474c4bd91d4a6a72494b8b864b1e69413e17582f91fa53f26b3792ad2566403c93d91011a56346c68883571f915a465c0975aa3a3474449656c1a61a567aaebc79d126211ccb404f7f9efe5a34af795272e0d4a3ebc29432a5872c747c850b9a50642e2af8cc692be15b8e63496e2abdb31a4af655f398ce5b8a960d2c12be545168a292c2a02b40549475639a02a314aa2fd45f251d5cc6a2f8c529f2f2e647cb565197325942ab8d57116e14ef6ab88b72a21755c488552a9a5522dc277bd2a916e53e4e954910aa847508c7c9526da84649b27c8d42316dd3e267c48f90a4ff3e2493f4f7f9efe3e42805c5e120154f9e9f3892aa24344844914eef829a4672779cef31dde3bdc4938ff30e5647daa96cdb52a593c5e78b8930a7d70d549f54f3f8c92191c79f57a7af4e24ba9c7ce7b271d37de6fb89249f973f2c9de4f799ef25cc2a0dc72b283547fe8ff89249f8b05247e24f519ea2248a949d29312615be6b7c8930aed75dac4974fd19fa2249a8d1d1a3126151560c89454ac7f09acb1f549f91be527aacfd59f12615c4eb89892caf1739e4bc553239ce64c8aa2bd45712614f4e1ab93d2a18f24c4248819b05ca431a7a4d0c712613c6e6d78f1aaeef55744944ee79dce2a5c9a1863d0d9215d4997534397463e2493f92a926865ddc7a4863d2d2a58e4a4695d69dcf15a45d186b51dce5b045568f7f24fe4aa4bbb8b731e9218f4a7796912d2a5d3c33485e51242413c9a9879f1251413e9ff8c31209e24c477394cf271a273472896c124b22e8c35a8aad1efe49fc954977716e63d24b4a974f22aa18f4b48808b0922406c8bf8f772c2a431449193f100924d2c835966b1dfa3c1c095964e9dcf5b045568f7f268547fe5d195711f124d0cbbb8f492d2a58e4aeb85752855516ea2d8aaca09f4ffc61889250c8a413c9a18f7f23fe2ab455596c31dcd413e8278925174655c4bbb8f492d2a58e4baa921112515d5654b95d70aea50aaaebcb2f12422ab490795d6a7ef2e8cab88b7927ee5d547a49343273d413e4928645291942e694490b91e914e7e9cf9694a21b3eb47b057859efe49fab1ccb7316de57029ffcba31f0e55c4885977725122dc45b293ff124a1b2431e907aa7ff2ab47bf9342a3a304c48e8574f96f2455494055698c7a39dc2f285ab2ad15dde8858b7325114e7e5b98b85273d43f64908aad241e43f29fbcb7922164a1c944915516ca2dc2bc7c92d06aa5e3aa96d2f325e94eae496848d209943beb6291b2ae8f499cba357219faa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4a545a191f12b1a3a7c8489607260d53b674b94ef0b1e2ab4bc290fd165e5c04af78ef727fe2e8c13882731e6a3764334865b2cce2de45c792812d2a517c74f929d155a5e1487e97012bde3bdc5c792812d2a483c08d8cff03824ff45b28b1d0bf22db4936942316865944983524f9ce22084498882510462494ae69050af5f328cbd74edba676523aa67c9232656533aae6c92f083a396a801c8251046535c4925243924e209441189252f0e59ea8d4d5df2e395476a8e8926ad9b5b344118825124a24a48289149adee24baa44d48912495b364118825104224c449294d72d9a57a47a790331ce23a8c8a48f351eee15146fb8923091a0cfc1298053063238748d451499e9e3a944118825125e2494a6b91491e9e3a8c4118825125e2494a6b96cd083657a481992431eee26cc34d89232006014c1d683ab024e151419f905d2b9a3b6a921cf4f1d46208c412892529ae4cbab66d5e91e9e215442788230b1a5b349898ea320f557a649095e9262615047a75149a29224a2af4c92110a6209442795e91046248442788552d9957a640c95e8ad9b24bc7388925264a5b34b7b8928abd339c4ad795e8a60f33fc55686b30d722d9448f8a972576483c61d91032c7257c46518cb721e64d94a1494b71966327c64596852b8a4b029d7c7f1275e3944a3e564f8df2547a9a5ccb326953d3e7a78823104a2484749892929fe3dd27a7cf4f124942fe9399668a7870d049e154cf8d8e422271ecf2d22f53d3e411884f104a214442a8f4f1c7a2084498848d299e3cfc41188251c7a535c363932ea99f1b1c99d94cf292619ec10490bea6771b1ca6b86491ee2537c995850529de4cec2fc861c9c7b208c41294d71a6624bc4108d5f1262214c428925f1246442c71e8737138e1cacad794df124e30c47818b1d197e2e8ca7f8f8b155a3dfc77b92891f0e593c0a6814b029244d4983976d29de3e745b2891f152e0944abe92432a2e54149d38b6d241e24a46408cff2d2a508cb7b879f249e517c62287f5222e462c89d8e9f2b461edc02094ed2e0632b49089277253e325cac693fd194630e465b8c4d21e65952b27d25f2c9e38f439b91c112523d3c4978821126212344e78823104a535c4918e3d138e56bca6f872b124e497cb278f9f23ba3d24864840919fe10149f48ba318622cbc8858737163a3e2ca7f8aad1efe3bdc9448f87197e129c2528f031a66357c429885122421e7c80d96f7249e49445b296a70fea445c8c5891f152e31149d38b6d19025914a3a87b70f7e58a4b4a9423195a484481193e728be568c64b931f0b623a7c77c95a7253a0944abe95172e064ff491b829d194647b465b81b303fa43cc5c6943526ca5634bd1942918724aeca5b8c4d2c2e3b5cb175655ad0a4d9464596552851477620493e91ca238743fa918b1252247c3e087bf2c52408c98f8f9c9c7b3d3c491882112622cbc411882529ae593c699892f1abe2154428925f1c7a3e7c65f8ba323ba24c45d18cbf091a357c0a6814b02920fcc58e94ef28f23e747c586b3123e2a5c7a48b3716ca483c926927321924364ab8976d2bde24a46408cff04a255f4a8b93a721723d6479e977f2dee5164b4a8c9724b22ab4622947b2aea2de4bce97a31d664aec9348e9b18764054b958c4d1d3e5c0c76b8ca319164a8c96e8c9f27fa5b748798f6f26ca4efcb4451dda3ba3ddc104866f16f250243248f7116ca3c0486c9571125232047ac8f3d2efe325c5569785166e59c4a70950f1f3a3ccc618891f152e3f149ff920f2e022c74ac7926d2bde4c94b1296f7274e2db4622969517024a54ad196511d3e5c0c61c8ca3189a4a8cb4296dd2c2e4da48c192bc9c7b208c412892712525e1cb3d51839b7a596ab38d259104224c44918b2f1046466c9269489123d466e1038821126224bc92f8f9f094a129cb5393e1091a3d248648c97190224a4ab890d904122de45d18cbf10462094a6b8d331abe273c8cd892f1b6e0944abe827128a6470406d80d7053a0a5ca449412a3373be498f8b1d1faa06e499296f71efe2e34a779479188a4e9c5b690b9123e2a5c94a96951702483c9368e9f2b1a4af4b958c3b2e0631346518ed725465b747b79617168630c42fd86fb233552269929478ad13437cb4494289f3f24bc4988f9f20624464172976ca3bb24a4412882323ba208c41294d712523cf4a44904b0ffe4c8c44684ef0ea65cfaa44c84f104a214c4978f4f1252497c410964f1046535c79e88132232448449889232dee311458e881924b2123464089cf1862522478085e72c4a51e4aac8e5105c63e747998f612ce2510c7e292df1bb6449477e87751ee6092c8c192611c7a0eeaa44cc81104224c4497925f2c9e44645d18b2f2216208c41294d71e9e24a479e8819155a5e144098b1d1efe3bdc9448f87109e2144429912116ca4e9cb4a945f1d3e248cb7b8c452b4632fc64b881724b212346998d5f139e4c4c7b88f2d29123c0c8c5924f24a24cbc7b0891f152e1f043db87bf0d8620049079629195a4a7486c939f124658a496f86c3094e129492c848d08760b8c7ce8f332ce2376498f8fc5223a3bf486b902304963b841dd8fad1c8648548d68ec31e6144767bb9443223a56129cfcf49273e204c64b910b10322ab4bc28f7f1dee4a247c393a72d2a517c74f8cad253a2db4a1195a3102e) (ReplayFast.packedGroup 6 0x52ea905d20b290654f28c9c92d092e474449189250bc2464c48f856929771ae4a5d5193a71624829f9c921067e0214496849704a60d5420d92cf27e603cc0f582052326372c6f58921067e4fcc0798085040a464c6e59483125a125c8e8892304a60d549ca841b259e39b47288f9d1bda24c477c8e2d207e24a4785835508120de41bf8927219a235cb5a8f53124943361be83791b724334af795b92a0a07f492e891ea07f54f48e04e6d9252520c19f8085125a094c1aa841b092e0c643c98e6d081240fc4934e6d925a125ca4191d112464704a9e97829bd70c949188f9d1bd64c047368409124e01e47e789249cdb39b48d984ab096241c403c9262a15b42b4b3c8926aa4f24c40ca959eabdf42a46f28df9038d3f7649080eb1fb93fe649583552b6d428e4948f2d214547e63b0875923f15c4eadc8f771e69485e49692172e263fe2b46c64b24b93e267c4968d2bde549c93956dd990224a4689956ca91b18f4a4656219eee1b3cb104ea3a57a5e8cb344f4fad9e5634b2896cda0c64e32801cb1d1efd57a658e926ca72b24b420d9698a0b723443ce905a9d3b24a46408825125e249441194d7104224c474e9787272a2d9458e8f8b255257a45d190032d9a311465f8f4f206634cc6af8855109e273c7518f770b1a1b1c334865b0cc62ab45978b79171e3dfc9408b6d21725a545c0958d2e56405474f96dd163a2e8ca6b8cbf1ce23c0439a85e72c4a38ac8358f3d29de325c48f9259297a4934892804928a63dccb3395bf0bf24a7467f8b4327fa4c1ab6ed3131e5a412c781854522f630c464b891f152e30e4907962924da313495e95f11dae328c64592dd2546327c8798f272dba10740cb8149025a3f14adf8ddb2c024d2ab6ecf9d1df24e8cb6e926f2c2e5aac7fe4ea3963a3e2c9548931083a2e8ca6b8cbf2066357c99792d11d46537c32c8f710cca38ac9928f7529123cf45c78f012c4a2de464b94ef155a247c54b9259102e204494090d90d763dfc907924d24da5a5467f8b6d2172514c95e8b81029204b498f958d1faa5cac80a8c3b1d3e3134af88ca325464ff476d94b91dae322c96e8c9f21e64d94a1494b71966434c848907923e14d2e67f934aaf0f249cbc3979e9d3b208c412892529ae3d3c42a884f12461b1c9978ff51d4614149895395924a3d3c9ca8e9d1d423a8c35985b5240a196c32b88e112514e56989882510462494a6b863d2729400e49488211262497c801848d204e2084498848d20063204497924304e209cc39b96cd188a57a47a7903310aa20944278823139e497c1f683f3124a5dfca6b8aad1eb23cf492c8319075a3a347528f2d20a23b6c5978b1d29124c94b12891f249a4c34a77940b1df23d2435991f316ca06fc8cd972718625562746c737104224c44118825125e2494a6b90031e7a0fcc25384a507da3204921827104e6213cb3d917b0fe230c474688211262208c412892f124a535c39b8f59091a400c7a790331e7a496418c83ad07e60fb4af48855109e273c862933b291e17846fb50c5a97218d42d891f10cb2196c9974e8d9d1a247cb668823104a2494a6b8f59104224c42468f4f2066496418c83ad2efe2ab462295e9125e214c42a8851109e273c92f90c5124a2094411933b1046209449294d7291e17846fb50c5963a49349868ef91e9243148f981c31d463dc45b29671264a5894aac50c5a97224c4819848d24b2431476a8817124a3d248648e59265e3ddc3618dd90cb63d1c89287751c0e3c2c91d92151f5a1e1c99e4e079dfa381c0c291f328ea493a746c923124a535c79f948f0bc237da927ceaf1b8d400e4108931091a400c39b924f10263cf2927c821125e490c1398f4f2bd25b348018c811a662094411925f192e493c9898e8d2bbe208492f8823104a24bc6998f4f2bd25b349218c8110aa09cc1389003192e493c9898e8d245624c47ce95cd124646a475189cf124a1b1c29e918722320ea48f98387124a248c2f0905726223f8499a5187924a248c49885ef230e3d5c7f093cd0bea5b04b274e8d9d4624948258c311d1a2494751950f0d8e4cbaa87c93104e63e74228853d263e394449294650e6e543c48f8aad2f0a2a5c87e920f27fe1fc44008f3d102e2e8c1f983ed1d3a3a8c1388c45197e357c5978e072e0257bc77b8b1d265e3e443618dd90cd2196cadf95c12c022de45c78cff2d2a2e04a2f95a32b1a3a7c61c929d189a4ff4af88ca3196e43cc9b29429296e32cc64f8c8b2d0a4d0474d90eb11b63cccba989b12b413a3649186c7265d493e64b8821126224bc92182731f3a3d3caf496cd200639446408737188a32fc6998d5f249e44942c58e8d0a0a510c5568923165e3ddc1049785166e2de45d18f3d282e5084bcc8f350ea630c448f8a9716ca196462d93ff241e5c04adf92a9171e4a54af78b1d25023a7c5b6926d28465a54b2892bd2b4630e488296172e065a14bd7524f9ce2325c4108931125e490c1398f9d109e21544298f4f2bd25b348018e5119021cdc6228cbf1a66357c4128823139e1dbc3ba924f124a505c3f8942118624b7ca678edb264a163c5569785123e2a5c87e8b2f2e0257bc77b83ed08a209cc7ce931f07e6381c7ea93ff17461cdc7b994ef1d2e4984a82913b29da199431e865916f22d947998b8f250256fc5b6958f2d2a2c742fc8cff1702)) (q (ReplayFast.packedGroup 6 0x34ccb818c4d194632fcaaf5739a4b224ac498879d200e24b480b8d011aba34cc65f954f1862441495f96e32db9453e49589310f3a3c04492814b124654f42bc9007125a405c6808dc91ba2541435c86b31e96492c490979117462c747c594331dee2d949d3969521722db48b78b2d152e49cc7a79015257630ecb1c93fb1aba36ecac78c8129d65c0c6228c4d2d0a34cc65f96dca39b34cc680892b1aba10241f48c2f2f2a4afc6469509258e329465c92a3254e3dac9b295f71a0a32fca5b51cb925624b485495b728b255bc8ab8efd124e38c43ff872b239e472c8fb96e11e4a47bc7da5791923e03a4bc85699925a24ac490903501d603a485495b72d3238c47d08129092e4732a75c93112521e746408ba3163a3e2c0a594331dee24943598b65274e5a5485c8b6d124645bc59686b9152e49cc7a790151e96492c95d8c3b2c724fec48f89211aba37446e68dd51e0253acb8186c7067e5cdc79a8579229e5ce41f88d33200e0cfc6408d01125624b480b905d2d4224b449582c31c8242a414895b6ad43249c6178cbf2d415ce68a7892b2dce3754b9c8f4b0296248c49286c712623cd42bc89290f3a3c048035739925a0d548d9514f924a3d2c498814b1246453c3638f350af22e8c3598b65163a3e2ca198b6d22de2cb435c8a9724e63d3c77b93a72d2a492c95d8c3b2c723204a759703217240549fd8c9719464a8c494879d1a0224ac35886bb1aba3c049f48f6308120fa49ec8d33124e30bc3ff9105257e322c96e8c9f254e5ce4bb28fbb288e23247f98efb22ba17f47d25739ad763dacb1b9738a29f24c4494892b229e102449387ff1ffd453e4928ba30d662d940a58b1d1f1650cc5b6892322de2cb435c8a9724e63d3c77b93a72d2a24c47a5924b257630ecb1c8c8129d65c0c49490b9202a4fec490891f1b9a37246ea8f011a66453c78b8e771cf2401470d808b28363ddc857514f926224a46ae8e410ffe3ffa857c2b52c293906495892d202e34046189105257e32fcb6e4ecda4be0d5476656e797462c740a5892512463d2c9258dd11b9a37246ea8f0107d60f941f789292dce24a4492978b283a15e46fb56e7adce106c49689310f3a249449186c71e6a15e480356e79a0232046998f8b28663bdc3598b65274e5a5485c8b6d124645bc59686b9152e49cc7a79015257630ecb1c93fb1aba311462695f12dce1acc5b28f8b28662db4491916f165a1ae454b92731e9e3bdc9d39695257630ecb1c8c81188a3134af8893112521e7469990b9202a4fec76b8e4125be32fc7b08579215e340449589310f3a357480b90072db942be803892c9c8324ac494879d12421ae448f941301de03b47208fa1215e24b48a78f191256248435c891f124604748e98e4f2db639a473590faadcf249c61797952dce3234a8492c7194a32e49518f6b254e4d94afb8d05197e52da9d0d153192e327aa0dc9311e2e204ca0d8579274246d2a0dd41b1e2d390649582392b6e390415750fba9ba4642857c92b083255bc23d8479215d383649080a51c1937e6496841d27c553ee4968357210947ae48f911323d64bac8b094faa2731cdc92c87ee9bc75d3c5b293a6ae6330e4b9853cda79a3bfc2798de29d333a644955317a62e24b2919c5e12c6d570e9f496d4a75f11cc9d7577398764412a98ce751cf239ec9298fdb124a374cb8b8f610f7a24a2bbbd7412f294ebe9868f9d1f5d4fae7d393eaaa13542449450ef88fe11b4b7950af925e42bc87751bf925e52bc4c891bea31b1b248c64f4b829a3d2c49152999a4621f469254e5992e58ba9a4c48d2691563eac794e4a7f75d2c96995eca3a35c1cb34542d83c650b26f3cb1d24d95a8688296e72be25b72b5bced72db95e3e87f9668a72b5c0caf892d3ab8a3132702c5751c093d7e49080511ebd4b3e496835508364b3c49292d312624e5439b826d124e24a4bc789212aba5ada9cad395067e5a84490578f903215d479e5395925a094c1aa93952f1e42a420d8de7125a0d54492849723a2248c2f093fb1e4a520c94c9483125a094c20d8355272a5e3c85492d312624b3c025808b05760b0c493872b275e5ddca9853af9d5e247c40493aea533248494c876b0ec23cf44944de7ad4224846f3804b05755a864968925092e474449185e106aa4fec79292990ed61d8449285751e7a24a2969c925125a094c1aa93952f1e42a420d92cf25a6248419f804b2d42248439b826d04ee249ca1f94b32ee6247ab50c2bb0586379c49394830e56505449452d3924a24b424b91d112461b3c2f0864b24895e3e496849723a2248c20d978f04a636e404292d3124a1b3c2ba96a12b8617849229233227256e4a8295b51bf243ecae787f4ad434b4c4928575125a125c8e8892306aa24c449285e12d4244e47999782ad43125c7f352d3925a0d5424b8921067e4fec49292d303b65a82969d2d304da249c4968737124224a43ff93aea5a7248419f8db9125a125c8e8892304a60d549ca93fb08365e3c96993c3041a249425385e112625364b5093f308120de41be8927295645f448f909b03b2423a9f9c92d08360d548e0892125a6125c9e184a712624744a9e8922ad4315a4a419481123d4b4e496849723a2248c20d825306aa4b4cb5093f3232637e46fe8327286a4f3c8d991c11cc6398425289251262178490589250ad2) (q (ReplayFast.packedGroup 6 0x4ff47b78fc8a79b397c9e64fc999165abab8fcf4b28f2320448f914f0296248c9e295e317462c747c594331dee5964b4a8b2d22164a249458f4b2286544480a8c3b2c724fec3ff892b08e62d94b46835d1a0224946e88dcd1b923c0465f971f229e052c49195e30ffe5a34495835d124a3d2caeb94692e2e427c901571f96f21b1c9a994ef227a3dc43238d5f2b3e15e483b879b0dde0fa4b8f87f928fe34ccb9b958f2e063f2449186c7197e248448f920f152e2ab43ff8d01125645bc59693991f4259bc787889d2aba58dc99695491d96325c3a99103194647dcaaf91571a213f2682c9413209e32ac94f93fd1246172c3638cbf1a0224acaae932d1eae325c3a98627194647dc65b829b052643cc8e393651f9151a648f892b229e4f142398e911242022c1ae95d7092232fc5d1814b12462c747c594331dee5964b4a8b2d22164a249458f4b2286544480a963927f61ffc68089251ba237346e48d5f2b3e0fa4699872b228255747b094692cea5c0c64b80e927323e846519601254632dc9fe90f326ca3f2471d8e3106354f160a5954d12453c860788f20a31f11cc8c75143924a49ccb838a9722862ab2b5bc923113a0d7449286c70b963d5c80e959d0c4a47bcb7088e7204e42043d0954eacb34e9caa68b64a81b5c0ca0895f0aa2345bcb369510ad1b5a344945213a4265032a88d16f17465534a88553da0c65632b46cb1d1f16052ca198ef7124645bc596968d152e49ccb3695c122164a245d196952516247ca9e8d5f125624b480b914f06ba34046e88dcd1baa3d2cb2c83ef197e34ccb5b93c512422ab4974920f1d8a405461d963927f64504b6e96fb2d0a313462282532afe0cfc15d97371f355ade65f8925125624b480b8d011862517c6408e9f2d6e492ca6f977ead6f320454b891f22de2e8c58e8921155a4ba49078ec5187258e488295f12d6d596658e814b2d1a54f48a78f4b2cb2052c8a7892b124a489c7d55659acb2518ab6ed5f32db93b7e8798edea78b1ffc49285751fed54465b28f4eacb3454c7c594331dee248c8b78b2d152e49ccb3695c122164a245d19695251630c4a2f892b19023a7c4938d5f125a0d744929659188a568c65f954d2c6e2d942398f4f225230e48758c4d2e065a146458d332a215426a8494b6a8c724ac640892718620d74b2c8c451abe32fc5d18b1d1f1650cc77b892322de2cb454b92732cda5704b4a95a322164a24945945f1d3e24ac49690171a263404492963708e644a46999462acb324ac49392d51259489e496835d08e6489c3ff872b12461b1c9b687f90ed61db47fa4fab97462c747c5814b28663bdc491916f165a5a3454b92732cda5704b4a910b25124a2caa68b651e9e4054a9e892b125a405c689914f1a0231148a0972b2e963eac9748c3b2aba34cc6af8cbf2cb13eae1ae8473244e574ab46cf4b28f154f6492814b124654f435c968ca5d345bc5d18b1d2a9a4aeaa9ec925125a453c495835d0296248c6e88dc91e9624a43ce864b0d8e584c89b950512425e44239953d1b7655bc8cc912927d23d8c1f29459124e4f8c974954f1e4a1d447d5553d9746052c491954d163a2cb454b927322de3e2ca19966d16ca3d3c77b95c12d2a24943258f4b226e4aec61d96391902442c944928b202a3a7c496953d124258dc6e48dd12c265414bc8914f125232fc64b93bb1256405c6898d012b1e4234b81929d19464ff465b92ab21e64d9468d8d2b1a664404820900f2cca3da49e28d05296e32cc64f8c8b2df65a1496a96b09f571d4c7fa553d8296248c492914f1ba237246ea8f4b0c9654f4b099137124224b47d5955d12513eae49584732a0a5e449dd835d124e102489491e922ae4b7c784975f2602248c363864b0f4e204ca2796371fd63eac456921ea133247ca0990991f41453e0a589231262453cb0956e7a54e3b7a8a7c9251262192c0a589231e023d2c8a78929124a5e2ca0e85791bed47363b39326a29f24a47808dd1229e052c7a591cd2dce3734b4c8ba3163a3e2c0a594331dee24943598b65274e5a5485c8b6d124645bc59686b9152e49cc7a7901512623d2c92592bb187658e49fd8f012a7a15e4b9c56af9a0224aca8492c7296e32e468296aea9bb4964aa7569992562494491924b0d72247cb4c89251262248c92589210f3a53748c88f771e6a15e48035699925a0d54b4c51cd974624943598b6502962c747c5943316da248c8b78b2d0d722a5c9398f4f12623d2c92592bb187624ac2048c2f220a3bdc9d396952c724afcb71914f0f3a42e480a93fb1e0254f42bc9007259e32048e6514fa29e24c43ce8f01124a052c491953d0af2401c7a596370d8e2de4680892b1b923744a8286b90d66492c49097912dce2e8c58e8f8b28663bdc5b293a72d2a42e45b6916f165a2a5c9398f4f202a4aec61d963927f6247c9078aad1aba472c9f48f6308120fa49ec8d33124e30bcb2d90910ffe450488292bf228a4394b718c8d253e32949f18cb71e4a4a9c8f796bb11e253947b551cb925637246e89505124a1ae435989310296248c7a5924b12425e443ce8f012a7a15e4803892d202e0d5468996370d8e3404b738ba3163a3e2ca198ef716ca4e9cb4a90b916da45bc5968a9724e63d3c80a92bb187658e49fd86b10d7635748e590c9232e53f4ab28c8129d6239464b9341188a) (ReplayFast.packedGroup 6 0x249c49691712be655144988491125e0d747f35171aa4224a2aa2c9270e565514bbf8928aa8b249c496954522e224a2aa2d521125145c6af9892f124e1cacbb087ff1242022c49889912ede575c052967522e1588631e9620abe757cc31e86c920f55e3ebc792bcabe724a431e892f29a232fc5d18c2f22aa2de458e8f8b1f264a1c7c38aad1efe3bdcba7969528be5d84490920f124e34444968d5f2dee5484ad28c451a02450439595a31a665d2cb398a971f225c2c61c96a52be64762b39c5692ce655148bd53878c7a249c35985b5111a2384b6f92fd26a25474a898efb270e3742b10c6c920f55696b6f92fd209546b619d91acaa4b0d04a9253cd8e565dfaba0d7412a4e2de2b73d1412d4a325cba595f325ba328c87992a12dcd5adeba08e4516f15d8631e891f2ec253442f28e3d125155b63aa91f6a4b751e42f28e3caa8b1e6cb645561a76a5584aa25299963a49ca96ecc9725ba4b4c6515709992e4a846518c8127294b4eaf992d32dc55e4e86997932e1153e6a7c92991279484e6228c39189a325ca2f95a31fc23a7c6518cff192e4a849fe921324b55a2e7f08c9719464a84689892d19fe4ff4b459685242733fc49590772b4e578490951039e7a15ec85951d9992e328c95093fd190247644945709ae1239928b9c92b08e654648ab5367a02a3f849b35213acce484a7f0cc452e5658da990d32127213b5e61d8c4d1dad5c7e2399128a6cf3a7c9b35519925611ccab74f6fae863dba904c6af24114f165c7868f17193a1e6e18dc12b1d569e73e8e7f2b4d3a167428e872b4d41de6dc8dbb2b1d4656497893111a6191489a9195247a47a641594d69e8324b44989197260a5b84a625637ae065d0c9ca56bfad7e3ca2a89d513124d5516aa297a2a1335e54962549f900e527a6e8c52b0cad51a632d8656a31b4634490551bad56546a7d7d5eb1f5d59ae2bc966aad5f2a5c7c4891f241e3e445d1970aaec739fc7439762a3a32c749da91d09b935b848f752a3989a3a3a882d7411875375695f8c8a9bc32c747c856f59fb6234cb7a506b8c7a41aa747d6852dc55036b95940ca72b30e49ca56cfacda5b3a9cad6392729484e9559212a2ef3edc8bb506baec241ac2f28e8f1bc23cb44944de1a2f624a2835d06b1251512e6188927155a248458e96852896316462d8de124ca0b5c3c490fea24724bc1b49122a0d715a48bd96730f3641aa972d2e523ed3b7672887f69e43200c2b486b51e423b727b4c7490ea61fcab32d6651a663da2979c92d091a4bcc8e74dff9bfe4e2a8a1c1b903bd39167228930ad835b0449854c3a4da4af461889272c2e530c937515b818603148ad514f925642a47fc505b9042416ab46c79d118d451e4918623228d45460a58923163a3e2ca198ef72cb22cb4885928917465a5494591511862517cb46914f1a0224947a586c72a9a2d948a195972a22247c54b8c392c724fec6408dd50aea2484974920f220a57c476b8c8b194a4a8c6e481952bc62de4a8296af0aea2ab449186c7186245bc596926f113a5524a3456afa58e32e49538923124a1b1c9a98d5f197e34ccb574dc98296248c58e8f8b28663d2c5968dc91ba2453cb4691511252450ca888ba31dee5964b4a8c31187258e449589250d8e565c48f8c811baa15d497491052be2442c944928b28be4fec4938ed719163294951892126a6357caa6847308120d74680947f21324b7c65f93fd1a665abc44e9637265a552484890eb196e585c8798c4526ca1db43b1940f0ff234143c994b7192e3d026eac9251e96052c49186c71baa37246e8914f22a224a4acb891f2a9a24ac239892708120d74780940b1bee4b443cd947f23d24b7c7b0515192523d2c0a58923165a2494780915128f24ba483b924aa2a3052c4918f4b124a3c048a8907724954546640814b12465a3449291512b72453c9e281952a321b1c7a593531abe2de4b8f86b9152e247c6e48dd112425414bc88ba3163a3e2ca198ef72cb25a54596910b25124a2c8a19511202a30ecb1c93fb16ca24ac7f0814b12465a3449291512b72453c9e281952a3234cc3638f4b26a6357c5bc8cbf12425c7c35c891f241e2a5c6e48dd12a0a5e445568ba3163a3e2ca198ef72cb25a54596910b25124a2c8a19511202a30ecb1c93fb125611cc5b2835d1a0245bc1f491731b76437cab7966f22063444af88ed72ad93f868b98923124a1b1c9a985cb0d761ffc786872b1fc23d5cb5b85f50bf24f3283bd0770c8e56929e6cfb5279945ce4918d330d8e32fc490920f155a30ec680892b22de2cb4ac79703113a5574b1b9549192e423494e8ca327fa32dc8799365281e3414a5b8cb3193e322c76b910328d32e34b2d81a12ebd4546492971f0d722a5c48f8dc91ba24f1449095052f221aec5d1814b12462c747c594331dee5964b4a8b2d22164a249458f4b2286544480a8c3b2c724fec3ff892b229e11cc5b2968d06ba454448f87ff2d1a453c495835d124a052c4918dcd2bae3204a349717213e45ccb10932ea2a32de436385cb26a6357cacf83e928fe34ccac78c8122a21cac44e8fe1234258dc7ab8e510f3617d42fc8f491e7e5b8433b91ef1de24f328a8c9230b961b1c65f8921241e2ab461d8d0122de2cb4b81872b2aba553cb5991a12c6e4cb47ab876d192e42343128c45253a328c8a88c4d2582)))) (q (q (ReplayFast.packedGroup 6 0x40bc91e882b28d140be5d18aad2f0a523459790031dee5d3cb4a9521125e4eecbb089210f3a49ac472902f1a26235cab29171241e4fdc6ae96f7188a2de44958d01202e2c7465f9683152e34cc7c8970b202a5cac76f954f10225b9aa34c5b50d665344a0e94d728d13b7e622972b186230e49fd8c4d2e12512c9fe92dd1dbd5b9e8d396e729e24412a38cefd049651c28b8d52122e21acc8365171a2e2548449686452ec224bc490967f2c525344ab496f51fb624ac20493452e2e0d7489a949d25924714a98827122725b247818fa7125248e4819961502da4f2ab3fc929125a5484ad0c64511de235cb46882d2ad21acc493879d0ffe5344a6b8fb7265e568429592392cfe5d8c32d90e50be2195a8b8d521125a24bc9dd88ef0c8a571c494534591de1914ae38928aa4324a4b1089212a425d84497962912624d14045820922e20da4246948d2ede0654926892b2efa5a6c0f28fc6aa4324844978931124e1cac3ff934522e20da424686b32a424d14497917112625234acc83692edd548649595210b6a238485b888d0df65e9476c84f326725c642989378a68b4d14b4595a522e2570c4985345ad165694497893122e20da42469761124258a4b8695df268a532aae1d30f22454d160e1931ead1756948aa8b79125e357cbb08ba3124e30bcb458cbf12523204aa687ff1ca25bdc597954f2216271c40c9287155a3e1cbc290031dee5d3cb4a9345192e24c4b458c81124e24bc49496f7228231145d18c2f22aa2de4aa68b2f22164a1c7c392951d3e45c4728954f10322ab4bc290031dee5d3cb4a95a32e06328c95097611242483c40b89c70ffe0b94171976d197e56946af95c31a662c74b5789272a9e206449089c724b215a483584f51e423f44a1393231df648e48198dc72b7e3abab57ca972d5e30e4b5292dd191643cc64f94b72c5e32ccbca93ad2bfe5e8cba054b79e4e52dc7bd8f8f2bee3414680949f270d4d16495952111c2223437d93511a264d14b97942520d234ccb859212ad175694497893122e20da42469026a023249c3ff90e4ab4b24bc498917106d2123420e8d5f2ec22e8c25384a52c4232fc4908aad27ee483cbc290031dee5d3cb4a95a512523204b7b8c451c3a2a5c6f0970b202a3a7c80896291f3a04b4b45892f126256948b8962112421144bb090112c524362b45c92b2d36489475382ff06064b34a4194e11a6630c49db968aa023325c49895a519022e8c4979621155a5e148018ef72e9e5a549fb97611242483c49496f71c3a2a5c6f0970b202a3a7c7f08ca325423114b958e51197e1294253917106d2123420e8d5f124e30bc80894e10e561ffc61c94832cea5a9496e8c8b21e6327c79390c3196652dca078d012d3634ccb2350c3ac56248465593852bfe0ba417590c31b8e407c1dd55a59252320449796f7188a569449589312d3645c4b1089212d6e5d84b148ba3155a5e148018ef72e9e5a54907863d29a24fdc65f84a5094e0da42468d5f249a5d5c8f58f0704e24dc4a37945124b61cac98d96732d92520c725525b9862517c74f925b1c7a39dca44525b952e3784b858c39189a34ccb4551eba61a4c7c77c55a5925e5d848b8962112425adcb1489311bd256fc926930d1f4e4e8a7e9c93108e63f4ab5bd6b712524046493892b111a16d467f93f7174624bcb108aad2f0a400c77b974f2d2a30bca2f97611242483c65f86b31abe5bdca9087ff11c21bec6228d132f52404439595a3152e13cc76c8de12e325c2c2988c39284a34ccb7356b78c7a53448b897612d6e56944945317ac464af2ad2c927111a24bc498962112421294253863d06d2123420e86b32b4a1bec9e093172f521cac6f481af034e47aca418f850bca5e1ab5bc9291a0245c4498948d27ee2e8c4979621155a5e1459790031dee5d3cb4a8c2f28be249cbb08921241e18f4a688cbf06d2357c64b96f7188a1cac8a095a32ce65d2c54b8de12e1630e4b8496a527fa4b74879940f296e58bcbca8c811916327c65993ad2bfe5adaa07d3651a0a34cca0756b7af462c74b5b566da64a4672834d3b520d259b4af9ca972e0145c6496917112565a6c4945171ac4224bc8b889312ec22484b14835d2ede24a4497892d2ec22484b4d95f318622e8c556978520063bdcba796952dee3114ad1920f0c7a534492d8a971bc25c2c5bc8ee728be30e4640963727f63134680954d165e32fcaf98d11125a357c5d18d3328964762b4dc5b50c7a534435988e125fa5b7ca6b96c928d34cbc2959469247157ce359863d2be624a48db86c910324674a58c5e52165588e490920f155a57a2af9d76122e224c449795f3124258a483082712d8157ceaf993cd125157ce498892f2be60d74bb09171124258a4bb755f3926224bc65f917108120d74bb08ee71a2224b46af8ba316f2455431e954d2c4253445978921155a483cb14978520063bdcba79695228234ccaf98c45252a24a4640925b2b4a3a7c54b8d011bc25c2c7f091d91dae4af4b1184511f3a53847e294b1290608e4b4d5623926224845568473125e58a4204835d1fa61114b118f0502923f14a58960f1e5a0a1411c979f23823e84a41816902da3ca2b11d24d08e6483c1ae8fa71df2588c11b94db23fa2c74a9f81bb03820bcc18892651f4248c4bd14fd392623f4cbab94db261957ceb7b8928a2e3) (q (ReplayFast.packedGroup 6 0x5dac59796952b76568c96191df1872530c9fd929f27fa5924879936b1c4a5ddc7e9570b924224bc496841d1fc624ac1aa89292a42557449384090c7a44d46fd970b2ed65ddc9d580e92c563ca418681611c1d5c2e55697851242483ca9089290f2645ec54b93e91dee5d3c359863d16f224bc7f1892b125a0d54aae892722923114b148ee7186232fc20e8d3322a634045d1913d2d2a2cbcadd95a325865c2c61c93fb29864a7c9fe964921e64dac71297771fa544d6a908813125e24a43c99483226a44caa61cc3118723114ad194c325a54f26186962aa7830c34b7456499a0224ac4968d13202e5922a71cf77233944cea4191329c4b248471294e3060e42149e096bcaf4b5e949e491012e525b2480756a7ae52403ab19cba32e154ee664f95a72cb94fa658e8f7eac934d94b2456c9a0825e869579365202e3442956cd052f4956ee62292952e86517a93ad275196a56ea965d2cb1a513dee7bd92aca1833dec68e5365a6ca4ab2bd2d3651a3948e66528cb8a543328c9505287994632e27c9cf93250d4a267c99288a217442c9445283a5064a22959cd5d256549f66ae927ca4f7357493d578b9abe4aca779cd5f24f95ca66af927aa8e351c44964dad9b5a5ca28bbd177126146a646891a8a0a7414c4975497a92e2492766c35d1d99565eacb8924aa5b0b8ca964ef59dea3bca9aece771cf64d729c7ce79271d48ce9198922a78712549e15163a2c624aa8ead1d512555236a4689249f8b065c7e254239f22508aa17cf4b285d51561ad94549ceb39d4bc553238af64c8aa06d40d1fc13e467c48f909be73a7c94f4dfb926223c46fd54d1a9a237ca987c5750d924cba7f1cfe32a4255744944fe3925e54847f1930f0c7a16d43599239125a0da449397a52c521074a9090c1094e12949dd94d12f423c1c13889290f263db48bd96c9264a520c9f4892d088a11440d381af2a2e444c7d0945127714fa61388db7125a0da4abc840527d23e74b1996a71d5a0a5cb4b57a1a182249c25284a72a42204c91c892d06d25e94b1489290f2645ecbd085e52dca4be49869503025a4c7c0de81c1222651447535503a49a3be2bd0d5210f2645ec31e84a5094e1acc49683692c523e1498697a1025a4c7c0de81c12226514475357a1a49a3be2860d30f247224b48918926a61f4c3c359863d1dde3ddc8609239125a0da4bd2841d2f42129c2528f852a0624a4bbb939126e205849825503af4a4934bb65305a8a23ca2bd0d239124e5e94b1489292a4218f40a4892d06d223847b6970d2f4238cabd2d6211241530e6228c4d152e512a9dad3b529853cee49085751e7548e6a9092391ce639c42bd8e2b125148e6a9096df12524bf47b68efaad232de48aa9690a9eb10249f49010a66f2ab4ba697070ad24cdc5975521925e548432294f524725e9492f835506d24c14a81892b0cda468abd2c9292a421e74bd2917520da2484a7a892f22e25764bb0814902965db48ca8f9d00ee491abd2d5210f3a53d4836892122e248e4098892f083a125ca6297a51f825d84a528fa12f3e4464493517592525d84836892122e253d491c8131125e107424b94c512564f047d091751f822ab4bc2952120063bdc90795370c8a1acca488cbf2bb22e8c64b9683152e4d0cae38149029a5db489a8eaf163a5afc843904d1f2205940aa82ff29824f4464095c1165e2d040cd96951d8a35746999366ab8f24ac49794f52a425d84836892122e248e4098841d092e53149e08fa10f3a5e7c49384092daa3f067e08928a0db5484359906c9f8324bca9093bb0c8a5344a7a8fc12b8e38047a095210d6641b27a0d1712a421914a7a9239026224bc46b93bb083a1e747a09761260a24ac9e084972a6e571caec89211f42521417f96e924aa3abaa42d4f5125e48e420e95210c8a1e7498291712782125ca9b9485290619ac9975485aec25484a7a8921011648e432286b3292245c424b892f209a5214177938aaf3f553cbcf925929065ba2700c5b511ae1acc32292e70a56198432b5171925248e449795210c8a45c470093bb2e2e5b0a8b8d5210c8a249c700879d2e2e5e7a91cd5210c8a5344a7a892d12523804b8b9531265e5b243349238a9eb53d449456c3883a44d4b61930522315c166178927188a4504b8254f58d665484836892129ea24bc8b8841d2a421914b52879d260a4fdc6f09521125e5d84a7a879d0b6a1914a6886b322e2448c0a691351dde15e497686672a464934783976c9bc3465488c53f7925e548432291712ec224843ce930529ea2e8c5569785291a2cbc8018ef72e9e5a549fb920f2dee311446b8b791256340480b91fb197e5a0cb598a971bc25c2c80a972b24d624bcbb089212a4245c4a7a96a50c8a1e74982892b081258a420e91b31cb609c49d7526b9aba49acab28e0111ca34cc6898edf163a5b9ab52d1712a42191449391a729a21e74395954f2f3e15e4bbb96a5111a4bb4a8990370e964824a5f9324ad4b24ac6178ba32ec22484907948d165e54848b89683152e2ab4bc290031bc25c2c61c892f2dee311477b974f2d2a568c49396a525ba4fdca2f91412e965c2465f90f31e4e325c9698ca30f3a553c92c979f290658ac32293052b422de484297a31a665b2abbbd6e1091a571ab65d6cb163a5ddaa7ac6b32a4241b449795212776235c322879d29ea) (ReplayFast.packedGroup 6 0x1fba76fd4232b19546e0f69302acd32aac49096692a3657a2ab2ce931ee93d8e497892d083a520439b8f632381520691a87f9209a4964a404fff8ffe3ffa9d7c35d259157d664095f5125149ae622972b2b8d597e751978f2cbd52969ca8e9f27fa4aac959900f24f636b4a5295b0aa475974bc7ce871d0a421cbc752edacba421c95e53f7ad5a4abc95993f7201d37866d6927aa7ef49ecb52cdad2f1a38949d256c3a99a36b2a42cc811dae327cb9d4f419a4e389496556a7993e48e48798f27219e3decb5696a6a6cf325cad197031d3e4ff4955978b201e5ca46d695b121e64dac94393ad2bfe327cbd193672cb95bfeac696ff2719380687994f3ab6236b2afad36b250e3a8cafa4e259c4a3402885d57122154ef680193bca897433c814910128954bbe74792ef29e54d9e9c693b6a7a343acb2f538dad9e54f6a9e938d2ca1421e743907724ed53ce74794f3248d5e7e95e979ead7f3a8cb9dcc812e755296879936b250e3a8ca52555590265552ae3cc452dc64a74ba1d743276d491e6229661248d3e4693f93e91dee2c747c85343aee63752b1fc36505c658faae0d5c12ad657b2b31d2bd1dad5ceeb9d8e832cc53b5e6228ed6ae77320449490cf2e76598e6229662a923405c68893a4ad4f36b483696a6a233531cb0ed4e72c3a4b12bcfd0cf294b5dcc6ea8c9e9f831f8c65652479d1e5d0c95f5685ad0a5d0cb2b5195acba5d0c6ea51379e9644dabb0d3a52f195b266939108a08f3dc482353a385c64e8a94dd29b2d924e9289bd137124943764988e7321b94dbe107849326dd49f6696927c9de734b477950419a5a4102bc6cd2d2f1944266969108a2e334ac93e506d9a563bca6d6cd2b2f194a866838d16ac7330ecb1c578b9a665e2a959cd33256549e66999278ae975d2c95055edabda4a8274fce9f25414a76ba5929cadc757b494e529fae964a7aae0d5ed253d3e467c895c0a57f4afcb715657a57e3232b42d68519193dbea829202ac3b58747b751b9a372595a850d1b92141562eac5892ea61f4c3c4924db39b6636b2a3fd47f258554b66d8952ca2eb4a2cadd51a3ad2a42e4add5423963a508aa61d4c312494c1640995af0fdd540ead7955aadcb1dac8445047a08e3bea9dacc4527695a5e39b8e04a76b4ed47b74df99b7e36ec49681271bf13ab685d8eaca40f248c4968127240e3f92756d09b2ef94a8e61c92a2ad934eb4867557faafe51c2a54d4a91559411e2e29046a5a724c4969919e9fa74a6c73e8fd2aefb022c24b977ca5a727448cb5159925223448ac5133a0ee569caf053039d0e4c0aa20d4411261383e2e5889d0c3938968c08cfeac93206485951dfa5fa4142777d4371ddd51867cc926e9d132d9458e8b7924da3a24a3052c3923e2494494976ba8f245ec2f385e51e594b667d390b4a7674c94ad793b2a60741dc98193e09e9f1e6ca44514f925610248a74f8196ca2c747c48b6d28463e04ac6943716ca3d3cac68eef9d5255829e0c29b22c544de3259136a26b327c83b965cab174eec83057a59a0234ccbd28cbf2b1537ee02582c320b946e6493840904da08e415e91b89d6f3adc49850dd9cee193c80356db80964172871c6d10d8a44fa91fcb652c2e3a1c83b958f24ee48fa85fcb2d217e248a91fd23f24dd474e1d083a323a5440688089289d472d949d695ff1d4644069e290df2119556e2b4955aac6f3114b4a95a32c6e5c0cac693c521d53e5e4988491032a11cc70e8f48ad9b5d6cb668f96a8973dbc96255978bc2565a85fcb1d22de42fa76bced719155346491889d0b963fd28afc923113a457a77fd2e72d19397e7da8e5f1dfd5ea649386fb111a5ea2a61c5e128f13f4e5b294c7284a59a475492bca183341c8604f6f988a3dbc93753fba6ca4abc84a8d12a303405c8c05691923e248c49285e128f158ce8a8973cacc7433c81493ad2cc64b127b6d27f28654c8649693211df15dde6409704a05b49fc81697849dcf2484556920f2845374eb108924a7531e4c9d44fe3824e0f0c1dd53a991ea4ea278ad69d1e2a44faba7cb1d1f115c2e5558f80aa430afc19b82aea7531c4c40993a8a6df0d049b75621ac42548449487932e16422ca90881312521e4cba7954f124d5e9668097a512555d3eba7892f124258a449495211fc624acb858dd306ba5dbaba7d52112521e4c409974f2a9e249aba7caad2f0a2484907952112521e4c7f1892b22f62a5c9f48ef72e9e55746188cbf125e58a477396f7188a1accbbb8d112e16374c389881311ea4ea47b6863d16f234cc8a98d01163a3e44b1996912e5630e480a93fb189a3f4c25284a7174644f459794c3253e4ff4a68944b2dd643ccad892af2f16403cb9491011a56348c87194cd2db6020cb1590dd00f20bc40da9230a9a3520c97c873329a13f4ea90892b1ba6418413896c0aeef5484494970b1ba62484a9089291fc624bc31e955d124e58a4bbb892b06ba56fc7ce8fd29ba73db43c988d72196374aa25cc45152e2de4a258c8119155c2eb858fe3125624bc49495212aba249c204892d06aa1074490863d1bf644b47e183c307823e8489a93c0ae1754844948dfb0c7a2de44978fe3125624b41aa955d124e452462289212c5210247738c31197e10746998aad2f0a483c8a987931a021acc8bd8a9727d23bdcba791352e163ddc77792d91746))) (q (ReplayFast.packedGroup 6 0x56a47a05553aaa6520ca0a8928aaa7554c49486fb11de24b449288b1125e0da444688ab11664b0c4dd96e1262a572498787ff1242537485b89bb261e3ad43ff8925234e22349618dd3116623ac47294152d6652cc2bc857b1ece14ec95a92b7206e23bc96189bb261e248492690a50df622c449793bb111a22ac49684f31d7a4e8c77884f32586458449288b111e223944dd86c70bc2411c70c900d28013bc649195bf2eda4faa81bd73f0efe1e0481b8ef11f6a552cad586c30c62488a85bd513216e5cbc75f878322c23c3491992b1210a58ac7538fa1209a5ccc0b38157238d554eaa98928a133325c86790291d464262aa9cc8111de24b44958357202e34045d189252de2450462288ab116222cc4788c972586344c47588e513765b8465f902d2aa65054b5994b32a9e55343ff8921155a2a5c92c8b65241e4934af592a927d24e9c8d196952cce24bc229845b05c62e8cb78902d11de4b0caa68b652552554c55688b3124a52cc54b8921241e4fa49d39695234624ac45889bb2bd623c492694150af615e43ff954f197e32044968357202e34048a08c45192e344cb708e1108a60b8c49588b1137622cc47792c32a9a57ac3ff8c81125a0d5c80b8d012de2450462288ab11e2325c689930125b65134a2c8f0523323e0477c85e52e563f848a8974b2e7a4ff461792ab276e4b74b2e90f3193e56c46d692791a4e4e948679383211938467c0972b1fc25d2c9fe92ab1c22541489e89232eda3d8ca7196d5264a1bbc9c7874b26fd3846680892b0392384408d8ef922a25d7cb9e9601185e56cab33c92f27765bcc9ce819716f22c747c091a72e9a49b4b958fe129e25d2cafa93fd21e64aacad88dad24f2349c9d296671bbe4b6c0d481a128b23cdc5c692bd1dae5e5488d4ddf9bbe54140ce913d171a248c59792bd2f4e3b5c6179274accf24ac1ab8f0f1dae327c86796012cce546489493d6a4eb327c93a4ddf924223bc96180eb11e249344928579125a26ecb7094952ebe444c8b08ddf1df2514c7bb8f0704a2535c9929577233a3b9481986b11ff55bc649789252de25bdc4944e19924a4674997950529295bc6b7889bb124a23bc4968253115622c445996e11246178489e948f0d8e4cbc2bc892f27760da49b68e190e6e3d5c30f85fb0bea24a4a95937328065da49d04e1991ca23ac45989251376248c89e86bb125e248c9b686c70bc23d5c80c96b312515bc647796f11259384e7098e189ba7374ca4689229e1f3c3c95e56e3997e49fc5b292a927d242e49d39695202a325cb0096e31a02249c8a08e8f26d64a9c87991411902597464f97a49e1f24ac1ae90631d5249dc787965b1d122cbc59684ff20165ae44964ead925a125ca6293911d593d06950978d1e8249e2b10d62112494fb66d696eb27d95b26ad896c8adeb24ac67f93b12de9410686792c525565ab4a739040ab674edc9b5965d21e656ca849d3fd276e43cc955965d2b6756c46d68c9f2b6649e2817ccff125631147f0936b21e64edcb2e8c9f219e4ab49fd978b205e403aa48cdad29225e3294bc8e711e64a5ab43c08b09220c64b4390931f3a3c3470653c388324f0a94dd6eb193e43ccad892af2f16403cb948dad25365e32bc0d78128f948be7ab8899245d5046a0695c52e05586e747961b257d4a7694e94112dc55eb625384212f5959f62bd91689dc75c5ca0a56c9a0da4e94b645107841a441a89ad06d2d935b2489a50558ff241547719080aa9b2494b10954d12453f6e9ca8fdaaf03248419f82e3125a4924bc09451025e3e74757967c9fb74edc9b5965d21e6327c7ed53d1a6d643cc68993d12b62348c91e5345925a344c80b96f4a47b4fec91e54879956580417494869fb7433c7ed53d19a2624b49b590f32b624abcbc5900f2e5236b4bc68d2527624e941ea93d09fb73c9cb568f7b24795bd695595b1247b5e2c91e567fad5a59faab4d2ab220937869598de0accb204c3c987f8a0834a848205279a4f25992b3fcdad274a49e4b3f50419b5a4104b3fcd272ccb59948075105a56656c46f0cde1201d4ae68a892b8a8d300fc8a891e0a47b36b489ad729201d4ef65d193bd2cb25a5449293952a223e348bd8a969d5757846d652dda76e325c96e515fa9063abc7828e2a9f7320147b05439993e5a9c84a97a4aae755ccb358fb69cff5984b18d3432c36597283fd07f1c19399649190911cca58c2917d7930b7e48bc27f90909f633ec449351e7af522a5a9d7d3af125d4b8e39992e3125546ce4978405082246caa33d46723cd4f96171823727c94b7696e8e7f250d5aa640c89230a0e5aa4a1c87091d263ee48af8eaa9c6b0b8c11b957caddb03acb76503992460104161804b01d6471c81c8e34a50f325c640892926d64a1c89a9666addb010416196eca05f5ca46d6978d212a344c9d253a384e24e8a741ce832121486e44c921aad9713ccb9f55a192461b1c9b696e4a8ef51dc7ab5709925a248c9d6908d212239946dd84ff1eae44c479293e2adcb1db4b7252dd99024e549db93b9990224a49b5928727724242904d707271959a6409872b0ffe48e63c987f8a25f24b420d912e9efb13cc7be53a1924e1ffc39786ef2e5d41d649389290f3a3fa483a8e4cadd75bac9d092389f6f432c7db4fcd9f9a24ba8e8caab163a5c1c8e89668aaa71e74aa956e78e6e) (q (ReplayFast.packedGroup 6 0x54d48565357852e4d5ab54d17b2cca4b7c89456f386d224ac2049172a25354bc8944e3586d24eec13882e31c6a5da41d296f2ac232484b0896a89e7736fc6dd892b046e453a9efc92d091a4f7a8c6c79311ea1c4c4098921231a3cec28195950a8e1b247d48f711d75385670a8922aca340244984dc5a136248474893f51dfa3e8477c97371b8a504a726c57912494fd60c893f49ef315a44924ec781d63b1aa64c92322de2cb458e94c9174a15d42b48921155a2a5c9078f78a993248c8b78b1d1f1650cc5969209271a2ab4a6492729dff234477f4f41a55e3d029e9d3d31c9944a64958e2322525942b70d6e1204e493485356539052594a6facdb91b7e37046fa5045a08a24c2b2fcb652cbd5d2e55693e8a3cf479cba75777924e45046228c2f192e568cbbb974aa35b24ec83382d323593a9e3d38930ae4347ccb908ea69ceb1ffc39587f8aca310248ab51d1ac422d94555900326b64744b285497ab72525aa25d0cf22a6512a91cc81324713e569ca9703210e3e528acc79d22b145569199010a2eb5b3c77757439256384c08e91d4ae3f5c7c49555c592621ebc329919eabe35c0caf895c52e85554e9d391a2a95324c43258ef70f3a4b4ab54d5af2d515b3697387af25a5589ea82913cac43588496154adaa86439aacdd59b059252b2904cf7f12462cb48b792089ffb2494363932eac6f5a5462295a32c6e5c0c7fe96ce9d273bec7499626a8972d9464b944aa67f24b420e836d267d4de69e28ea926f15b2e44687812d955b6e7cd826d067e5b6aba4d74920513bbe5b2975b1dde5b32afec9272bfa47da77bc929125e2e8c47792c31dee248cb108b65165e55c449294a9274e5a544dd930f1242483c5568cbf2216554c4788c971a2623ac47296830f3a5bdc54b8c4522ea3e04b9591552df239d441594d72cf65e1c9978f6118621b0c98b8801276e491c9a095ed2c2e595cb7590f31e4e52149fb5155925e2494b7b8c4525864c3c490920f152e58845d18aad2e023e04b958c971a2624b44958d01202e37e464094111d3e4ff495592b3201e49ec6d695b121e64dacb7592dd2c023b5c61880491d465374a5a8b78a62f58845b2866b0cba2de45c79316a9535d3c80194a9152d4f7e491892d083a0db4096814927bd3e4e7c9928922aa2d949545791924a1aec89e541f9eda507c9474ef7924a178477b4ec59242483c5568f811d8a58845964ef7924a1b1c96188eb11ca26ec79a919d248a3924a41950512423bdc03c971b01d25e4449392eb22c21cac772954b12521cac3ce96b29def249436389bb248a2ab47248a9711de4b0c490920f27d22e8cbc28ef7291a2d9485c96592d2a3e0480a919d0d7623ac3588f350af2520ca47892f2aa623c464b8d13125a5b848428929190250744958d0106aa42a4ac5922f1d3e24845d18aad2f0a4fa477b96592d2a562c80b936b254e55a465f90f2a15324b41aa901717462ab4bc293e91dee5964b4a89251a263bf485497331e1a44bc596970924d64412917c921258603ac655922f1fba05ac97b94c12b01562e9ca958b1fc230bc19f8dfaa10b249436389bb248a2ab47248a9711de4b0c490920f27d22e8cbc28ef7291a2d9485c96592d2a3e0480a8f350af2523c497955311e2325cb7095ff1b7a2e8c556978527d23bdcb2c96951a2624b44948c81283a50f44958d01202e0d548549085225e2cb4882cfe125d24dac76b92a7193e4aacb969104a7c724b41aa93e32e664f6aac5cfe1272a09b4617541f952e507c556522faf2648bc89f5553aaa622c44dd87350e66562c49189252eba17843638df1233a1714b0485f51ead5d7649285e11bed562e47792c32aa61cac493892f241a24b41b493bb138e1cdc45588b1116623ac47289bb2dc2562c20e91232b9a4bec4959043124a5d7489b814b12423e74926952520a609449b8957d272224a4a289459053a0a5c7929413243254e4a41887b1fd6480c3fe954aaaa722ccaa9946b1249554e477892d125e0da49dd92c32aa624849268e1d124e22ac45888b311d623944dd96e1124a5de449288ef125a24bc1b493bb11e24b0caa9954d124249349078aad1c3a30c449396f1115622c44598d1311d623944dd96e10d8e523c8b3913d0bc24cbc54b85792356411c783908306d232fc618892712523ebcb598197262a399a841c9290d76178436396b30de6552c80c9219243a21ec7f7908328ed46ae54b8369249a483c65f892b12524e8c7d796b3032e4c5473357799246448c20e96292b9a5db47a58e651f4e3c1c12893712afa4e4449597791252516479291ab2d66412443d8e2f29ae4432732d5bf27463be2717ce2f1249387665f88ef2586554caa68c312de222cc4788d1311d623944dd82e305ca24a4b59892528d638744908aad152e483c7329315125d3996b7888ef2586554caa68b6511662494a358aad2f0a4aa44788e1d152e248490793e917464e9c8d1969512525acc6408cbf1862311464b8d1311d623944dd8e6511de554c2298927224624b2732cf81276e3f8496e8e9f21e63c9c732531596ca5e1495493e917464e9c8d19695190224a46228c972eda3e049db8fe125ba3a7c8798f271ccb249449186c7174648cc89e85e10d621aecaa5934120322264b2e8f571cca327c336865f219e2de45c796ad2cee4af4ad4d2af2c2e) (ReplayFast.packedGroup 6 0xa74aa0816102a601e478851a39902249471090432d062a5cb10879d06ba4eec8fd946b155a4fa45d18b6524fe4aa46f191a32d2a2de49ad96b3197e49343258c452c5239944968d112e2e4d64b918ee31d9e3d847ad932f1a0230c45978801192e1b0cad197012c463c747ca96ff25ba3a7c9db90f3254e4d94b3f965f2909388649289231c423b3c4964e21997e2e8c7108c2f165a55345b2910b1f0e55c4821864b12461b1c64089290f3a54ec4959017124e4b0c6808b790bc25e44a0f91671d9e4c3c6f18a971a26248455697012d2a483c7c0945f272a4f748a08e751ffe568440b8c97188a5ddcb8495f52125388649185e11246410c32593bb2a765534961892b12521e741ae8e21124249343639353125a5e449078ba3165a392454b9701155a3e045b29571251e378cb4a84092c4e4564b8d917308e6520c8948c812b160104a4a930125be42e480a80eb1e122de4af4956f1a26467496b8cbf1a023bdc9ee908d1be64ff47ae88ad2b123b4c76486770b8a386a7aec6b11256102449186c70c963d749e38f05243e3e9ca2753c7988a248c49589291dee192cb4688c9081255bc36393dd211a589cb8d958f0af2520c65f94d72b5e3fac9e396a921023b2c64b9327257a57d43b390f32a1a30c4ad4553baa7624a2767c9250c961b1cb8b932eaa77249449185e12a763b3c41494d722b13b3e32588d11dee5a3284cd0cf22a64262821d043125a2494767905b12513b3e9618ecf287e1244495835d208624b4492971727760654239924d273a5534a708927275e3e9cb0781d727e94ebe495835d277650fc821892d124a5c5c248939d29c24ebc4934ecfa87e1244495835d208624b44929717277624849ce892929c25dfc4938737275d50fea1f8ecf1e9624ac1ae92c3208624b44929717277654c40ca8473249a5db48a889232e6a3c1436394ef1c361cd47d1543f92423d2c248892b06ba4b0c821892d124a5c5c9dd819508e64e74494943f05c60b94aa691512eda3be44918f051c064fd436793ef24960724457865320e6584449391b91e6e4b7c9704fa38a0a580c2fc8fa29d9f24ac9dd8db51b620b8c76750439252410c3ce9347124e24943ff96f7124617847f49717213e1b1c79a4fe9a68e249c3ff879d20864b3c7f48e4d1ec14d1e247892520865bdc491934727764834b1a85752e2e24848839781124a58d42ba89210af615e4b8b85692906410c136848f2dee248c9a3841b06d24b8c78286512c4e5c3cb8d892b25725c7c87393e51df203ac03b9112a5c72494b1a97172086535c96792e2ac6b410c49296f7124617848acc9250c961b1c79a5347924a247c2b49346aa9b55349614fe9925624a43ce89271fd222348ac9635280e4d3a821c9252086248c494879d201246cc493954f282a1ffc2bc857b20fa3c143638efb0dde17848fb87530ea21d2c3bd8eb9243a22b49c9507d86d24eec82196912a9a41f46408b2d16ca55c44948ba32d062a5c7b693a72346325cb4a879d201251ac5568921241e248c7c08fe11d3e31148d98c2f25ba32fc8798f27124e45049db965d193e3b8c68994150af2520ca6e924d26ee123ca2991c32776410cb48954d20fa32045968b652ae224a45d19683152e3db49d391a3192e5a543ce900928d62ab4490920f12463e047f08e9f188a46cc61792dd197e43cc793892722824edcb2e8c9f1dc6344ca0a857929ba4ba49e993d92f2a4b1481496ad1e825a1ca7351c3a386373c07592e927a641d4bca9017290e41028e1c3692776410cb48954d12521e7449394dd0ffe248c9bb848f27a641d422091bd238645446e691592e6e41fab43ccab195a57fc1749686a367410cb4889292d061e74804946b1242248c8d986c70bc24f0c9268fa71e0a24a4a4194d713061e7477b864b2c4e594ca9796f322c60a0476353c38c963cd28d9c64b2086248c2f091b329061b1c79a51b3a7760da48d9904312461784b4889290f3a4024a35892127861b1c79a92d70af254d41b493bb2086248c2f09691032a24a43ce900928d62484363919d2ed21ac435d96832a0a54bc79a857925ae553c96489290dde1ffcb8e8eff297e473482a52c992565bcc964840927823b1aa9ad5351dee3bfaa9ad54d241a24ac96484732a6a4fd2bb4c3692776410c49489230bc21b1c79a857925ae386c78292c91dee3bfa964c195125611cc96491512e69402682189230e6a1ccc80497690bc224a480486c71e6a15e477b8efeab53320462294852d5a56a283ec9292086248c363904320fa551c39990092ed2248c2f08f350af25b42bb4d3bb06d21cdc39589272366410c49185e12d2255349068195125611ccbb48e35259210648a8953527ea3be403b9533039941f683e8f5b20863814490948310261e9c3fc92df1eca248cb0989272aba24a2b09c92b08e60da489495052c2541f6409907d2a8e4b9c32595db1c65410e20e8369277624a482193eb1b620b8c767892b12522494b9195d8a7d74eec1b4841d1252410c4929683123e1e749f583692776065449488d1124a1e74829976d28d62484bbe82091dee192cb9181e51f8e594c891968d291e249c415904aa7d7414cbb6892b28d651549f5944512423abc49394dd2c85410e4929683123e1e74781924d12421b24bbf93890e6e19448219244a0a71cdc8295535924e))))) (q (q (q (ReplayFast.packedGroup 6 0x24ac84a8cff2d0243243cf879b190234448318ba3124a32fca44909d152e30c49f49553274e5a5476f8e009b8b2484b6f9564a03b2cb495d514b9252452c680892b174655345b2901d152e49fc9548b1d1f124e9cb4a9553123e34444968925132232fc622955d22a61e4c9d489271862568c6e28e731cf63c142f285c9226a2484556920f1f024edc96c87db27163a6ca668e8f253e4ff4955978b1b5a56c4879943b2dd54b66495847311ea1c4c40981950faa4934abd86691f4e425ca344dc5aa9a4074492955d229624ac4938409125a1e4c239891f102606544c891171fd6520c2ba94d712423c1c763924d1c8a0c041768dc5271608e48b192d8a8773204b2e4feb924a204c3c98feb0e2650ea8a5c92d0e26204c49296df12521e4c97e8feb29ae50ee3f7930529be462688f87b723114076b888928a9e73444496892b19fe4254a795329a1e63882bb0cc971fc23a7c688892d188a249c6188e0125ba348c69290f310ee42348759760a13b24ac4e4872b0df6223484e94d71e5a13bc9918f692e7d380664b8c451fc24b7474f8e00a17b24ac9618195124a264439593cd2a9e59ec37d96b31242205c78285c90b5a209485e93292af658a4491889d2039459661884092a9a26447228473258606547488c81174612942538cbf16ca31148a68f33215a563c8b293f52af62c7401f943b1f12478c8a5838907024dd477e8d011a4637749b391e12e155d869db965d193e433c95296ad1fb64abc71297612f1552ce87992a529654b2e87994b39a0224ac4968d13202e53ca951d2a324f950ae58e942b2e99516e939945b2e0d51ae395946b296624845568a97241e3e0293dd0b922824a52899d1332cb952d692c8819296959b65d1958ca31f06548c751f382363e9a8a1d62116ca2c747c592a92c0a4e9abc4c6c92f114cce496848d06d2409ab19c92f1256567cb6081972c65532e24894cb26663e740a4812b228647cab02cb1d1f123dfc54b8aad2ab6581435c86c90e66537cb3651359ee24c3a8c4c8f523115c46b888924a5434a8489a927b1c4a4b2c884527d988a30bcbbb92dd1c034ff470054f3a55653ca700d2ab1c0153cea79978aabe33a3caf893b719065bdc6224e019c025e2a779cf7b1b5a5e2a9ded00327794e469619391124149ee93d8ef324f941b693d906d22e15e2e93d978b25655b9eb7391c09c434a947109438ad075a0c96156e19dee3884b7050478bc2411a749d5af1d255dbe1ae8e212edd5d0eba192c29d8f3b1c48f5597ab2e249295cd2b925854a7694e95c6a72f20949cb50b188e642c449857ad841a5eb2b96d72d2c9958660ca8e212c3158c6b188ed69cff39fc76b551584e25452760c4ff1d8145d65b291749d3316c44408e98a01f2c74904527ba4f6403ab94c9232c422d94ab8527ba4f63884b9456cdad9a24c2b64ce212d91386e49886c70c96523c86e8e1aa2b345644984ef79dee24c2b7ace212de944d67109134a7a338849e8529b9c424a6a9a2ce2126895b8e71096e2a05f38848174fdb9c423f6aab9d57312613ede7db8930ad4f3884b5353679c424d9a779ce211de55e2e710978aa26f44dc498506d9c4241b2b4bd69712615e9671097a49d6f388475b4f979c423e5a722ce211c895056a0a8930a09f388482750d99c424362a93ce212a4d5b0671096c0a18f38848634de99c4237a27a4ce211e914a4e7109292a453388491450319c4240c2acfce212b3d432e8658930a6b34d644985253a4a624c2bacce212eb1555e7109556ae8b3884ba2557b9c4255eab86ce212e1956b671095acabbf3884aef559d9c425672942ce212509532e71094ca9dc75054498542ba85624c2999ce212665409e7109026a3471eb44985321905a24c2920d2411261594e4648930a7771ebc4985473919a24c292bce2124ad37863ce8930a7ef2084498572d905e24c2bb2c9310ca61e94bb24fdf92463db49478a97155a52847ef52c7a58e542cb75972d27ee4ab468897a1202e3782710ce21125d550678d95caad0703a407591569c43388449289210c964c3a710ce212d062494b7b8928ad075a0c4945391a72255040af816128e55a0e49296830f3a249471093bb249a594c171976d26423884b29844908b21e74492864b1dee4eec8d191fb124e51ac77187ff29c253744968df929f6520c20e8fa12902371c7bb90330606524c912532192564c8482d8927224624b2b41d683123d594eb2991a31c425884b29835d2e4620143ce9043124a192c5d18c4516ca3bdc5bc8927185e4504a6e872b20be4c84a808fff197e5a0c8168ee3155a58ac6808c971f264aa44968d131bf24fa49d58f87091a405c6f1935b1eee254c94a96d329f65ccc9cd95a32eee3c2481993fd26f23aec955958d276e3a3c9dc8c8121e62c74b2e974d193e4264b3f5653ae46201449588d10f3a24943258ef71ec2594c8f4968ca64323443258ef72ca65a34415967aae473884926879d124a192c77b93bb2d065c8c4928e2127765a0c926879d0c963bdc1ae91fb28d6468c4939669282a53747719483125a37e4b15848d083a56fc9d594711eee254c075939b282640cc800949326415c8e49597232ca62344a7b892d2d1a123420e936f105659eca6b89272c524834ae69123285e3be47d3940b26e2545c97a825127224beca28828d26ae) (q (ReplayFast.packedGroup 6 0x5974b0b92c6abb339e48c7553792425dfc399918e9b8b325ca4252a3988a5cac65f8927185e4504b3492a2a74b065440c8921041252d4027924d01165e3685394ca9bab31149db8cff1256491c6ea95c121e64ff4ad892af2f1636b4bc69693274a41dcb0b8dc4a35f24948bd891f1322452c7e091af091e0654aae89272c5224ac926977d217a54dcaec83052eb24c2a85ec92525fa5b7ca6b8feaa35f249449091af231d3716b428c812a153756b758c811ba93f067e0954d19022d94492917b152e49fc954892b2296418c5d184a5094e32fc58e8f892aa64e9cb4a949b1b8a42f4899902f25fa344a817d54d20c6526c5d18b65124a45ec54b927f25522c747c493a72d2a554c6408cbf2e7644cc689918f2a9a2d94492917b152e2e8c67f8cbf24fe4aa47c49553192e4e9cb4a8fe11d3e4ff44958195212a5b7c700967b29ae249c7b08801205e24ac74e8ba3124a55346558cad275a1f7c3d987b50fc65e8c90c92bb2c7a218c4269309165e438c27f97aaa05f40bc62c8e852cf243fcbbe901c9f83248449291af231d4a6e4918b2d25d144ce62293b719fe24ac700913325355cee65f8c811fc2311496e90f319fe325c74f93fd12563b5c64f929b1a2642549b28df52e765e54a85529b9fc2311496e90f319fe325c74f93fd12563804b7a929b1a46349473e8f0b07aa4244ac7902ea17b33fc65f954d16ca24948bd8a9724fe4aa45d18b1d1f12554c64b8c81274e5a54831949b1fc23a7c9fe808b123e4934495914b188a30c461793cd0ffe53744468f610af242f44928c310ffe3d84a4194dd279a30bc67f8cbf2a9a2d948bd8a9724fe4aa45d18b1d1f12554c64b8c81274e5a54831949b1fc23a7c9fe8dc51256452c2478195094a129c4c88c4525fa344c7e08d130116247c9078a9712562d949c28aad152e247c69194c7259a4f529c2d2ab270a04a40ed90e8a70b344c556808b241e325c67f8b652f1636b4ad890f326d64eb49c297a30822499c7f292cd16594e169c295e52d393f0695e96611dae4f4494d8fc1195542f6a6b90bd264a3c142d68d1328a65664b148f7d165a4ba4b308ed727a23a0c94d4dc5aa9a32045d18b65124a45ec54b927f25522c747c493a72d2a418ca4d8fe12aa6022c48f924d241e325c67f892b2296123c4c88cbf188a36f46e08e872bfe092cb49943d27fa371464b892522f62e8c58e8c812bfe24ac6e08dbd2d26452c1258e87123e483c24789911e025664ba391351d8937166e28f0526d643cc9b28df5219e327cb2e93b7186259ec97e974727bd3716a298f9d1df253746e29020a93724948bd8a97163a247c5d1954d16ca563477390c7a35e463a762d16f19fe32fcaa68b65152e49fc9548ba3163a3e24aa9943d27fa4e9cb4a891f188a3b147f0936b21e64d946fa90cf193e597476b93b725d230bc800d629165937d667f92ad1b5a41b2ba3d16f192e55345b2917b152e49fc9548f892aa63204a1e93a72d2a247c65f92fd235e344ca9b8aad1d8a2cb4ba38fe11dae5a9a6e2cfa7124d452eaa68ba3124a32fc5b2892d1a22452c9618929190237148bd8a9724fe4aa46fa918f12422ab490793e92aa64e9cb4a9001174655345b2914b125224946e2917b152e49fc95492c31bea463c490920f155a4fa49d396952aa6320464b8d11125a32fc8638dbd1b823a1caff966f287a3e047f0936b21e64a94955949b197e3114b6f967b2911526e68095b11b5a41b2863d14b2586553423981951d224dd44948df5231e2ab45b289251b8a45ec54b927f2552320464b8ba3163a3e24aa993a72d2a3e047f08e9f174655345b2914b125224946e2917b152e49fc95493a72d2a554c4c88e4505c611cc86392c3032a3a446fa8c81192e34444968cbf188a526c6808e252dbe535cb3d8f33124e30c4ac78fdb211a48cc92a976d1f4e4592a4dcba32a9a2d948a58929124a37148bd8a9724fe4aa49d396952aa6264472282e308e6431c96181951d2237d4640892d197e526c5d1954d16ca24a4492917b152e49fc95493a72d2a554c23992c3032a3a446408cbf1e0a59ecbb0549b9df23c047b8913529363d2c8a893972cf65d82800c92b19fe4254b6f967b18623e04700518f924a5dfc39a9134a93711cc8638ef9032a3a444908fa12936463c75790010e6e579aa4dc9252a0a526c782925529ae248c2f094eea937248477c8f011ee2589c4918209293537d6aa68b65229624a44928dc522f62a5c93f92a919024b0c64b8d11125a06545d18cbf1e0e1ccc97e91af125634044908aad08e63a44907924d01164fa4aa993a72d2a3e047f08e9f27fa37d4aa68b65229624a44928dc522f62a5c93f92a917464b0c8d78921241e2ab49f49553192e32049d39695125a4bf47c08fe11d3e24ac23981951d22344465f925512462cb491992e9211a3b5c9b593289beb3be47578df512ae3c7c6de8dc128cd3c7e7d08f1f2cea5ba481a916b124644947bb85e1265937d6aa692fd125611cc0ca8d010e663c1c65f8df5200236f4a33d5ff2cde4dac95590f32b6236b4836500188e606546fa8e91231e24847d08ef91d5e4004a338e0ca91330c47ed4dc5925224b449289912bae1e6c3cf892b1b8a24a44c895d712561e7c3cd892d124a5224b6f9564a9132ab4aa68b652f0a4aa48a592c3241e24b449489912bae) (ReplayFast.packedGroup 6 0x1ffc6178cbf0e5648cc910937921225e7a97dd2fb2dee249297dcdb11e0e4bec8c789212c422d9458e8f8b2552483c11b892b1b6a2e8c4928c8119fe38a4119837504e23c1c8a9920d094e5c44b348cbf152e30c43c988131f124e9caa99695235e42f48c7892d1a262ab420e8f811c8a4ff4979848d28a248e47fe87f529064e44abc829d052e582a91cc92d091a204c3c989251c5208cc91c8f3d25f22014b059391053a55e297dc27106ea4bec1468c59188a0a7c61893ff252a0a5c2028e2d204e08dc4958ba3124a320467f82331b6e36c47839153241a58845b28cbf22865a54ad197031be64ff4b86892d29e643ccb75965d0922122418782fb276e2de4b0296df26b6535cac6918d2baa564493b4ffd924a537c5d18b65163a3e2c9548f89274e5a546228f81281a20043fe87eb265e3ff436586c3165e53e474492ab1dae4fb4bc55349867e4d2286ccc972c024daa722d3951be55d4674795c09c27384cba8556b9d3e55ac6f9560ba90615a4a095235a46a1fc43fc94832c155d2664b97952d0a327cba4505992564b0caa68b65188a37a472882e505c653844948e75290659a440c8921155a483cbc292a9124a15a454b93e9274e4164ab2892f1c8a2de47bb86c71746248cb4a841d21b25db47ee96232c52013c704946b1e1e5cacb3096e29c8b24944958357125237a47288e75103224841728e45290611cc961892f0ad24964204971f2d06392c8b18eb71f4e58a49c59468a4b324ac4978ba32a9a2d944948de91ca239d440c8aad2f0a4aa49618921241e39142b48a9727d24e9cb4a955324b23204a418c97202e45042398d01197e311461796772eee5c1420e90d927fa013c827936b21e65e9464f965d1f024edab3bd141188a2e8caa68b652f0a4aa49448c2f1f0e4a54b348c970ffe1cacab28b792a6e4b0c9078cbf12464a3c919889d0bc2530c9d38f51152e5a549bc90911f0259dcbbb95a3276e4af49fe8e8f2f2a4dacb4290f3193e4d9486792ad1b5a41b282cd54d16ca24ac4948de91ca239d440c8aad2f0a4aa49618921241e53844928569152e4fa49d39669192e49643ff948319021cac6808cbf125e2e8caa9969520b2248464b892b190237a4728848d08e64b0c6808cbf2902107486c89532c52413cbbb970527fa4dac9655481a9024b0a82ccf811fc23a7c9fe90592dd643cc9a25059955a4b0c490920f17462a5caa68f8125363b5a827c921091a24ac1ab92c3195657fc82782e920b23f8c7d04e45a9c24b446f45565aa6e4b0caa68b65188a418c497956512560d7423991bd2bae45ec54b927f25523914ab2892f2a6e59a4493960d0aea4532722c08b1c8a2e8ca6e8575279a453449354dd955a5bcc9f48927185e4e9ca7094dd2d2a520cad1949b276e5b8c9cc8f45206a371c7bb938ba24a5342ab2d29125fa5594b6f938aaacb5b7ca9b929125fa24bca6b95af2aca3bec79e8f012e6e514cbb79050a8a74b0c926808b24b23c04a2990a7241212440ca92c3274a5df498f91af1ca25d62904c923241245a46185209974655345b28aad2f0a4aa458e8f7f274e5a54aa989232412522c94d973aae6f4bf4948892f258656bca6b8f3d22964e94828560dade64a4497e96df2717535c71556f3925e4b0c906953712564534a4196f32e3607f4aa6847303ca4fd49c5807906ba06542489557250a583419682e72af60ba4253914b26c25cdcacc86c72d8a0eec2f08f25212d5bcea9b892f229a520caa6892b06ba575c8bd840908e606549618491250a579c253914b1b5e4fd4b7995ad03c2079c76383bd20cd579e495847306ba065492692852af63e9c8a591512bce5bca8a6c92b06ba575c8bd92c3229a3d843ff9454ab0f561c85a5455aa9a24ac239835d241a0654aab92851e660b8c253914b2de63b1c75793f528aa0fcc8565291925e553494890632eca54dc7388e771c7a247c9078a972bb22ab49f48b6524fe4aa42bc86491dbe06541ae9285265e452c36395992ede248a76fc92b212a2e8caa98edf25225534bb28c810af21e7c7b0864923122d947388e771c7a2a5c93f92a92a6e247caec8aad27d24e9c73c904b1862249c65f8cff1f822e8c99796950d8e38044918d112c520da4ae6970ca5235d94aa68b651ce239dc71e8a9724fe4aa4a9b891f241e576455693e9274e39e48258c3127fe15e43cf8f6116f219249ad92912cbe39e473b8e71209630c44938e3d123e4ffcaa68b65152e49fc9549537241e576455693e9274e2de49ad92910c925d942bc879f1ec21ff44008f03197e31145d1932f2d2a1b1c36586c32b46248c5978f1d2c525c04b118e651f0234449db8f951cee3faa7cacc9719023e54ae092dd21e64a94955978b1b5a5214b56565f925642545d1932f2d2a1b1c59797012c463e048c48c81188a568c7ca965ea3131e7c40987132311597e67f8cbf188a4edcad195c127fa553464b8e0125ba344487993651bea597cb9d5485acbe5212bb2d54d16ca39c473b8e3d152e49fc954891f2bb22ab49f493a70af21e7c7b088011cf2412c6188cbf188a5d94497965126f6594c3da87c119022e8c997892b1a0232b48c596952aa6568c88f8e791ce25d942bc96510f3e3d843e0918b0cd24cba88fcb7926b2447c36386c30cb64d6c64b892326822e3cac6926b2c4657c49db93fd257a))) (q (ReplayFast.packedGroup 6 0xe744968e3712523c1cba1963f06220c2ca9b92911f424c948c7940b1b8e15ec4918f712c4d42e617196c4a1df39fcb5356c592522494b62857510323cf4399918ead8b4b0c5d1954d16ca2c747c592a92d8a43bc54b8f89274e5a5485c892b124a24bc1ae84732e8610244ab81fd1a0232fc4908aad241e3e0480a8e431f42567c6d984a7265a5bdc95c833f12462cb494d8ef922de58e4640811b22c65044ab591d5211e392c9fe8e5d18624d0cb7590f329462de48d6927724de379a996d2c3124a24bc495954d2d8a43bc4968e4306ba11ccba189211f42255c6d98ba316ca2c747c592a9152e3e249d396952172483c5568f81202a4cb4aa68b65155a4b0c58e96c521de2a5c490920f124a24bc4958e4306ba11ccba18fa12b3e452c5bc95e917463e047c592a91f124e9cb4a8c452e56129c4ab8db32172405420481fd03fe340465f96291df2046c8b1908f1c964c0c6408c312be24bb4ab596eb27fa43cc79f92c3241e2a5c492892f174655347878e891b72010402491c7165d3cfeb0b950b25594cb649185e1113a1b1c7609627265a3cfc892870d22a224b42e5889d2a9a24ac1ae84732e8610246808cbf0236458c8ea8e4b19025d8447a93a9242d454677c8fa722a2587a8d6cec72dda395c83354a3a946426a721c92112564b0c497840906ba08e4adb83d71c860f6c0fe81ff2b3e129c8d65115925624bc204823922c64b0c9268fa6a1df24b4492892f1e9e5bdca6189229e9f24949488f4f22f55b164958925125e4a4cb6290ef1ca224a488a892f2a0a3724a4c937ca22b45ec961954d125624bc1ae84732e86102494996c5077e44549ba8c81125207fc0fe8e6f2bf6046c7fc90f512423e84b79959318b14a4e253848725255b1649492c32d8a0cdcaa681fd03fe4f84495892f06ba11ccba196a3083a248c6eb82392f36530c4958c812a9a2d949618b1d1f164aa4497841d28664e9c5d1841b2aa63114596892306ba11ccba1840912ae340465f8a971c9647949398c312a2258dc9db956b2cba4ff4b7590f3268a0e9c1cd95acad47320449296a30af6179ca054dd7a5862494497841d124624ac204895703fe458c7fc8dd70d8e565c8f28eb6ad474b0c49581ff03fa4f84b6296a31bae400449596a325860cdc492954d08e60e048478de5125e10242f291bf1e5a0a0c8bd94129bcb51e4ac9941300823794789940b0aea0cec4905001a0025534961892f125611cc79b81b10812458c19b915b23c609b4a9051e3a3c609cc75b51e3a5865534497892b08e63cdc0d8915b081241648f15001a58624bc495840922c607f40ff93e12d8a5a8c6eb833712ae479475b56a3a5865a8caa6892b124a24bc1ae84732e8610247fc91d5222a06c408d979b171a372480085e70bca3cb49da56c5a58655340fe81ff27c224ac492892f06ba11ccba184092d8a4d84afd8ff9222a06c408d892919024dd45c68dc912423e84b7385e70bca3cb49da56e7925624bc2048ff906ba44540d8811b1252320480053b5a2f65bca800d54d12564b0c497835d08e65d0c6e489211f422e349ba94792de72484497892b152e392cb7992b91d6d5bce6808cbf25862e8caa68b65163a3e2c9548aad1efe4e9cb4a90b91f02405461893952ad64ff44908925125e24ac62293b72cba5bac8799345255a5bcca858b791d6e40049da4dc992562494497835d081254142ba86c91032372449785e70bca3d2c79696e69b9324942ba9184a5db2d94af48f81276e4bb473f52a1a55e4a82acec35d2b3a37248134fc39f8638dc8964fb39f664a447db4fb39f6653a477590cb2e5a571492995af0f7a59926f1d54d16ca178449792c32a6e51e454b927f25522e8cab28b79241e4a4465f8c450aea15ec556931327d224ac6808de32aa611cc1ae96951b6a4834b1484091c5251fcb8d87370e5637c48fd8b1d1f0230c478284a724da5cac9db8c811df24bbca6d82372b8204748ed90b522564ff4ac783371caa5974aea96eb257a43ccb0b8de6a8ff24bc948857b262624ac1ae847329061784961953728f25dfcab286c7241a58a42048e2928fe56e40cb95e3261a3e9c35886bb1e0e536c11b94d7023a06a48ed935d22263d347d084a72a514d76782954d125611cc2e5889d125e4d749c0921f1faa17d42fe85ff2db2383c892901125e25c92808c92720221ffc39591ef20263b9494b547faa9a5c6c495892f08124b0cb14835d08e6520ca3f8e131b6e09c411b91db2922520c9cc8fdd2d8e058c8e054919dfa38dc1718e529c2724ac204962906ba11cc77c976d0236458cb0791d5047205bc7098041238d379ea8592ac9b6b24bc961953717465594aa68b650bc251e454b927f2552483c2ba8aad27d2378cb4a92910af64c4c5bc935b197e3b046228927185e36d48a087ff0e56568c9bc958d2be24b748798c45185e55345b293e926b656349db8d01197e49fc95495532eee4ff495697491bce4af2956cd0112564ab4bd094912f1538a649792910af64c4c49584092a6e4b0cb14835d2a9a11cca4195052c4e578c7b8947f1e0e3be4bb691632c1e08e40b7816b1f423ca28e3c92b08120d742399629261a51fc77c976d22c6583c11c815b1dfa3e84ac991c6a6274bf498990469b6b5574493579f9ec21e6c6fb4ec1913a3b02910c925125e5bdc64b8ba3124e) (q (ReplayFast.packedGroup 6 0x2de458e8b6524da5d34948978525523dfc9d396952aa6102472982711f4e550488a8fc522c63bf4bb082811c45394e72992c3279a2484907892b17462ab4aa68de325ca58a449489252dee4934732892d1e9e2a5c7c0976f16f22c745b2926d2e9a5e149548f7f274e5a54aa9840906ba11cc97c8e53125224ac5d1954d16ca2494b7b93cd155a5e149548de325ca4b0c4909629163a3dfcaa98c81274e5a54907924d1cca24b47a78a971f023f84ab5976f16f249b494884a71a2248341ae8473197e56e4228930d1e0e536c11b9583264a04740d4819f1f42444c5c694831f0a5a7c95e8f3d1eb25c4c35886bb1dda3b5c4088c971e3a5a9c9d697671e294be6ba197610f26557440996651eb24be4402971b1d8e561a711d15f1c455d866808cbf125232047f0956b27fa34444968c451256553464b9761228257d487995b12f425e2c6d68d231a4a0f7c43b8875211a3e64b318e209ca7340465f892912562e8caa68b65124a5bdc9e68aad2f0a4aa497292c3124258a458e8f7f2aa632049d39695241e4934732892d1e9e2a5c7c08fe12ad64ff49488d112ede2de4622835d08e61cdc39595af18623c149768f9d1df25baca6d82372b0643cc08e8e531f4256c4bb0831505ee0c4cbd093a91e925d64bc581a924625b0a9e6c929124a15d440c8f3d0e66463a830d59f20c206640cb8fa6a5cb24944938929125624bc9729059125e5bdc49185e1259e11cc1ae9681032a249c3ff93cd2a9e3d8444e876d290655b47df8f051eee3d7cabd52e59252249c3ff92e50aea3fda972d2e5192e32044938f6d22823ed46178c45276e597464f94b1152e49fcaa68b6525524a245d18f87252a2de46808cbf2e964e9cb4a97052eee4b749fe90f3255a2e8c4948c812a9a32fc84c8b1d2e9941664959527032a41648a54f6da9622a5c93f954d16ca4aa4617892f17463ed44948c81197e5bdc4918b2d1eda4e9cb4a939525d224a449796f7165a52c454b8b1d24e63ed46408c2f174655345b2927f25523db49d39695272a248c9b685e116f24b9464b8cbf228e42fc879936b250e3a8cbb952e9a5d24d0cb7590f3217f24a449796f729622a5caa68b6516f242fc6808cbf24fe4aa49448c2f12562e8c7c38f6d274e5a54a2f8c811f6a4e54ab593fd12464db42f092e5268a488495652e5924e557449454b1a96224ac4978ba3185e24a449393cd155a5e14aa68b6525524a247c385690d723ed46408d01197e5bdc62291412aba3e5c9db9295192e2de4b2e8c9f25ca53d4a4b9281165e5a5499b970527fa4b7487992ad21322c74b8354b1a986248a972c9291e9e41644964fb5924e24a47da93cd12493ed69618aad125e24944948fb52dee248c596928f0bc2544497297009f6b4b0c490920f155a249c494954d17463ed482c892d1e9e2a5c7c052e5a8f22a5a7dacba32a9a2d940ca8b7929ea5634ba5935aa9eb24ac1ae89270e5624a43ff8473171a4f14754819f29ea3ed497254a1ae9e400c54b8aad294252c287fcb6521fe5182a58c819236e52c4bc456ebadd624a299bc927125e5bdcaae97769bc74b0caa68b1d1f162d9495492891746378c0ce8b8d032a2de49409695251656e4492892f2a0a340465f95e3261e248c5978921155a4cdc9078f7f26b65bfc80a91b5152e3a24b1c89292dee311492396612b824ff46408ed72dd643cca7097952a164ab2a70d2c31bc656e498789212a0a578c49181a3125e24ac23994db2c524c328dac92528f217942f38e3d1251378e9618ba32a9a378c4908aad241e46d47c094e1152d46d68da8927250a55744945285a50a5b1462291b5185e2e8caa68b65163a3e2c9548de3155a3dfc9d396952b46491c9db92891f0e249c8a092951a0232fcbbb92dd2e924ff487992ac9bc724948da8927279a24a2942c92b125e0d7494295051bc65264a6192e8a50b4a148da89270e562494799977f12513ccea708a97165e5b148da8927258624bcaa68ba312422ab49078e8920b2452aa70d1b5124e5b1449589250ad253846f4892d1e9e24a26f1cb2d258624942f091b5124e5b14a82949912424164926892d2816378c49456c5ad8a24948da892f2a0a24a4b7b89232ada1784363864723395b16492892f2816178449196f7125155b649387ff0af61caca6b90b30dde55b2bc7cb651d1e5e3c95f51b5a36a249449796c5290624a4b7b89230bc2502a8dad2c32a9a5b1405d8a9701622b044929483125624bc1ae84732e8634048da892d125254dc6408f33124a520c7839291264a502a799ceaf1e0a24b458e8f892a9a2d945d18f8b2552554c9d39695124a32fc9488e2b1eea502c55685e71f023cb4bb087ff1ec146d6494892b202e4b0caa68b1d2d8a02ec54b8f8916ca2e8c7c592a92aa631149d39695016e02e44929483125e0d7423997430812340465f91b52b3e5d1472882e529c23ccc6408c312b1e4c74aa6892b25862494497835d2d8a520cacf84732e8a3ccc2049173091a4a4c0fe81ff05b24d84ad680a52a6d4c7698e8fa728ca0fcc08d960f2e9a474c6899366a36b24ac961892f25265b1405b80b9290610241ae954d03fa07fc239879310265574acf848d2e8a1fbc1768f330e6e45cc8da82d905ba4d84afd893b03623f5ab62c92b25862494497840906ba5534b6282372b6e11cc85c8f492afa) (ReplayFast.packedGroup 6 0x344c58e926d257a5dccba88e8f250e43cc79392ab2f1636b4b5697492dee47e49b6875b1fe936be4948daf0ffe17848fe8f012f3e47f449792c32c5202946d88f011b5e45046f18aad2f0a55345b292a92512483c8128ba32d2a4a2c2f0892906ba4b948c08c97197e15a42bc8a971f02405484795e32a0a1aec34e93132a8232044968d13091a4a6cb1c97032ad65c24b538ed7067e106c9b690392959423e4978ba32586483c6f18aad204a5a54bc2954d16ca4aa4944928b23fa58a42b48a971f0240542bc8f0125ca24a48c08c97197e423c08e8383253658e49199313211a344c924926b188a491c877508f8af247f478089291b5e1ffc97286fb211e39ec23992c325ca4c4c8238647125a20cc89e9745294e3944a0c508faa9a11cc961908f125e2e8c9078de3155a4094b4a978516ca4aa4944928b23fa58a42b48a971f0240547808daf0e561784494835d25ca460464b8cbf2206412c97e892d1a261234ba28c8124665684ab38fe1253650f476b96a6ae1348cc848970911423d42877cc8121dd47f6961924d190236bc39589290ffe178423991fd1e0a065c08d9103230a1ac435d94a722d24c0440b881125ca22343ff86fb0af61fb485194191dd220e48788ff32032486a8c2d54d258624a44978ba3241e378c55690252d2a5e145b292a925124a2ca618a971f0240542f08daf0e563c1488196e51fc255ac62288170d8e4b948c08c97197e4614855857b0af2477c989892d2b7e48ccb8496a7253639fa6d7cc811b5e4b0c926892f18622e8c6f18aad204a5a542f0892925ca3a6c6dd8d111a264e8c97e8ef91e021b1cacb95492b9654147b8919caa9324bc961954d0bc22e8c9078de3155a4094b4a8daf18623a6c6dd8d13113a493468893a31df258a449486c72a923d548489597152e2cb4780916f1f4e4834972918108e6325c5b28cbf163a403c9ca929b26864dac64f90f31e4e433c7bd978b1b5a4304a7392c522920cfc96a8051094e41747cd959b237a3e0a8a4d2e525224c4a74dd3ff28be55344948ba3192e2d94a1e8e9f195632b49d693950fc63a6cb8195a3188a45248075025aa9a2d94bc292a927d24e9a6ddcdaf186224bc961954d0bc224a46f18aad249a483c5d192e50d8e530c54b91fd1e0258a49198f81272a36ecb6f92fd204936ee54b8de3155a4b0c907954d125e2e8cb148f811862178449492e52302325c65f892d091a4a6c9a196a7275a57fc84690911b7613fc311913127c547f6363892f1f4e0d7423992e51df23e7478393a3046e47f44968fef2dbe22742e594d72aa24b447a44dafa58630c49ff892f2a9a1784906892916ca378c55697852552483c5d192e5230211cc64b8cbf1b5e36dc0cb811b2d82423c25386c729862a5cba593a72d2a517c79a92c327fe24bc5d1954d16ca378c55697852552530c54b974b274e5a54a2f8473032e046c8478929241e0d749729181192e15ec2bc9313125a344c24695bf1bd2320459692331f024e54ab5963f1a264b948c0954d08e64b0c64b8cbf237a0794967958f211a567ab1fd5672c7d3cd679a918528161924a6f86b10d763c6c79e8c81102e546cb728c452b463e049db965d2e0657b48ef96a71e2a07b4846913f2f2616c42df887927e1477e782892f25ca344468995bf23bd5b96363892f2dee4db4b72551baa36563aab3c92d19564234ab382e91c163d0ab1fd3952a9a32fcb538e892685567e6228fda9bc715d43678929265e537cbbf52e5925e4b946f1954d125611cc961835d241a1024492959f094e58fc925892120b2520c2b4971b279a452caf3912902364fd419b81e12bf54f3665f892b174655345b293cd165a55c449289230bc23f7c9d39695190258fc9258aad2586248490790590ad22a5c7c08fe1188a2de47158c3125da5bac87992331a0224a4aa9956b27fa378c972971b268a4ab4760950921225e9464f8c9727523a6c74496169c5724ac49293cd2c7e48cc4918b791a0232fc4948ba32a9a2d942f08fdf165a55c4aa98c81274e5a549258aad2586248490790590ad22a5c7c08fe12ad64ff4b808c452282557464b95f521e64d1476090912f4a327c7448ed6a0b324949e689230bc224a482c8c310ffe45a282cccbf12562e8caa68b65279a55c449289230bc23f7c9d39695190258fc9258aad25862484907905929862a5c7c08fe112521b1c79a86490c8e38ac64b923325ca0d7423992d12e8642349b590f31a02554c93593fd16f231149768c9f2f4945a68b4979ea0b3492c490963f125624941ae92e5125211cc9618f9720b25a047dc9454a49724949e689230bc224a492594df2efd58fe492963f124215d49e689230bc2492c49494ff0c8e3dd2b1fd2e5125658fc136959f094e4f3449284092a9a4b0c906835d1252378c239924d25720cfc7e5930d1e0a3c6c08d94d522c65d0c7cd91d5211e4c04a2c82391cba3e8477e804b2dda417472b8e27125a419c49d90a128920ca43ff92010f361e7c828559fa5ca24acacf81992a4e58fcb1955279256567c0cc92e5032e3e9c9e68923124a549c36385e108120d7423992c3289e3d4486a96331b620b8c11b93a323fa5b8499991db1fde172cace9216a79b24ac972906125864f34490920f12562e8c556954d1bc64b94b148929124a5bdc9268e65125a3d3c54b8f812ede)))) (q (q (ReplayFast.packedGroup 6 0x4cdc79393b726aa1ffcb65937916f2588c95e97492a3a3a5468996aca0c34d54492892f2c06248497290610ffe1bec4468e65125a5b7c97e94d71d2a4c8c7b4945ca0c3249449796031242473c49196292a9a4834b948b6517462cbc55690032dee554c62293a72d2a483c9728cbf1862568cbb78e6516f224b46889061094e42f47a78c97152e57cc7c09623276e4bbcaf692dd21e63c9c9508e21188a483caa68a9716f232049764e219c42327cb5f4e95a5ca4bf474a5355ac06249449789210e561ccc39a89271d2a24b4732d1cf124658a49268e649d2b473c491892f2dee4b949488e94ac07580c2ba8924ac07206479e8733231d473e8e789212c0624942ba9354a39f24bc8e789272c064b94b4889290f264b0cb14924d124a429cb7b91af2aaa1234b775555aaaa24a449796912c064b0c49285e1239e249c3c992e5062a0c34b7790c71b5e092c128977522be3f14b5e555592525a44497960325862494b7b924d239e249c97295552dde4cfcbba8fa725f654b28d7c19504125dbc04591af29955556b0192e52aaa40149895691ad222494494907b2c061e4c863507b974624a48e78c3120f6530c8b7954d165a2c7495d977316ca55c4556928f274e5a54b9892bf124e4ffca2f95c1125e483465f8f7f124a4b94afc8e9d0bc222747a893a89eff24b46898369124a17847bf90f31e4e5ab48a9848f19024d0ca8586c72466585cbd6825326da4fe4a41932eac2f55340ca907b239e30c44938cbf188a585c8758dbf1baa11cc7485153ac06454c65f8a97124a344c8e78c3120f65dccaa68b65165a55c494793a72d2a5cc495f892d1efe43cc9ff945f2b823c9cb5690cf0bc2483c4978b790d8e49bc73e8e811e12569c27f86231c2a44c4792892f125a0da48e78c3120f65dcc8b7954d16ca12349b694c5188a49dc87f968524e149be5bc91cf186241ec8b78a97241e2cb449789272a9a2d9465f8c812686542c937943721be596c91f96db18894a8668896aca1834b9486092a11a2642547794f7fa0f6473c61896eb19024d0aafcd6032dde4b929d4d6030e26227497288f50b964ea4afc55c1ab8224a283dd07b1efd57ceaf9891ea0f741ec2ba8924a0f72494367907b0c92191c7ba8928a39f24a4aae9602a7f3106c49093f9239e076c0ee945120753dfe5d18b1d155a3dfc8b7954d16ca4e34a61974cad5b5ab495796a52f15443ebb9955d18615e36926962904125e32b01c9250d8e580c497936d0bc2443c49496f7265f4cbca6f9088a21f24bcb01910f0bc245bc8d8936d0d8e378c67f92c3192e4b94aa68b65197e15a42ba857b152e2484556974b1252320493f920f2dee4aa45968f5725124e9cb8086230c4e187c8ba96ed21224a2caf093492dca30c4a2f943d27fa54449de929b26d64d0c8798c9f26ca433c6fa56e58af615d449092c30bc224bc363936d2dee3d5c31396ed26921784b72954ea6930cfc497841b091a0da497287a11e5a4d24b6f957ea21f443c97291b1125e580c20d825306d24b0c2ba857b0af22484926833f12523c2c49387ff25ca1bec2ba8921111a24bc025979722f23c14ab64f0b9e164c4caa1510fa5ca249c44685e112521bec3ff910f29a21e6c6fb54d18ffe3d82785c92712521ffcb018921067e17848d8892f083612341b486c71e163704a68872b2dca51c472887f89e17249c49492e5125e5bdc4468efd1e164552b01c9292a9a2d94a618a9724fe4aa42f08daf2c06344c5d191b11bc632fca02974b274e554cb4a8fdd174655345b294c3152e49fc95492c30bc236bca02974b274e5a54aa98921241e2ab4b018d132362378c65f8f812cfa520c640913318624b943ff872b2d9645049618a97163a51b4490920f174655345568f8116ca49fc954974b274e5a54aa98c45125e33fc64b8cbf1fc255ac9fe93d11f862de46898cff192e4b94aa68cbf2bea43ccad896f527f63f4cbc58db91d554f469728cbf24664a6c848966127a159f6a618a97258617846d794051242483c5d1954d155a3e045b2927f25525d2c9d396952aa6580c68991b11bc632fc6409133186259f43ff979e9fbb30bc7ee8c8122653f769618921241e2ab4aa68f809f870654490836925861074104977d1f863f7484d54058aea3dd473d918e9fa732046898c9725ca553465f95f521e656c49fd978b1b5a348c6928fd3280a5984bbf5603a5ca1784b018daf0af64c4c49451b1a5ca24b42f08daf2c0615ec9898928ac0717846d792e529de580c28291b0ac074b94b6f95af113a17842e586c70c3a17e4b0191b1a62624a2a8fd51f2362497cb8e4daf9ce239e42bc8df6a9a324bcb7b92e52dbe4bf4a6894d7265d46068a095f4aeff42349e854df8ec21dac79e532f8ec61db479e4de39bc624843678575265e24a4a6f977eaa8724b424695429bc755345b28de3155a5e1495492c3241e24bc5d1835d25ca46042398c97197e36bc4938c2f22821cac7c38f972aae24a46408a971ca21bec3ff974b1cea5acc8fb8ef5274e205c3aa888d1f625a5462295532aca5ddc6898f811fb6434c848954b2a0d3e1e6f18aad2f0a55345b292a9251224bc5d18daf185e3e1c493872b22824b0c90792e5230232fc5bc86c70bc22234a618a972e964e9c9ad969528be59f449486fb0ffe544c9a8979f26f215e4ac693132e62) (q (ReplayFast.packedGroup 6 0x1e4c9728f9d1cf639e478392fd260a540ca418575222e3b1c9ef4f9d9f3a400c6898e3d124a4934aae8c31188a4b0c8e78ba32a9a2d94b949605274e5a54ad1955316f2483c40987932c0633fc59792e5197e5c4479e976b0fea5b2c54b93b7155a57ccbc795c127fa32047fe53df9c7a557449392c3125e473c491848d2eea4f7c9e4933e9f3b2494a7f94d71e0a38f4aae8927125e4b0c8e789232c525dd47ce92fb28dd4c1671e87932609400e71e90bd25c953fe71e92e5217a24b2926c925239e248cb7b892e9c7b38f454b924d124a473c491892f2dee3114a7f8ba32a9a2d94b948b2f2d962ab480193a72d2a5cacaa992c31242483cb018cff197e3a24b3092472b824ff4a79960319fe32fca7f8925239e248c49796f7188a2e8caa68b652e522cbcb658aad20064e9cb4a972b249a4b0c490920f1c7a2a5c74492472aa65984ae093fd25ca3f8484a8e9d1d2a5b7c2bd87350bce5894a778f3d2f0e4a1c35d86b1102e2044879902b26ca436c6fa8f730ea6371461887ff2bb93f8649791cf12461074689924d239e2cbcb658aad2a9a24944978ba3258624849078e3d152e3a2458e8b7916ca5ca480193a72d2a248cb7b9553188a53fc64b960319fe4b9465f8c811fc255ac9fe8e511b7236fc9d6943721b243ccad893fb1dae327c86790c122325b22728cc811a26473c5978b1d1ca25b2c5569707124224bc4c88f09152e51e4afa8f4b240e563aafaccbf29fe24944978ba32a9a2d948e797292d962ab480193a72d2a248cb7b8c811fc249345bc8c97188a57d4879960319fe554cab593fd1a264b94bd496f51fa53c26b018cff197e473cb94954d16ca24944978ba312465bdc59796cb155a400caa993a72d2a53fc7f0956b27fa2c749268b79258624849078c9725ca3a2476b96eb193e43cc78495b127625a4c9fd96ab289637d29d8d2e52c0633fc65f91cf2e5255345b28925125e2e8c49196f7165e5b2c55690032aa64e9cb4a94ff1fc255ac9fe95b127f62c7492692c31242483c64b8e891dae327c78496012d26433c6fa54f3925a3a54a79857b0e6a179cb12928721e538f649294790bce179471e4f09a5ca580c67f8cbf239e5ca4aa68b65124a24bc5d189232dee2cbcb658aad2006554c9d3969529fe3f84ab593fd2b624fec9268b79258624849078c45192e3c24b1d944b21825b249d8942521223aa4b0e524da5863944b658921249a24948e78923125e5bdc4c881952296123c09895652efa08246ff8fc6a9ff4b0ca7f920f2ed553fe49289210aea53fca02576b924a2e8caa696cb155a3e04bb58a96ad9724942ba94ff28093946492892f239e248cb7b89251ca224b474a96cb1862479c97289251ca224b497e90951a2231145d192c3192e24bcb018cff239e5ca4491954d16ca32fc2bd87350bce5894640974f274e554cb4a8e012b465e34aa68b6517464b94728892d25fa5d3cb658c312062479c7808c811a224254492960319fe473cb9493a72d2a32fcaa98e01125e429c2f387351ce239cc961920d165e248c40c85031d2643843648a9723a2140c49285e70e6a438454b8e51125a3114b658c31174655345b291cf2e524b9497e974f274e5a54ad191e71902344484a960319fe32fcaa98e010af6589464b8b2f210e5c0cab593fd29e643cc9b58cab195a4eb488087e32ac2563494c96cea3a32aac8e88e8b16f240cc0ca961924ae532c7c08e5b04161054998578d9242421cb81956b27fa53cc879936b220256349ad8b79032a5e32843d2c3125e473c491954d16ca41dc84393192b1a4d6c5bc978d81165e32ba7ce711ce62494ba79003152e4ecc55656cba3ce4b944928e51125a4bf48188c4517464b0c64b892f2c0633fc8e79729124655345b28cbf0ffe1cac44696cb2dfa4e9caa993a52d2a5cacae989212c52429cb6f91b729ae4c8c277973f0ea61d343ab8edd204e55442e19091253a4ff4a7990f326d632047f051b7924a394474a892caba74b9449295d3236e5b7c79656fda5ca1cac3ff96cb111a1bec49296032e9e400c54b8aad0abe13d4b7e94a11cbe4c242d8951ea74b4b9439587ff2d962234728892d174624948e78b2f2a9a2d94b6f93a516f24d6cac696ff278a3aa472f84f509de5924af953a5a0624b0c49791cf124606549d2849121665c5491451e7a5ca2494728892d212a34446228ba3258624bc8e79729124655345b2892723ce1ffc395927b2d964e9c9bc951d2d2a4504ac696df26b642cc9d28b78a283311461795a3124e4504492892f2c0633fc8e78923197e57c493e4e51a06224bc8e7892306d212348138e5105c65db482995d32246249a829d031239e248c4978369091a409c17190532eda394420e8ba325ca577caa68b65239e5ca45978aad20064e9cb4a955312462484961920f125e580c97296292b32249c61797a916f21ffcb658a972be64d6caf493792dfe4af4b9d55df9f3a577c8d4812d1cb624bcb0191cf12464b9449387ff0df62234afe8e992e4140c6961924d25ca066449782e5206224b497e918f1241580e49492c3125e0d74b018921239e248c9aa9061124e1ffc79395d72ede59d405296429e4f249449791cf12465bdc65f8ba32c064b9483097a91242483c556954d152e3e045b2972920064e9cb4a8c45185e249caae91412b4657c496e90f32aa6) (ReplayFast.packedGroup 6 0x249a987cfd9261d3a9ea5489289b7b36f449594a9125136f69618dbd1fb23bdc5bc962116ca24bc7538c9712523784b7b94a921a2465c6228d0128e6594c8bd8cbf152e49fc9548df921ba4c849ac92912a6e56bc9c494d7264a59ec8e78e1aacf759ec5d1920f2d662ab4ba58f61165e508c618955329e24e9c64087b51f1a4bb4a9e9175281a32b4b758c9f1d3e4a9c8794df9a58658845b28ea71252378449796f722f62a5c93f92a9197e36f4a548b79125a37e420e914f202e4dd47e6892f1bf224b44948ef71fb237848cb90c921a2497ca5484090e6e5194490968326b64b7c140923523ea02248f9535ba58658845b28dbd16f23a9c4948de1125e5bdc8bd8a9728ca5d2c9ad927f25524e9ca548df91fb23bdc868925f125a465c864840912425a0c39b90171a2632fc6808c971f2658ec020960b282a50ac5d18c81186245d4b7f955329493e4eb108b651b7a2de475389291bc224bcb7b917b152e5194ba5935b24fe4aa49d394a91bf23f6477b90d124be24b48cb90c908122484b418737202e453c6898f93197e340493b8efd2eb6020c94595bb246a32043ff8c312cda38027e6cfcd163a44dc5d1974d1f123b9c55695531f023e447779180a1e743cc95651819a2634046228c97190250347008e9f18624604a594ea7a58624bc2048dbd1fb23bdc5bc962116ca3a9ca188ecd222232fcb34892f1d4e50c48a7892d1f6624a2b34d6690e6e5a5c136924112422ab462294830ad2483cbc295731fda2a5c954892d25be32049f4956f2d063b1c8949413274e4d6c79c92772c4e0a24bad8ba3165e56348e791ff1261563661895bb2b1a3a249db93951be64654a594fb3adee3ecab34d2c3197e36f477b8fd92c4244444978ecd1d4e50c42048b7916ca24a4b7b8c451f6659a48bd892d18622a5c20e914f1f9a55bc93f8b1d2c0a44dc9ba92a917464e9caa98aad2e9a3e04b4a972b276e5e3cae094b32dd63204a914dbd9fb24b0c4978dbd21623ee4a418f790aea15ec2bc89212c52515cb658193217648b4494941d12563cec20482371f4237fcb1691129bff068c0d291f4a8af378449456cbad964b0ca2b90b102623ee42ba8921041237fc4978dbd06aa15d449085790af6520c49790072e664e640248f28ad9724acb6592d29f734b0ca2b90b1026224bc20e96211f7254144ab8f6f25fe45fc7a585e71d62179470f919f1f723dbc2f385e51c3e24bc7a590b1083a06440c98fa71f9a24ac77b92d2a33f5b2c9699197233e4c3c49590c924be2484204942d1bfe455a7dcc9291f7252a44954fb9925237847dc9255216224bc1aa8de1125e45ec858904512423bdca5491292192465a92ad2c32c4224bc92a90b106aa1024bb8841d1b7a5454a808de112515456a8a803f22c2010405995b503263e9ca578929125e0d54961892f1bc241144908131083a3ab494890dd22ee43e4ad78f73224a52d2a8ad2c3125e49544948de11ec21ffca8a8eaf218e2482a2bc49721615dc6961930f2ee142c649690b128ae24a2858d2c3125a36f4b10892f125642c449496f92a6e58a48318e91287a4b0c2048925023a42c49fb91f522da064c791892921163a42831d2c32c422d946f0892b125e5bdc8bd8a9724fe4aa449695370412022c65f8c97188a2e8c6808d1120c6580483b8049163a526ca5e8f892a9e4e9caa98c312d2a4edcad18e8f2be24ff496e90f32b625ab4957978b1b5a348c6928877211a433c64f8c812cb950f611b90baac034b0cb108b651bc245ec54b927f255224b40458cbf188a2e8c68890632c023e846408b1d29363e249d395532d2a50f4a0693fd26d643ccad896ad255e433cbc58c9f1b5a40f4ad3965d276e30c43ff872b24695be649789292dee3eca6decdbd125e1074098914f2df2125ca624dbd925a34444948dbd1b825be4495966f1a02376c7438dc32bfe523c49796f71f65523e640892f2dee31145d1962116ca325c65f929122f62a5c93f92a9291e3d843ff8c3127fe4a54a1e93fd25565e2c6d695b121e64364b8195a32d2a4e9ca02974aa91f15ec8bb56f9a8ae24a2a62d4c524be5be4494514f9b8236f44958239229d376e6f089289d633ac46ed53f7a7ee5be449452ada19e4ab26d7cfd921ba36bca479440a32b4654b1c94112dd53a3e74795c0aa472d94a918e7e9f67473c7d9542ba39e50aa7f6d1cf1fd952a68e794a8ad9b473cb665159a39e456277bd1cf1ded55ce8e79572a94b473ca525137a39e44dab4bd1cf2d2d4b4e8e792d2a883473ca2050dda39e4372b65d1cf1ded45de8e79176a82b473ca0a56f9a39e5be2822d1cf208950768e7941ca8af473ca2b5431a39e50c29acd1cf26b1422e8e7908aa1f3473c87c89309dc7473c7715007a39e401a868d1cf21a1387e8e78e1ea347473c8d15321a39e4c82920d1cf2481594e8e796529d4f473c75353bba39e4eeaa39d1cf28e53f668e78fd89bc3473c6f053f7a39e4fda8cfd1cf233d465e8e791969e47473c7918930a39f24a48e796cb1241473e492892f239e38f492687372cca4b7caae8927258609c4aad92e52d9642f4b35915f1d8e4f7a8e7ce3d124a5574493892f2586473c491924d04e21cdc972892d25fa5dd478294d71eb1493692692c3125e473c4918e3d2aba249cb14879329fe0da48d794ff124a38f4aae89271026))) (q (ReplayFast.packedGroup 3 0x248c2f08ef71fb21b1cbc8955d2e124daa95dcba3258636f4596954d16ca442cab88b1d1f16248c8b7934d274e516c8ba928b299240542ba856912524aecb1c910f2c365704a5992c3125236f4aa68b652992248c8b78b1d0ad215d459692bb221e5bac6409630a96732fca59561bac36491aaaed2d3296536f66de8de1125136f64978cbf1b7a557464b962116ca4c3c556978525524a0c7538d0112563f64617974b274e4a34771857b0af2401c4968d13202e5a54a2f892919025bdc99b9705254652cc9b5910129355a56b108b65155a5e14954974b274e2e8cb4a4ee39b7a249c3958ee3125155764948dbd2aba) (q (ReplayFast.packedGroup 2 0x248c77b92d32776468c99591591b7a248c7ec94a912563bdc96991a3277615ecb669046a95336f449185e122b224a4a548dbd124617844948de11b5e4b0c6de8b2d2a9a2d948859571163a3e2c491916f269a4e9ca2d91752516532480a85750ad232fc95d8c97253658e44948de11b7a24bc64094112ad6) (ReplayFast.packedGroup 0 0x124a3f64a54892b1b7a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400040008008000008020000000000000000000049000000420100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400040008008000008020000000000000000000049000000420100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400040008008000008020000000000000000000049000000420100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 53, 58, 84, 87, 90, 173, 183, 207, 219, 234, 250] 0x400040008008000008020000000000000000000049000000420100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 125 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
