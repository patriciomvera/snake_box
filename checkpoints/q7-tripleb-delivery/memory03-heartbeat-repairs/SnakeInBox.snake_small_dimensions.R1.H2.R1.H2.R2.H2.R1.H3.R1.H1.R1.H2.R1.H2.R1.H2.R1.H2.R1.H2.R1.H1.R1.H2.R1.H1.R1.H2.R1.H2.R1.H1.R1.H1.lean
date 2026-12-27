import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x610a212422843084)) (.fork (leaf 0x1922a444809) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xfe5f525e)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x120810)) (leaf 0x14227448821)) (.fork (.fork (leaf 0x1021842f859) (leaf 0x13365f27c)) (leaf 0x1ce394718a3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ea3cc5a8b3)) (leaf 0x1722644b889)) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x114e22442)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xe35bf24e)) (leaf 0x17e2f45d8ab)) (.fork (.fork (leaf 0x108a0f) (leaf 0x14ce9228a)) (leaf 0x1ee3cc59873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x7e0dc17827)) (.fork (leaf 0x14224447889) (leaf 0x2b5))) (.fork (.fork (leaf 0xd613425843) (leaf 0x109e0c416)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0xd7da8248)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x13ee76282)) (leaf 0x1d239c72869)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xb8d6a236)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x13a844)) (leaf 0x3e86f0dc1b63284d05a))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x12b826)) (leaf 0x17a2d45683d)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x15e6b5294)) (leaf 0x1fa3ec6d8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 22 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 37 4 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 76 [75, 68, 92] (by decide))⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 28 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 14 5 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 44 6 (by decide))⟩,(up h 121 [123, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 25 5 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(inc h 11 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 40 6 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 2 4 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 33 0 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 49 6 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0xda1341680d)) (.fork (leaf 0x19a2b44888d) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1035ff3fc)) (leaf 0x1da3346588d))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xd0d9a244)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x13866927e)) (leaf 0x3d0760e81ca388620a4)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xb0d5a2b2)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0xe615429843) (leaf 0x11be3026e)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xe7dc838e)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x148860)) (leaf 0x1ea3cc6a875))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x2023f44087d)) (leaf 0x16a2744a893)) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x10fe18268)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x12681c)) (leaf 0x1722d459895)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x145e84506)) (leaf 0x1da3945686d)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x11e80c)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x13c8c8)) (leaf 0x1fa3746a8cd))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xf7de825a)) (leaf 0x1c632c61883)) (.fork (.fork (leaf 0x1f61ec3585b) (leaf 0x165ec4298)) (leaf 0x7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 23 6 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 9 3 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 38 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(prev h 0 2 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 30 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 15 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 74 [73, 78, 90] (by decide))⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 27 3 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 42 6 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 20 4 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩,⟨⟨(up h 61 [53, 45, 125] (by decide)),(inc h 51 7 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x18620c21803)) (.fork (leaf 0x1962ac45883) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x130830)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x121892)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xd219422825) (leaf 0x13f8ce)) (leaf 0x1da3a472865)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ba36c6a8d3)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0xa213c26811) (leaf 0x117e2826c)) (leaf 0x1ee37c6b897))) (.fork (.fork (.fork (leaf 0xee0e41b833) (leaf 0xe5dc4250)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x15069928c)) (leaf 0x3e87b0f41e638859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0xea1942a845)) (leaf 0x1a22c448889)) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x10ce12422)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xdbdb024a)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x14267d4f8)) (leaf 0x1f23a472869)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0xbdd742e6)) (leaf 0x1be2fc4f897)) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0x13b846)) (leaf 0x1ba36c6a8cd))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x12c8a8)) (leaf 0x2023045f8b9)) (.fork (.fork (leaf 0xfe1ec3986b) (leaf 0x161ebc296)) (leaf 0x2023fc7d8bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 114 [116, 118, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 29 5 (by decide))⟩,(up h 107 [111, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 59] (by decide)),(inc h 15 3 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(inc h 45 6 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,(up h 72 [68, 88, 104] (by decide))⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 26 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 12 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 41 6 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(prev h 3 7 (by decide))⟩,(up h 79 [75, 95, 111] (by decide))⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩,⟨⟨(up h 61 [63, 57, 53] (by decide)),(inc h 50 6 (by decide))⟩,(up h 127 [128, 125, 95] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xb212422809) (leaf 0x106605262)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xd45a1246)) (leaf 0x3543a8570ac1562884502a)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x13b66f280)) (leaf 0x3d8770e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0xb4d62234)) (leaf 0x1b627c4d81b)) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x11fe38270)) (leaf 0x1b235c4c859))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x12a824)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x15a6ad292)) (leaf 0x1f23dc798d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ba36c4e89b)) (leaf 0x1aa2d44a815)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x13583a)) (leaf 0x1aa34c4a855))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xe05b9370)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x14968b288)) (leaf 0x2023c4748b1)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x11f80e)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x12f65727a)) (leaf 0x1be36c6b89f))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xfb5ef3dc)) (leaf 0x1ca354668c5)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x16c6d129c)) (leaf 0x5d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 24 5 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(inc h 10 3 (by decide))⟩,(low h 85 [86, 87, 81, 69, 117, 21] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 39 6 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(inc h 1 3 (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 31 7 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 48 5 (by decide))⟩,(up h 123 [124, 121, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 74 [90, 106, 10] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(prev h 13 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 43 6 (by decide))⟩,(up h 120 [116, 128, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 36 3 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(prev h 21 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(inc h 53 6 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x19623445883) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xca15424845) (leaf 0xff5f73ec)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0xcad8e240)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x13466127c)) (leaf 0x1e639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ea3946a8c5)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1368bc)) (leaf 0x1b235c69897))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xe45c124e)) (leaf 0x17e2ec5989b)) (.fork (.fork (leaf 0x1021c434851) (leaf 0x14685c)) (leaf 0x3e87b0f31c434859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0xf61cc1d833)) (.fork (leaf 0x16224446889) (leaf 0x2bd))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x10ae0e41a)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0xd9dac248)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x14167b284)) (leaf 0x1d239c64869)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xbbd702de)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x125643484)) (leaf 0x3e86f0dc1b63486509a))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xf15db256)) (leaf 0x17e2ec4f83f)) (.fork (.fork (leaf 0x1021e42c839) (leaf 0x14b866)) (leaf 0x1f636c5d87b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 22 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(inc h 7 5 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 37 6 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 14 7 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 45 0 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 25 7 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(inc h 11 7 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 41 4 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(prev h 3 3 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 33 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 18 5 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 125 [109, 93, 61] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x13a2540e815)) (.fork (leaf 0x19a2b44680d) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1318b2)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xd259d338)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x13a66d280)) (leaf 0x1ee3a473867)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0xb2d5e2ba)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0xba1642a815) (leaf 0x11de34270)) (leaf 0x1c23646b859))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xe9dcc252)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x1576a7290)) (leaf 0x1fa3d46a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x17a2d44e895)) (leaf 0x1aa2744c895)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x110e1a432)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xdf5b736c)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x1448d8)) (leaf 0x114a27)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xc357f2fc)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x12d653278)) (leaf 0x1ba3344e85d))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x12e82c)) (leaf 0x1ca354628c3)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1696cb29a)) (leaf 0x5602c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(prev h 9 6 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 39 4 (by decide))⟩,(up h 115 [116, 123, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(prev h 0 6 (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 31 3 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(inc h 16 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 47 6 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 74 [76, 78, 106] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 27 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(prev h 13 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 43 1 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(prev h 5 4 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 35 6 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 52 7 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x19222424809)) (.fork (leaf 0x19a2744688b) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x105145) (leaf 0x1025fd3f8)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0xced96242)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x13766727e)) (leaf 0x3d0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1f63cc6d8d3)) (leaf 0x1b62744d893)) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1378be)) (leaf 0x3d86f0d81ae3484b056))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xe6dc638a)) (leaf 0x1f62ec598ab)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x152e9e28e)) (leaf 0x1fa3d4798b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0xea1cc2a853)) (leaf 0x3485909a12c25049812)) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x10de14426)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xdcdb224a)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x144e82286)) (leaf 0x1fa3b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0xbfd782ee)) (leaf 0x1be2fc4f81f)) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x12964b276)) (leaf 0x1fa3746d8cd))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0e81a02c) (leaf 0xf55e3258)) (leaf 0x19631461883)) (.fork (.fork (leaf 0xf61cc3583b) (leaf 0x14c868)) (leaf 0x3fc7d0f61dc3785f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(prev h 23 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(inc h 8 6 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 38 5 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 77 [78, 73, 109] (by decide))⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 15 5 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 46 4 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,(low h 73 [74, 75, 77, 89, 105, 9] (by decide))⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(prev h 26 6 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(inc h 12 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 42 4 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(prev h 4 4 (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 34 5 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩,⟨⟨⟨(low h 30 [29, 32, 26, 22, 62, 94] (by decide)),(inc h 19 6 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩,⟨⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 51 0 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1422741081d)) (.fork (leaf 0x11018f) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xd216424809) (leaf 0x108e0a264)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xd5da4346)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x141852)) (leaf 0x1e23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0xb6d66234)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x121e3c272)) (leaf 0x1be36c6589b))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xeddd4254)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x14a8e4)) (leaf 0x1ee39c6b877))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1da394568a5)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x113e2043e)) (leaf 0x1ea3746a855))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x12789e)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x14585a)) (leaf 0x1ea3cc69873)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0xc758723e)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x13165b27a)) (leaf 0x116a2b))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0xfcdf225c)) (leaf 0x1ce35c648c7)) (.fork (.fork (leaf 0x13224444809) (leaf 0x1706d929e)) (leaf 0x73066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 25 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(prev h 10 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(inc h 1 7 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 32 4 (by decide))⟩,(up h 109 [111, 101, 77] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 17 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 123 [115, 107, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(prev h 28 4 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 121 [122, 105, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(inc h 6 5 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 36 7 (by decide))⟩,(conC h 10 (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 21 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(inc h 54 7 (by decide))⟩,(filled h 50 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x640a813024043084)) (.fork (leaf 0x13623445883) (leaf 0x1518f2))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xfedf63ea)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xc9d8c240)) (leaf 0x15629c51883)) (.fork (.fork (leaf 0x1021842c851) (leaf 0x133e6027c)) (leaf 0x1e6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ba354668c5)) (leaf 0x1422644a889)) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x115623444)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xe3dc024e)) (leaf 0x1f62f45d83b)) (.fork (.fork (leaf 0x1021c436851) (leaf 0x14d69328a)) (leaf 0x1e638c59873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1622b41882d)) (.fork (leaf 0x1a224447889) (leaf 0x2b9))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x10a60d418)) (leaf 0x1c234466851))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0xd8daa248)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x142854)) (leaf 0x1f23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xb9d6c236)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x124e42274)) (leaf 0x3786e0db1a43284d05a))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xf05d9256)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0x106a0b) (leaf 0x15eeb6294)) (leaf 0x1fe3ec6d8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 22 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(inc h 7 3 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 37 5 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 76 [74, 80, 68] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 28 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 14 6 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨⟨(up h 56 [54, 64, 40] (by decide)),(inc h 44 7 (by decide))⟩,(up h 121 [113, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 25 6 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(inc h 11 5 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 2 6 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 33 3 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 18 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(inc h 49 7 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0xbe13c0f80f)) (.fork (leaf 0x15a2744680d) (leaf 0x1558fa))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x103e003fe)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xd1d9c244)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x140850)) (leaf 0x1de3a473867)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0xb1d5c2b6)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x138840)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1298a2)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1566a5290)) (leaf 0x1f23d4728b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ba3344e88d)) (leaf 0x1aa2d44a893)) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x110619430)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xdedb624c)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x146685508)) (leaf 0x1da3345686d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xc2d7e23c)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x12c651278)) (leaf 0x1ba3546685d))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xf8dea25a)) (leaf 0x1aa334628c3)) (.fork (.fork (leaf 0x104a07) (leaf 0x14d8ea)) (leaf 0x4e01c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(prev h 23 7 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(inc h 9 5 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(prev h 0 4 (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 47 4 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 74 [73, 90, 106] (by decide))⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(prev h 27 4 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 13 3 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 42 7 (by decide))⟩,(up h 118 [102, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(inc h 5 3 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 35 4 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 20 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(pinD h 52 1 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1322240c809)) (.fork (leaf 0x15a2444688b) (leaf 0x1538f6))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x101dfc260)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0xcdd94242)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xda19422825) (leaf 0x136e6627e)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1be36c6b8d3)) (leaf 0x13e2744d81b)) (.fork (.fork (leaf 0xc214427849) (leaf 0x118e2a26c)) (leaf 0x3d86f0d81ae3184b056))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xe65c5388)) (leaf 0x1f62fc5d83b)) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x14785e)) (leaf 0x3e87b0f41e6388690b2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0xda1ac2684b)) (leaf 0x13625449883)) (.fork (.fork (leaf 0x19a14426845) (leaf 0x10d613424)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xdc5b124a)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x142e7e4fa)) (leaf 0x1d239454869)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x11d88a)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x128649276)) (leaf 0x1ba36c6a89d))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xf45e1258)) (leaf 0x2023045f8a1)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x1626bd296)) (leaf 0x2023fc778bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(inc h 23 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(inc h 8 4 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 38 4 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 77 [78, 79, 13] (by decide))⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 29 7 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(prev h 15 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 46 0 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,(up h 73 [74, 77, 65] (by decide))⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(prev h 26 5 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 12 5 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 41 7 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 34 3 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 19 4 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(inc h 50 7 (by decide))⟩,(up h 127 [128, 119, 95] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x15787e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x107607262)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xd55a3246)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x13be70280)) (leaf 0x3b8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xb5d64234)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1398c2)) (leaf 0x1be3746d89b))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xecdd2254)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x15b6af292)) (leaf 0x1ee3cc738d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1be36c4f89b)) (leaf 0x1ae2644b893)) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x11361f26a)) (leaf 0x1ba35462895))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xe0dba372)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x149e8c288)) (leaf 0x1f63d479873)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xc658523e)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x13065927a)) (leaf 0x1fe37c6b89f))) (.fork (.fork (.fork (leaf 0x1021041e831) (leaf 0xfbdf03de)) (leaf 0x1ca33462845)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x14f86e)) (leaf 0x6a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 24 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 10 5 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 39 7 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(inc h 1 5 (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 109 [110, 111, 77] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(inc h 17 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 48 7 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 75 [76, 73, 107] (by decide))⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 28 3 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(prev h 13 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 43 7 (by decide))⟩,(up h 121 [122, 125, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(inc h 6 3 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 36 5 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 24, 64] (by decide)),(prev h 21 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 54 0 (by decide))⟩,(filled h 41 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x12620c09803)) (.fork (leaf 0x19623c45883) (leaf 0x1528f4))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xffdf83ee)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0xcbd9031e)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0xda1a432825) (leaf 0x134e6227c)) (leaf 0x1ea394718c5)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ba36c668cb)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x11762726c)) (leaf 0x1ae34c63897))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x128820)) (leaf 0x17e2ec5983b)) (.fork (.fork (leaf 0xf61dc3a873) (leaf 0x14f69728c)) (leaf 0x3d87a0f31c434859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0xba15426845)) (.fork (leaf 0x16228448889) (leaf 0x63e))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x10c611266)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x12589a)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x141e7c4f6)) (leaf 0x1e23a4728a9)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xbcd722e2)) (leaf 0x1be2fc5089f)) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x126645274)) (leaf 0x1c23746d8cd))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xf25dd256)) (leaf 0x1141bf)) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x1616bb296)) (leaf 0x2023f47a8dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 22 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(prev h 7 7 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 37 7 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 29 4 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨⟨(up h 57 [58, 59, 61] (by decide)),(inc h 45 4 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(finish h)⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 26 3 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(prev h 41 5 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(prev h 3 5 (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 33 6 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 18 7 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(inc h 50 5 (by decide))⟩,(up h 126 [128, 122, 110] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x13e25c0f817)) (.fork (leaf 0x10f18d) (leaf 0x15687c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x105e04262)) (leaf 0x1ba3346288d))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x123816)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x13ae6e280)) (leaf 0x1ce38c63867)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x11a804)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0xb215422815) (leaf 0x11ee36270)) (leaf 0x1b235c64859))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0xeadce252)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x149862)) (leaf 0x1ea3945a875))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1be35c4f897)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x11161b434)) (leaf 0x1e636c69893))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xdfdb836e)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x148e8a288)) (leaf 0x2023c4778ed)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0xc4581300)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x13d84a)) (leaf 0x1c237c6d89f))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xfadee25c)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x14e86c)) (leaf 0x5a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 24 4 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 39 5 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 31 5 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(inc h 16 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 122 [114, 90, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 27 6 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(prev h 13 5 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 43 5 (by decide))⟩,(up h 120 [119, 118, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(prev h 5 6 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 21 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 53 0 (by decide))⟩,(filled h 25 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0xba1340e80d)) (.fork (leaf 0x15a2744888d) (leaf 0x1548f8))) (.fork (.fork (leaf 0xce12423843) (leaf 0x102dfe3fa)) (leaf 0x1da344668cb))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x122814)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x137e6827e)) (leaf 0x3d0760e81ca38852064)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ea3cc728e3)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0x1a214427811) (leaf 0x11ae2e26e)) (leaf 0x3d86f0d81ae34863056))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xe75c738c)) (leaf 0x1f62ec5983b)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x153ea028e)) (leaf 0x1ea3cc728b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x2023c440871)) (leaf 0x16a2644a893)) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x134838)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xdd5b324a)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x145683504)) (leaf 0x1da394668ad)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xc0d7a2f2)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x12a64d276)) (leaf 0x1ba36c6685d))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x12d82a)) (leaf 0x1c631c61883)) (.fork (.fork (leaf 0x1f61ec3983b) (leaf 0x1656c3298)) (leaf 0x5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 23 5 (by decide))⟩,(up h 102 [101, 104, 118] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 38 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 30 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 15 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 46 6 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 74 [73, 76, 90] (by decide))⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(inc h 12 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 42 5 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(prev h 4 6 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 34 7 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩,⟨⟨(up h 61 [57, 29, 125] (by decide)),(inc h 51 6 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0xda19416825)) (.fork (leaf 0x11518f) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x10960b414)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x124818)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x13de74282)) (leaf 0x1d239c728c9)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0xb7d68236)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x122e3e272)) (leaf 0x3e86f0db1a43284d05a))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xee5d53a8)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x15deb4294)) (leaf 0x2023e47a8d9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x17a2ec568ab)) (leaf 0x13225c4a889)) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x114621440)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0xe2dbe24e)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x14c69128a)) (leaf 0x1ee3cc718b3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0xc7d8830e)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x13e8cc)) (leaf 0x1e639c728e3))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x12f82e)) (leaf 0x1ae31c61847)) (.fork (.fork (leaf 0x15226444809) (leaf 0x1508f0)) (leaf 0x79072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 25 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 40 4 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(inc h 2 2 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 32 6 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(prev h 17 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(inc h 49 5 (by decide))⟩,(up h 124 [122, 128, 108] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 76 [75, 74, 68] (by decide))⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(prev h 28 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(inc h 14 4 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 44 5 (by decide))⟩,(up h 121 [123, 113, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(prev h 6 6 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 55 1 (by decide))⟩,(filled h 56 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2402803004003004)) (.fork (leaf 0x11e23445883) (leaf 0x151872))) (.fork (.fork (leaf 0xca15422843) (leaf 0xfedf625e)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x120890)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0x1021842e859) (leaf 0x13365f4bc)) (leaf 0x1e6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1f63cc5d8b3)) (leaf 0x1b22644b889)) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x11562326a)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xe35bf37c)) (leaf 0x17a2ec5589b)) (.fork (.fork (leaf 0x1021c436869) (leaf 0x14ce92522)) (leaf 0x1e638c69873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0xee19c1b827)) (.fork (leaf 0x16224447889) (leaf 0x2b7))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x10a60d264)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xd85a9248)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x13f677282)) (leaf 0x1e23a473869)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xb956b236)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x13a8c4)) (leaf 0x3e86f0dc1b63484d05a))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x12b8a6)) (leaf 0x17a2d44e83d)) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0x15e6b5568)) (leaf 0x1fe3ec798db))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 22 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(prev h 37 4 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 76 [75, 68, 108] (by decide))⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 28 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(prev h 14 5 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩,⟨⟨(up h 56 [54, 52, 64] (by decide)),(prev h 44 6 (by decide))⟩,(up h 121 [113, 105, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 25 6 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(inc h 11 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 40 7 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 2 5 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 33 1 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(prev h 49 6 (by decide))⟩,(up h 125 [127, 121, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x19a2b44e88d) (leaf 0x15587a))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x103e00260)) (leaf 0x1da3346584d))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xd159b244)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1386694d0)) (leaf 0x1d239c718c7)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xb155b2b4)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0xe615429813) (leaf 0x11c63126e)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x129822)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1488e0)) (leaf 0x1ea3cc5a875))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x2023fc4087f)) (leaf 0x1aa2744a893)) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x110619268)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x12689c)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x146685286)) (leaf 0x1fa3b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x11e88c)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x12be50278)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xf85e925a)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0x1f61ec3583b) (leaf 0x165ec4586)) (leaf 0x87))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 23 7 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 9 4 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 38 7 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(prev h 0 3 (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 30 7 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 122 [121, 90, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 74 [73, 78, 106] (by decide))⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(inc h 27 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 42 7 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 35 3 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 20 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(up h 61 [53, 29, 125] (by decide)),(prev h 51 7 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x12222408809)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x153876))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1308b0)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0xcd593242)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x13666527e)) (leaf 0x1ea39462865)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ea3cc6a8d3)) (leaf 0x1b627c4e89b)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x11862926c)) (leaf 0x3d86f0d71a43184b056))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0xe65c5250)) (leaf 0x17e2ec5583b)) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0x150e9a28c)) (leaf 0x3e87b0f41e638869072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0xa213c2684b)) (leaf 0x12e25449883)) (.fork (.fork (leaf 0xda14426845) (leaf 0x10d613266)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xdbdb035e)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xf61b43584b) (leaf 0x142e7e284)) (leaf 0x1d239464869)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x11d80a)) (leaf 0x17e27c4b81f)) (.fork (.fork (leaf 0x104159) (leaf 0x13b8c6)) (leaf 0x1fa3746d8d5))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xf3de0258)) (leaf 0x2023045f8b1)) (.fork (.fork (leaf 0xfe1ec3585b) (leaf 0x161ebc576)) (leaf 0x2023fc7b8bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(inc h 8 3 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 38 3 (by decide))⟩,(up h 114 [122, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 29 6 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(inc h 15 4 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(inc h 45 7 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,(up h 73 [74, 75, 65] (by decide))⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 26 5 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(prev h 12 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 53 [54, 61, 37] (by decide)),(inc h 41 7 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨⟨(bitC h 43 0 1 (by decide)),(pinD h 34 1 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(inc h 19 3 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩,⟨⟨(up h 61 [63, 53, 45] (by decide)),(prev h 50 6 (by decide))⟩,(up h 127 [128, 123, 95] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xd212422809) (leaf 0x106e06262)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xd4da2246)) (leaf 0x10f1ab)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x13b66f4dc)) (leaf 0x3d8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xb5563234)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x139842)) (leaf 0x1b23544c859))) (.fork (.fork (.fork (leaf 0xf60f41d833) (leaf 0x12a8a4)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0x15aeae292)) (leaf 0x1f23dc738d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x17e2ec4f89b)) (leaf 0x13e2644b893)) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1358ba)) (leaf 0x1ea3646a895))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xe0dba24c)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x14968b514)) (leaf 0x1ee3d479873)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x11f88e)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0x12fe5827a)) (leaf 0x1be36c6b85f))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0xfbdf025c)) (leaf 0x1aa33462845)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x16ced229c)) (leaf 0x6604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 24 6 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(inc h 10 4 (by decide))⟩,(bitC h 20 1 1 (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 39 6 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 1 4 (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 61] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(inc h 48 6 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 75 [76, 73, 79] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 13 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 43 6 (by decide))⟩,(up h 121 [122, 123, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(inc h 36 4 (by decide))⟩,(up h 111 [109, 107, 47] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 21 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 53 7 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x11620c05803)) (.fork (leaf 0x15623c45883) (leaf 0x152874))) (.fork (.fork (leaf 0xca15426845) (leaf 0xffdf825e)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xcb58f240)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xda1a432845) (leaf 0x1346614c0)) (leaf 0x1d2394718c5)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ee39c6b8c7)) (leaf 0x1722844c889)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x116e2626c)) (leaf 0x1ee3646b897))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xe45c1380)) (leaf 0x1f62fc5d8b3)) (.fork (.fork (leaf 0x1021c434831) (leaf 0x1468dc)) (leaf 0x3e87a0f31c434859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x20230440841)) (.fork (leaf 0x1a224446889) (leaf 0x2bf))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1338b6)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x12581a)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x141e7c284)) (leaf 0x1d239c54869)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xbc5712e0)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x125e44274)) (leaf 0x1c23746d8d5))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xf1ddc256)) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (.fork (leaf 0xfa1ec3986b) (leaf 0x14b8e6)) (leaf 0x110a1f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 22 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(inc h 7 6 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(prev h 37 6 (by decide))⟩,(up h 114 [113, 116, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 29 3 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(prev h 14 7 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 45 1 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 41 5 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(prev h 3 4 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 33 5 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 18 6 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 50 1 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x185703604))) (.fork (.fork (leaf 0xb212423809) (leaf 0x105603262)) (leaf 0x1ba3446688d))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0xd2d9e33a)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x13a66d4d8)) (leaf 0x1ee39c71867)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0xb355f2bc)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0xea1642a845) (leaf 0x11e635270)) (leaf 0x1f23646b8c9))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xea5cd252)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x157ea8290)) (leaf 0x1ea3946a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ea3545a895)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x11161b268)) (leaf 0x1e636c698c3))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xdfdb824c)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x148689288)) (leaf 0x1161ef)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xc3d802fe)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x12de54278)) (leaf 0x1c237c6d8d7))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x12e8ac)) (leaf 0x1ca31461845)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1696cb594)) (leaf 0x5702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 24 3 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(prev h 9 7 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 39 4 (by decide))⟩,(up h 115 [113, 123, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(prev h 0 7 (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 31 4 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 16 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 47 7 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 27 6 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 13 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 43 4 (by decide))⟩,(bitC h 54 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(prev h 5 5 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 35 7 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 52 7 (by decide))⟩,(filled h 22 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x7a0b40e80d)) (.fork (leaf 0x19a2b44688b) (leaf 0x154878))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x102dfe260)) (leaf 0x1a2334658c5))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xcf597242)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1376674cc)) (leaf 0x3b0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1d239c728e3)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x11a62d26e)) (leaf 0x3786c0d71a43184b056))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xe75c7250)) (leaf 0x1762cc4d83b)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x15369f28e)) (leaf 0x1ea3cc728d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x20238440861)) (leaf 0x13a2644a893)) (.fork (.fork (leaf 0xda1342280d) (leaf 0x10e615428)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xdcdb2362)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x145683286)) (leaf 0x1fa3b4728ad)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0xc05792f0)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x129e4c276)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0x10813d) (leaf 0xf5de4258)) (leaf 0x1a631461883)) (.fork (.fork (leaf 0xf61cc2d83b) (leaf 0x14c8e8)) (leaf 0x2023e478881))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 23 5 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(inc h 8 7 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 38 5 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 30 3 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 15 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 46 5 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(up h 74 [73, 76, 78] (by decide))⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(prev h 26 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(prev h 12 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 42 5 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(prev h 4 5 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 34 6 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 3 (by decide)),(inc h 19 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 128 [124, 120, 64] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x14227c1081f)) (.fork (leaf 0x11318f) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x10960b264)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xd65a5348)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x1418d2)) (leaf 0x1f23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x11b806)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12263d272)) (leaf 0x1b634c4d85b))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xee5d5254)) (leaf 0x17a2ec4e83d)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x15d6b3294)) (leaf 0x2023e47b8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ea3945a8a5)) (leaf 0x1ae27c4b817)) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x11462126a)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x2602c0380400620b014010) (leaf 0xe25bd24e)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x14be9028a)) (leaf 0x1ea3cc59873)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0xc758730c)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x13e84c)) (leaf 0x2023846e8d9))) (.fork (.fork (.fork (leaf 0x9611421803) (leaf 0xfcdf23e2)) (leaf 0x1ce35c638c3)) (.fork (.fork (leaf 0x15224444809) (leaf 0x150870)) (leaf 0x7506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 25 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(prev h 10 7 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 32 5 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 17 6 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(inc h 49 4 (by decide))⟩,(up h 124 [123, 128, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 75 [79, 107, 11] (by decide))⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 28 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 24 [22, 20, 32, 8, 56, 88] (by decide)),(inc h 14 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 44 4 (by decide))⟩,(up h 121 [122, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(prev h 6 5 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 112 [110, 108, 128] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 37, 1] (by decide)),(prev h 21 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 55 0 (by decide))⟩,(filled h 52 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x15623445883) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xca13424845) (leaf 0xff5f725e)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xca58d240)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x133e604be)) (leaf 0x1e639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1da394668c5)) (leaf 0x1722644a889)) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x13683c)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xe3dc037e)) (leaf 0x17e2ec598ab)) (.fork (.fork (leaf 0x1021c436831) (leaf 0x14d693524)) (leaf 0x1e634c59873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0xee1cc1b833)) (.fork (leaf 0x14224446889) (leaf 0x2bb))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x10ae0e264)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0xd95ab248)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x1428d4)) (leaf 0x1f23a473869)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xba56d236)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x125643274)) (leaf 0x3e86f0dc1b63486505a))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xf0dda256)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0x1021e434859) (leaf 0x15eeb656a)) (leaf 0x1f63cc6d8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 22 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(inc h 7 4 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 37 5 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 76 [74, 68, 92] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 29 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(prev h 14 6 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨⟨(up h 56 [54, 64, 24] (by decide)),(prev h 44 7 (by decide))⟩,(up h 121 [105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 25 7 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(inc h 11 6 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 2 7 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 33 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 18 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(up h 60 [64, 52, 44] (by decide)),(prev h 49 7 (by decide))⟩,(up h 125 [121, 109, 93] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0xba1540e815)) (.fork (leaf 0x19a2744680d) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x131832)) (leaf 0x1ba344668c5))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xd1d9c336)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1408d0)) (leaf 0x1ee3a4738c7)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0xb255d2b8)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1388c0)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xe95cb252)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x156ea6290)) (leaf 0x1fa3d4728b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1da3345688d)) (leaf 0x16a2744c895)) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x110e1a268)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xdf5b724c)) (leaf 0x1ea2e45a895)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x144858)) (leaf 0x3dc3f8780ef1d43385706e)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xc357f23c)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x12ce52278)) (leaf 0x1ba3544e85d))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xf95eb25a)) (leaf 0x1ca334628c3)) (.fork (.fork (leaf 0x1021f43d86d) (leaf 0x168eca29a)) (leaf 0x4f01e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(prev h 9 5 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 115 [116, 123, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(prev h 0 5 (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(inc h 16 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 47 5 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 74 [76, 78, 90] (by decide))⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 27 5 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 13 4 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 43 0 (by decide))⟩,(low h 119 [120, 117, 127, 103, 87, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(inc h 5 4 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 35 5 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 20 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨⟨(up h 62 [61, 64, 54] (by decide)),(inc h 52 6 (by decide))⟩,(filled h 14 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x15222414809)) (.fork (leaf 0x15a2744688b) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x103145) (leaf 0x1025fd260)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0xce595242)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x136e664ca)) (leaf 0x3d0760e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ee3cc6b8d3)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0x1a214427849) (leaf 0x13783e)) (leaf 0x3d86c0d71a43184b056))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0xe6dc6250)) (leaf 0x1762cc5589b)) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0x1478de)) (leaf 0x1f23d4798b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0xf61ac2d84b)) (leaf 0x1a625449883)) (.fork (.fork (leaf 0xda1742884d) (leaf 0x10de14266)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xdc5b1360)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x143856)) (leaf 0x1e23b4728ad)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0xbf57723a)) (leaf 0x17e27c4781f)) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x128e4a276)) (leaf 0x1ba36c6a85d))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xf4de2258)) (leaf 0x2023045e8b9)) (.fork (.fork (leaf 0xf61cc3585b) (leaf 0x1626bd578)) (leaf 0x2023fc6f8bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(inc h 23 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(inc h 8 5 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(prev h 38 4 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(inc h 15 5 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 122 [121, 124, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,(up h 73 [74, 65, 105] (by decide))⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 26 6 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(prev h 12 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(inc h 4 3 (by decide))⟩,(up h 79 [71, 95, 15] (by decide))⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 34 4 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(inc h 19 5 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩,⟨⟨(up h 61 [57, 53, 45] (by decide)),(prev h 50 7 (by decide))⟩,(up h 127 [128, 111, 95] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1578fe))) (.fork (.fork (leaf 0xd214424809) (leaf 0x132834)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xd5da4246)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x13be704de)) (leaf 0x3d8770e81ce38853066)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0xb6565234)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x12163b272)) (leaf 0x1ba36c6589b))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xed5d3254)) (leaf 0x17a2ec5a83d)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x14a864)) (leaf 0x1ee3cc6b877))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1f636c5d89b)) (leaf 0x1ae27c4c897)) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x113e2026a)) (leaf 0x1ba35462855))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x12781e)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x149e8c516)) (leaf 0x1ea3cc71873)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xc6d8623e)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x130e5a27a)) (leaf 0x1be35c4f85f))) (.fork (.fork (.fork (leaf 0x1021041c831) (leaf 0xfc5f13e0)) (leaf 0x1ca35462845)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x16fed829e)) (leaf 0x72064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 25 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(inc h 10 6 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 39 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(inc h 1 6 (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 32 3 (by decide))⟩,(up h 109 [110, 101, 77] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(inc h 17 4 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 123 [121, 107, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 75 [76, 79, 107] (by decide))⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 28 4 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(prev h 43 7 (by decide))⟩,(up h 121 [122, 113, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 6 4 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 36 6 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 24, 64] (by decide)),(prev h 21 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(inc h 54 6 (by decide))⟩,(filled h 49 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x14620c11803)) (.fork (leaf 0x15626c45883) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1005f93f0)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x121812)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x134e624c2)) (leaf 0x1ca38c628a5)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b235c6a8d3)) (leaf 0x13e2744d893)) (.fork (.fork (leaf 0xe21442784d) (leaf 0x11762744c)) (leaf 0x1ee37c6b8c7))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1288a0)) (leaf 0x17e2ec5589b)) (.fork (.fork (leaf 0xf61d439833) (leaf 0x14fe9828c)) (leaf 0x3e87b0f41e634859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0xda19426845)) (leaf 0x1a228448889)) (.fork (.fork (leaf 0xd616c25843) (leaf 0x10ce12266)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xdb5af24a)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x14267d284)) (leaf 0x1e23a472869)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0xbd5732e4)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x126e46274)) (leaf 0x1c23746d89d))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x12c828)) (leaf 0x1161bf)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x1616bb574)) (leaf 0x3f47d0f41d83705e07c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 22 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(prev h 37 7 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 29 4 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨⟨(up h 57 [58, 61, 25] (by decide)),(inc h 45 5 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,(up h 72 [68, 80, 104] (by decide))⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 26 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 12 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 41 6 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(prev h 3 6 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 33 7 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(pinD h 19 0 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(prev h 50 5 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x4207c0e81b)) (.fork (leaf 0x13e2444788b) (leaf 0x1568fc))) (.fork (.fork (leaf 0xa212422809) (leaf 0x105e04406)) (leaf 0x1ba3346284d))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x123896)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x13ae6e4da)) (leaf 0x1ce38c53867)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0xb4561234)) (leaf 0x17627c4d81b)) (.fork (.fork (leaf 0xba15422815) (leaf 0x11f637270)) (leaf 0x1f23646b859))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xeb5cf252)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x159eac292)) (leaf 0x1ea3545a875))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x14227c4e89b)) (leaf 0x16a2744a815)) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x111e1c436)) (leaf 0x1aa34c62895))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xe05b924c)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x148e8a512)) (leaf 0x2023c4778e9)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0xc4d82302)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x13d8ca)) (leaf 0x1fe37c6d8d7))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xfb5ef25c)) (leaf 0x1ca354648c5)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x14e8ec)) (leaf 0x5b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 24 4 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 39 5 (by decide))⟩,(up h 115 [113, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(inc h 1 2 (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(inc h 31 6 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 16 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 48 4 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 74 [78, 90, 10] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 27 7 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 13 6 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(prev h 43 5 (by decide))⟩,(up h 120 [119, 116, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(prev h 5 7 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 21 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 53 1 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x13a2340e80d)) (.fork (leaf 0x19a2744888d) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1035ff260)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x122894)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x137e684ce)) (leaf 0x3d0760e81ca38862064)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ee3cc738e3)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x11b62f26e)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xe7dc8250)) (leaf 0x1f62ec5583b)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1546a128e)) (leaf 0x1ea3cc6a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x2023e440879)) (leaf 0x1aa2644a893)) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1348b8)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xdd5b3364)) (leaf 0x17a2e45a8b3)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x145e84286)) (leaf 0x1da3946686d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xc157b2f4)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x13c848)) (leaf 0x1fa3746d89d))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0xf75e725a)) (leaf 0x1a632c61883)) (.fork (.fork (leaf 0xf61ac2d83b) (leaf 0x1656c3584)) (leaf 0x85))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 23 6 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 38 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 30 5 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 15 7 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 46 7 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 74 [73, 76, 106] (by decide))⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(prev h 12 7 (by decide))⟩,(up h 90 [89, 92, 94] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 42 6 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(prev h 4 7 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 20 3 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨⟨(up h 61 [53, 45, 29] (by decide)),(prev h 51 6 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x15a29416825)) (.fork (leaf 0x12223c46889) (leaf 0x2b3))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x109e0c264)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x124898)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x13e675282)) (leaf 0x1d239c728a9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xb8569236)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x12363f272)) (leaf 0x3e86e0db1a43284d05a))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xeedd63aa)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x15deb4566)) (leaf 0x1fa3ec798db))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x17a2ec5a8b3)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x114e2226a)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xe2dbe37a)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0x10616d) (leaf 0x14c691520)) (leaf 0x1ee3cc71873)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xc8589310)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x132e5e27c)) (leaf 0x1ce394718c3))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0x12f8ae)) (leaf 0x1ce35c63847)) (.fork (.fork (leaf 0x19226444809) (leaf 0x1736df2a0)) (leaf 0x2102202402803004))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 25 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 40 5 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 2 3 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 32 7 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(prev h 17 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(prev h 49 5 (by decide))⟩,(up h 125 [126, 121, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 28 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(prev h 14 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(bitC h 53 0 2 (by decide)),(prev h 44 5 (by decide))⟩,(up h 121 [123, 113, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(prev h 6 7 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 37 3 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 55 6 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2732708cdb31395383e6d989c89c1b36cc4e34e0b9b6627126d2cda5135d38266d289ac9c0f36944d54e059b4a26a2701cda5134d38066e4899e9bff36c44a34dfd9b6225126fdcdb1128537e66d889409bef36f44924db79b6e24526facdb7122536e66dc89069b5b36e44824dc391ee370c6d688e89be7370c4724df18fc610da6f7c7e3086937b63f184329bd71f7c2154de98fba08526f3c7dd042537963ee81149bc7083c2fb87f69bc308f41af4ddf89f213ec4044ddd8fee17b439e871a9bb717b439e86149bb33624232865708b1375e06d87e69bab2b442ff8ad29ba72acc6c68ab49ba326c428c89b29b9f05643f54dcd80da01a26e5c7f304d231d41384da9923a247c6d1c46f0fd936964d18d8b134936ce4e089c31b5f1fac09587ee9b5726c441f89b29b4f273c6c989d09b6b128405787f09b8f263c4c689611072258a6e0c977019e25e26e4cdc9131225dc4bc8dbb1b9236fc6d889891b8224dc4a389591b9236c46de89891b82262c4b7897112c2258c4aa89451b8e24d26ddc94b106e25326e0c97912ee24b4416892e9b9337246e08db1129236fc49d8dbb125636dc48d8db51b4e36ac6d78db31b4a368c6258c491155368e6d188b89b4b36944634db39b6623426d7cdaf11bd36ae6d588ee9b4f369c47f4db59b6a24326e0cdb11b7e36f46db8db912ba257c4a5894d128e24dc49c892d125e249c48a89071b8236b46d488e711d2238c46b8cf711a9370647b88f111e6034c6e04dc99b6236fc6de897312ea25844b18dc512b2251c49c8dc7924a2474414891e9b8b258c4b0894b106625326e1cdc311a6361c46a4dc39b52235a6e0c4cf0fcd36c649e8d91127d36fe6de8dbb125136f66de8dbf1b6236b46d488f911f623cc47388e911c6235c67a88d49b7f36e44844dbd9b6e245a6ddcdbb1b7236d44854dbb9b6e24626dcc9011b1e240a6dbc90f1b1224426dacda71b6223f26d3cdab1b4e23b26d5cdaf1b5623726d7cdb31b5e233a6d9cdb31b6a312462388a89b6b368c45b4db39b4a23126d8cda71b5a23aa6d3cdab1b4e236a6d5cdaf1b5623326d7cdaf1b62311c62288a69b63368c45a4daf9b4a230a6d6cda71b5223626d3cdab1b4e232a6d5cdab1b5a311462188a49b5b368c4594dab9b4a23026d4cda7119236a46d58c41187e22826d5cda3115d36a66d288bc9b4f369c6d48c431882228a6d4cda31161369e45f8da58fc222ea6d1c7dd1159368600488630015367e004886100153676004885f0015366e004885d00153666004885b0015365e004884b001536560028819000d364e0028817000d36460028815000d363e0028813000d363600088110005362e000880f00053626000880d0005361e000880b000536163f187df1009360e3f087dd100536063ef87e3100135fe3ee87e10ffd35f600587db001135ee3eb800a9af31f540054d778fa6002a6bac7d1001535ce3e6800a9ae31ef40054d6f8f76002a6b6c771001535ae3b7800a9ad31db40054d678df6002a6b2c613000d358e30880069ac3183c0034d5f8c1a001a6aec60b000d356e30480069ab3181c0034d578c0a001a6aac603000d354e30080069aa317840014d4f8bbe000a6a6c5dd0005352e2ed80029a9317640014d478bae002a6a2c5d50015350e2e9800a9a8317440054d3f8a52001a69ec527000d34ee29280069a73148c0034d378a42001a69ac51f000d34ce28280029a63140c0014d2f891a001a696c48b000d34ae24480069a53121c0034d27890a001a692c483000d348e24080069a4311fc0034d1f88fa001a68ec4570005346e22a80029a33114c0014d1788a2001a68ac44f000d344e22680069a23112c0034d0f8892001a686c447000d342e22280069a13110c0034d078882001a682c43f000d340e20880029a03103c0014cff881a000a67ec40b000533ee204800299f3101c0014cf7880a000a67ac403000533ce0038401000933c600383ff000933be00383fd000933b600383fb000933ae00383f9000933a600183f70001339e00183f50001339600183f30001338e00183f10001338600183ef0001337e00183ed000133761f3800899b70f240044cd9878e002266bc38b001133561c4800899a70e1c0044cd1870a0022667c38300113336182800899970c0c0044cc986020022663c2ff0011331611c8004998708dc0024cc1846a001265fc233000932f61188004997708bc0024cb9845a001265bc22b000932d611480049967089c0024cb183f60002657c1f9000132b60fb8008995707d40044ca983e60022653c13f0009329609e8004994704ec0024ca18272001264fc1370009327609a8004993704cc0024c998262001264bc12f0009325609680049927040c0004c91811a0012647c08b0009323604480049917021c0024c89810a0012643c083000932160408004990701fc0024c8180fa001263fc07b000931f6033800098f7018c0024c7980c2001263bc05f000931d602e800498e7016c0024c7180b20012637c057000931b602a800498d7014c0024c69804e0002633c025000131960028023000d318e0028021000d3186002801f000d317e002801d000d3176002801b000d316e0028019000d316600080170005315e00080150005315600080130005314e000801100053146000800f0005313e000800d0005) (ReplayFast.packedGroup 6 0x390e72187fc9ecb1fdc10583af0635370e20d86369c0338046e181f10fd5370e2e487e69c031fc40f287ee9b831fc40e78eca9b8b0b2435387f49b631fdc1b5831a9b7f0c9c3fc4dbd9b0e104a6e4c7f7066639e26fec7ed0ae621ec2b74dff8fda1e746d2c50f0ad536ce32b86531b01369e592829d164d36ae36088910d793d867b08dab1b4e36cc70489bf1b4a37fc6fe8dc91b7a36fc6d8899f131a26844a58dc51b8225344a5898f131a247448f80b309721f926e0c925127237044a6894b131e2634496892f019a13243f34dc1928e24d44a2895b12de37044c24dfd9bfa25547008dc712d537fe7008dc71bfe25bc4c38dc9134136ae4ee89e69ec327ec4fc8f6113d236ac4f54f619c1226ec7088e191b7327744f24e099c1236e46db89871ec237fc4b84db9933a36dc4c0897712f2266c4c7883b131936de7b0896d12d637147b1cdfb12a13d866fd8dfd12ad37ee6fd8f611ec636dc6dc8f5f1b853d8e6d489229ec33d244994f5f8fd623cc02888f09b2f2a946cb8aa69ebb2b7c6ca8ae09eb72bb47818aee9eaf2e5c3798b949eb33d647ab87f717de1d7c5f64f598fe63d647ab87f717da1d845f74f598fd22fb41bd8bee9eaf2fb47798bee9d233a446068f2118153a463fb8e91181a3ca46054e919d221ff26fbcc2d1b3e30ba7aacc351b4230da6ffcdfd12b637fc7a48dbf126d37f66fe8f551b5237da7aacf49126936a648e87ed123e36a472d87e49bab2b4c5688dd5044a1fe27a9c1990fdd3d463f6879d1e9f145c2b54f4d824205940af4f4b808639327a4c92d1cca24ba7a3c98d131e140427f8d849e8b1fcc30c86db083218da7a1c7eb02b2325c0ad4f418fea098c12f82bc9aa71fdc6ac8d530e293cfe2b887ec9e7b2f641a58bda9e77197423184589e7336bc73281989e6f2f6419f8bda9e6b1fdc38d88890e393cce33d87f49e6315a43f64f2f8fe60dec6e54f2d8ffa1e2444987909e57068c3f74de19bc21fea794c3b11e421fda793c39f0ff93c967128d83008a0a0a791c5390fd13c863d687ec9e3f1f9c26f8d211e3713ac6c24cc38fe609c46e587f706460c6c6618f1a9e3b1e6c37e87929e3732846c14f198f361fda78bccb51b053c561b28371100d3c4e2d985b10b6e1f943f4803501853c4626187e49e1f0cd419b8d829e1b026c04e8d7e9e170d9c1b988069e130a1414388250dee1f9a783c6430c923612782c7f50be21b4432a879b1df93c0e12687fa9e031fd434088890d0534863f384df1a42136a77fce2504d53bf633e87f49df71c5c3fb4e778d3a39dc3494ef997b21d045ed4ef78d8a21dc3634ef5876e0844389831c9de70dbc3fd4ef1822239e2777c24d06b53bb61ae87fa9dd703846c28d951c6d3ba652e81b114bd3b9e2a4854510113b962a3854d10113b8e3f582831c9a09fc0ac8cb51dc3325c6c14e678cda399a76fc7f10a5a156c2d14edd8f6a1fe472b87ee9db7185c6c04ed98cd63b626a5c7f31a963b6630b86be9d7f126433686be9d23302c6068e910f421fd2633cc6718e63afc3f74ed78b72168a76ac6b10d5a3612752c6db1d493b4e420815c9da3285c5164ecf8d3a21b434b4ecd81be1f9a6a7c6850fe9347623c8d1d1c9d352e3f98d4b1a9e18da765c1c30fe13b261a688069d8f0d543fd4ec586aa1fea761c7f90f6a391c3994ec197f6366c5fe4e779a4a39da75fc7eb1c9a21040ae4ebd83d2038275dc0e10fcd3ae63788e4e9d6f1f9c41580da9ccb399423d87e69d6b2d0c5a94eb3974236645d14ea7982e3a9a758c5f10fed3abe3f381e701b53ab642c83a09d571fc424f87c70b4d3aa622d8d849b3b36746104ea79b3a307a752c3df07c6124c33086c29d2b3a543fa4ea38e761ce44044ea18e6a1fe274fc7f31abe358c31a4e9d842217d43fb4d358fd214e469a85369d333a643f44d5d9a5635746c24e9b891e116274ccd3d1a7214d26aec7f31aba358431a4e97893e1f1c3614e958572214415d4d5d9a563572749cbd906722f6a748cc0b076e30326cecc1b1b3a3072745ce8b0fcd3a3e2ae855b1b013a063348e809d1b169444185aa9d17136c43784dc9d1306543f74e87893212f2742c3d91ce21fc2741c7f1030639a2740c6671b0139fe0b087ea9cfb34b469b8d849cf717fc3fc4e79863e21441904d5d9aba361273bcd651b0939d652e81a714bd39ce09481629ce31f942dc8e5c9cdf1d941ad4e6d8be21e6c38b4e6b838a1fc2734c1c10fe1399e3358d809ccb01e43f74e6383921fc2730c39d0ff9397e2f286369cbb1f9436d849f0979396e03884710fe939663fb831b0646328419a8d829caf1fac0948dce9c77091471d4d578d26355c34c4e5582520c92729c79f0f1539462fd86929c9f1a6c44586989c9b056c3f54e4b8f3e1e8c15a4e498ffa1e4444c878c9c8f1c1c3848d809c8b13043f24e43877e0e62720c6eb0dde202271fc6a10d4a361271ec4c50fc938ee1208d7e9c731fbc1df8077033138de07180e51b0538d62f7873d0e3138ce32686511b0138c63f781a31086067a717c0770fdd38b61d9856a9c570a8c1508d7e9c530be417e8e278c961b0a712c28b0522360a711cc3d1899374e6e98abe9c43374c55e4e1f9ba62aea70ecdd31571386e6e98ab69b4f369c4ed4e199b4e276270bcda713ad38566d389d49c27369c4e94db39b66)) (q (ReplayFast.packedGroup 6 0x27ca85ed0bd1b7238647088e071c1226f285ece1513ed42ee70a89f49c47309c7114d9d98323672748cc091d213e966038fa49d832fac7604f5797d23b026f9cbe71be536b65c98dac9beb2e446fa4eb3971e3acc7ab8b9a9d673acc5d34f8b962637567ad8afe9c0b2b3c7024e0d959a3832707cacb1c1d3d765638e169eb7386c7ad8f5d158a375456a4f5d9eba2b8a7adcf5b15e1374e54a8dd29c432a4c7104e1f9522387a6cbca8d1c39386e85c8e1b1b2e2a2c7c58a9a9b2f365c55450b994ea42de53090b5949a42ce51c90b1945642be50a8e039402382e7af89ec9c27264c7a44f5f9eb23d7c7098e0b136a26447014f5f93ba277a7acc97b1bef253c4b24df991c637e27aac8e11bf1388e7118f551bee30ca7aacf551875388e7118f591bee30c27accf5518713b067608bf91eb22fca760cec1180137ce6f98bf71eb22fc26f9cec117fd36b66d68f57173d36b67598baa9beb37d47ab8b9c9beb3acc5d44da99b523d5c5cc4da99d662e92702ce051b52375456e4da99eba2baa702cf5b15f138367068e051baa2b6a702cf5d15d138367ad8af69c1f383c7068dd515b138367ae8ae69c1f3d6c57a4e179c2e383c6ea8ad69c1f3d745724e179eb62bca6e9cdd31c2e3e2c5514e179b2e2ac2710ce211c2e3e2c5504e179b2e2aba70fce1f1c2e3e2c54f4e179b2e2ab270ece1d1c2e3e2c54e4e179b2e2aaa70ace151c2e381c4dc8e0e9c2b27744f14f499e9238547068e05136d3d264ee89e09bf337e47a48da91bea36b46f98f5ea15b146c3f650ab884a3e8c3f250a997162e248548b8905da2e2a854c6d70fe9429e37b82fd0fcd3c5e6c687f304e2372c78b81fca14b362c0918104a1470bac3fa82f30c961a02850cd8908be11627bac79d0fee1e8c3cf8f750645427e6c4809100ee01a27b5c79d1ed53cee6c48f3a9de31fdc19b8ef09e3b3c743fe509d9b160494082509b8f6a1fe43db8e550fdd426670085ca9bb736546ed50978ffa1e74381878aa12b3da43fd4dd9896615446ec4da19b420bdc1e983eaa1271afc43a86c6a1231fb42b9886b0ae13ade75b8ecc9cf339e43fb4e8d9d1a1fc2847cd91011d42361d087fca1170e643fe508987461ff2843c3250ff142162b787eca10715b43f650818ae61fb283fc53f0fd141f615a87f4a0f736342f150798e321fda83bc7330ff141d66ca8614a0e71cc43fc50718e6e1fe2837cd9f07d141b606287e4a0d712f43f2506989761f92833c4bf0fc941962d387f0a0c7168c3f850618d061fd282fc67f0fe941766c681fca0b71a043fa50598c7e1fca82bc63d0fe5415618d87f6a0a7362c082505185661fd2827c2b70fe9413615c87f4a0970af43fa4d999b320c1a824c2bb0fe9411e6c9852aa08b36240345043817e1f92820c0c90fc940fe06087e4a07b030c3f2503b818e1f9281cc2690fe540de6c38028a06b05743f5503384ce1fca818c3230fed40be18e87f6a05b0c843fb502b865a1fe2814c32b0ff1409e19487f8a04b055c3f4502382a21fa2810cd8f00c9407e0a987e8a03b05543f4501b86ba1fea80cc3570ff5405e1ad87faa02b0d643fd50139b16141a808c19d0fdd403e0cf87eea01b066c3f7500b83421fba804c2710fe5401e13787f2a00b09ac3f9500386be1fea800c71b0fed3ffe38e87f69ffb14ec3f44ffb8a6a1fa27fcc53d0fd13fde31a87f29feb14dc3f44ff38e3e1fda7f8c6370fe53fbe6cf87ce9fdb18ec3f94feb8f1a1ff27f4c7910ff93f9e6d087d89fcb1e243fe4fe38b521fc27f0c56b0fd93f7e38a87f69fbb1e4c3fe4fdb8f1e1ff27ecc78b0ff93f5e06c87e69fab035c3f34fd387361ff27e8c1c70fe13f3e27087e69f9b362422c4fcb89ca1f9a7e4c4db0fcd3f1e27187e69f8b13743f34fc38b561fc27e0c4df0fcd3ef62d287f09f7f16843f84f639b420faa6ddc33b0682201a7d1c039006e1fcc21487e89c0f381c7d189971332263c4c68dc71b763e8c4cb8dc7131a263c4cc84f10fce25e44be89671ec6252c6da894c9b771f9407587e712ee25f44b38f631b6f252c258894c9f473e8c6db897912ee36ec6db89771f7e3e8c7de8f6312d2253c6fc8f491b5237d46d68f5f1be6238440f88e29f7f36dc4bb8fa30fca258c4b38fbd1ec536ee4b089671b763d8a7dec94b013225327ddcb671daa2da27dcc7f10b723b7a7dbc7ed08da1e7c28c856a9f6b053c3f44fb3848e092c6bf4fb18156029c6bf4faf8fca16cc2368e449f5b1fac0918dce9f571af444686c29f071fec1ae835b0f92215c7c14e6d9cda1fda739cc7b18de39ca7d4c0dd0fcd3e9e3fd835d10ae0d6a7afcf5f11e936de6db89809d233a446084fa59d22303a7d1cdb7130536a66d489209e933d244984fa18fe600cc63d826a9f3f18e43f94f9d964a0a4c5934f9b96ce1a9c5b44f999c021bcc26c80d89f2f01dc7cac6f10fcd3e4e36d8ed90d7e18646c04f918fe609a465d826a9f1f3c0c12486be9f1b36546c14f8b9532380454b4f8994da292c5294f8784da1fca7c2c7e5018220bc05f4f839e061af27c0c12906553dfe3f98f7d84e23dee40e826c9ef3324c6e74f7784160ad27bac20b0fe93dce3f781a11ea60cac6418f0e9ee3057c3f54f6f824a1faa7b6c7990f2e20227b5c7f70f3e1e8c3fa820b06353da61ae885506a93d9e351869f1011) (ReplayFast.packedGroup 6 0x3d528cfc7f31eaa00ec6fc51bba3761fd48cf91c30fe547ce5c58b8923e642a488187f2a3e747cc3f252219856388a90fce15217947163f8809503ce471290ec04118ce40da90dc7550ea6361290cc2e705de201a90bc98f01d6263290ac7f70fe617b482c8d631fbd484e3fb85152423179c77d4d1b9a3633dc6c0520f8146028435f520d894e12ac6c0520980964822905cd611aaa1a72904c02b206d481e87e82e30d8946063f284eb083e4604902c86920cd480e27684ef101146068c087e4a40311b477e4da39b4611b474a51ff98ce00fc81b51418fee1fb46768cef0a2a450469f8f3ea3fb1fcc82b9059084e3ed48fdc75f1de73bcc3fb51f99f3e356c7f851f78fd601343f581291b9d34de7f08d37210947d6110905ca3e747cc37482ed0fe547ce37387f4a3e333141678d82a3df0e9c1d251ed89ea13cc40451eb8fe2073c73551b5a36a41628f4c2971b05479e1b18806a3cb1fc40f08e68a3c72f4c871919523c32f745ef8e9317922f328efca1102f2284a7a4c9ff1f15371e5ad8b6c9c1338246e38f48a3bb1e743f651b1839e46c43f651db9eaa3e8c6fc51d9965a475e5828b18a3ab28442a18a12a3a72f643aa8bdaa3a328440b68a12a39f1fa428885431ff147365de8bcca39703943f34d1f9a4a347c82d51c99a9e34ac77e51c782fe06046bf508f80ea423a8e2c7f1039e39aa8e1cac11d3a2b0a8e0c7b507861fe28dfc2031afd46f671b903aa2072e248818b8aa3772b046f18ac2a3270ccc8c951b994ba15ec52f51b783a2073440351b590ce415a8d9c5150e7e3f7a8d8c5170fd146be2328d80a35b263c4c680f701fa360a8d5d0131b0134e669c8f3ea3531f9c0f38fd4a34f2d7c5b851a580d641128d1cb71170146863fd82491d89467e5609167158546763f881e71cd1466e111905c9d07078c7414d0f9fea343c7fc51999782465e5e88bdc9b8b37146c151959eae37cc6ce8fa51c323a9c70351938662201a8c5d18b0ff1464651f8a52a31f11947e6518d88d61a1a8c5c331205146263f287f3083e3e7c8b78d1510d23c428c3c4611f9946167e5886d1f81460e2f88d119fe2344482c5181883e13ac788517f8ff60db47764fcf8fce13a423b8fcea2fb0db41b0517b8fea17c43d58efca2f31fcc211875d1fe145de23c8fcca2eb1f94371842322e71f9423685bd20d545c66c28d631ab63f7a790c7af1e421fd28b7cd151a22419a694cfe11a523cfa8b6c7e509d2119c722516b8fee44d48a051698b62453c2d651679bc608343fa51658d9e1b7c75151639a263fea8b0c7f306ea00d481c515fa0222104807512b875e44aa8aed1172045456e08080ff100d45667df887d20c9455e20c8dbca2ab1fdc4048ea30eae40028a9c5c50b8e3a8a8a8cd211f82345489a514f8a5e14b46c0514d883636f28a5c12520a545263fa84650f5643ea8a3c4ad0fca16cc27484670db63912797cdcb1e5e45163b087e8a2871fdc3d585f120f143ee3fa85f121f545063fb8ff31ffe17b428a8d84a27f3ffc6af8efaa27b1bfc3808d80a277179c83d501986d6406289ccf21075e3f6a63bcc7318ee40ea89bc17f214944d639e873f1b0944ce3f591251cad44c6038912f9b461f92896ce0103c24192769c7eb1da63932895cf211fb144a6121809f220d449e6418d82a24b07740f58806a247080482e5121a0c6060c3f7511f8312061c6bf511d8b8a16bc832511b839e075c83251198246414a88bc16502d2360a88ac7f304160de481c51138c5e18cc77d511183c2073c0e5510f865a1fe2790cf21076e1fda886c169203d442e37e835722130dac3fb5107805a40da882c4a51f99440e17886e50fe9440612782511afd43fe38187051b0143f687e86d705da1fd287ec6dd0fe5378e6f185f30fe543ee3fa86d11df937861b58de0a1f31f948208827207943de1b5823d202d43d63f280f700de41b2879cbbb179d36a65d78b8d1b5143c65b58b7aa1df2d245ae50ed96922d62875cb2916793d6e7ad8b14a1632c0458a4f5d96022c6a6cbcd971eb942d65318a76a173298c53e50afa15e293a70eca3b149d386e51d8a549c07380c5164f5f9ebe282270bc9ef141142de7af8a029f1727bc5014dd59baa3e2c5954dd59eb6375458b4f5b9eb642dc70b8e1b15913d6e7ad8b02a16f42dc70e90b9151d42de85990b714f142ce85990b514c942ce85790b314a142be85790b1147942be70190af145d380e7058e031431382e7af8e0b140937366c48c551c5637327afce131ebe27c2737ce6f0ff53a6e33484611b12156423c8e9a9b3f16fc6cf86e10ec61ea43e750e98df210f2873c769087543963e584389d230e0408c4df7878a08627acc3e505a537ee1f2817c9c1338246fd4f499c1225f47a48f591329384e7048e131bee25fa760cec11d213d5e7ab8e90a1c72f5c5f150e197aa2f8a86fcbd717c143765ea8be0a1b72ed45e350d9976a2f1286bcb851b5943565b28b76a1a72d8c5bb50d196ca2dd2867cb6316e943365a18b54a1972c8459a50c996462cda863ce051619374e5418dd2a18b2a146e950c394b629ba860ca35148d3d867b08a24a17f3d845114dfb92fa384a704ce091bf6254a704c94f12d1388e6128e229c0f308c7114e11984a30a270ccc23185142f685e8a0c9b7342f45054f61a17a3d845074e159c2a))) (q (q (ReplayFast.packedGroup 6 0x50c3f5804720694aee3f687f11b7e44c48294dbf8fda154c6df5041893e12dc8e59040a54f324c85287eea263324c3ce87f10aa6198495587950dfa1fe409287eaa50b0f5c1ec87f10f920f441c9839705524a14898837506da1fcc3fb92a725763d843f58f0b19561fc43f685b30b6e40f43f2802f204a324c3308fab0de21f9c023816303d21fba655c7f1254e1fb46df879d19564aac3308794a2634a141a9913107ae0f643f887c907220e4c1cb87e91ec24afc3f887e91ec20ab489892a70fda3d443fb8cf92582324c28c830d1fc2420481487790ee63b543f6857b0fde402c70092b09dab363c76a8d8f0fde4ac4700900b1ea6498473292b2a5831fbc85287ea99f33d4467c8f510fee1fb408485191b063f8465b8cc10ef23c2267cd053205e331467c52bf8fe60dac95087f6a57b011413f503d8b6612dc8e5903ca57744c495287eb214a1fba785c167222e0b1c1608f0aa573362c74052b78fd638043fc8f6f24b63dc48438c6d256b32dc6c152a1a5421fb2959c5f90d2d4ac63f89065095a1fac3f392ad80864aa60f48dce9e971fc48ac8e010fd605d47a54cf99936360a784c285050e3c244128fab207312b43f35285855a44c41ec87f10f920e441c98397254e4a1480b83d707b21fc43e48d8b20724a9c15482ad22620f2c1e88391072e3c0c3f68cf90fca4aa425b84ad096a12cc3f380e5207a4ab47a890552062324c66b8c7318d640d2954cd8b22621fc49538cf90fca0ab495487ed0fe21fa40178e5d204605a43f55285a50a1fc495382ad25621fb2942c7e91ec23d443fb9055206204249424e718fca108c73852b19b7e41543ce8cab255619843ca4caba0a61bf43fc81250fd54aae3da92aa9b7f041c649810b1b061fdc65b8cc50f3a19846df8cd58dfa4abe3da8794a397127c25691cb0fc9335e66c87e50fce039487c8cd719524abc66a8caaa55f201c6668caa995332a47b84cab808a408266bccd918da335c655880719923adc3f752ad8fda0ab48988d8b0fd24a9482a879d21fe3a04955c7f924d21fba952c7ed021a042c952503d8fca16c42db87e9005e40f2954d1310fe23d848ac8f511c0241547bc8c93221b31b47b84e5d8fd241943f58e0102d2407c6498f7099f31fb43f8849f0db616cc76c8ebf0d7e418c6c087790fd633e42978fe11cba1fa494c80b922194a9e2a987eca54b3f84951c79d0fed40e61ec8391072e40e411e87f29e271fa494c901ea04716c42db9022a53f32dc66290310dfa40aa81cc7f305520ab489887f1198640246e590391982360c94f87e5006a02dc05a87e90fda3c4c950c5531ea14a7e3f8929f0aa61fb294fc7f1253a1fa42dc8f50a53b041c829811b0fd54a6e6eb8c811fa94a6608990ad0fed4a5e3388e5b20994a5625a8e669ac3026425887e69d031ed474087949a2341646888d611b094a4e2539176a5231ff48e086611fb54a3e71b8341250d4a360c287ee990f40fc643903ca5170d8c1b04f1b89d23c6a944c7f304160dac81c514586ea4512943c0e701d2201a942ccc51b054a0e3f4836b0fee145c3b08ff4a5031d843ae9015047a1fca93fc7fd075e0e6a93ece091c26485c4bb527b87be1fea93cd0fd214e0b54363527797ba37cc7d25275995632a472652738fd604840b29034a1673f8c43b8fc29c2b43fc89d51e3a2ce1fca8cad19517ea478a8cac7f717ea2f4c8719243232937e66fc89ff0fd61fa44f591d11c2a281c50d50d797ea46528f9d1f321ad36a65d691f31b513ace8f98eb2a17737e485d4d97a376365a707d1bb1c1d467e6fc919f216629f2706d1bb1c19431e8dd90c69b7337e46dc52719bf238527afd19f1bf23d7a85ecdf921793d6e8cf8df923763d6a857cdf9233e42ba6ead19f1bf246ec6ea8b3ca16f467c6fc90b6a4df467c6fc90b314ed380e6fc919f1c05382e6fc919f1c15384e6fc919f1c2538266fc919f1c11430685f90c09eaf2fd47ab4ec197ea3b026f9cbf51be5436e5d690daa1b32eb486c4df5a3e637d26d6d1f3170e36b2936cbad176149ae5d68bb29d3b378c74e87f49ec70f0417d81ed07a63d8a934c12720a53ed67da8c732039499e3fc92658252402a931cf89146e28fa930c57f0af63612836d03b103641b292fd05f110a416a92ec65b0cba360292dc1251b9d49663f4907f10f23c8a900c6d52401495e112869ca4ab1fcc1488031200d396e72d87eca4a71fb4235857d1e6149463fa82e31d29493e4c784f11319493637e91351ffd492e87f8d810bd21c82924c3df07c61b0a90fd0ff243e3602923c7f1248b07847e8524397ba2f7c77c8bcb179949063f48417247f16f47fa523d97b2486c5ed4e418e9e1d44720523ba33e37e44ff8e02a4731fc40e78e62a46f4014146828f100d48d630c92338da21afa918c42f082a36f2917c7fb06ea405a916c7eb03c248ae0948f70a453154c3f78185244f0784731522596222cc459992239f3a2c6457d8b04a2072cb45978f9d15f642c28f0cbf517a647848718ec11be642a66ce91c39f4a3a9c91051db8e820d243fc4f618b621fb290fc7f70f3637462f48efaa17f37e485f8dd113fa3d5490f8f609ba336e47b04f55a3a227a26fcc9b11bf226c44d98f551ba21fb27aac1130fd137e63fb90ad1365467e8cf8df921563d528cfc7e9233e37e48ed87e5084e) (ReplayFast.packedGroup 6 0x1acc82f846b0fd9428666b8d829a3f1fd468f90a0a5bf16dc3f6512f8b6611b483552dda58e0f5c67c87f50caa0f643f887c925ba3c0c35f86d1047a1fca96ec397199a4b7272dce5b225d4a9e82992a70fd53d666c78d82999b4a9c3f552dda5ba33e41ec87b50fea19543f887c91e5e1fb26f3c5b1229e418a797c5530f3e1e52956d2ad0fd54b761c987f925ba33e43fa8393072e3cbc6f185f125b6414a797c7f50f36195482992d11e5e32848144f2f8fea1a9c3fa86d10daa1f9487e879b18b240a43f990ad198a33641898d831df600c48a28f2f200a379c6668f59042d4b763fb833920514b6e3f992c707ae33e43fa865507b21fc43e483932592421c65b8d8325b643f436a92550fc94b6e36190a71e4a3e52964cca120514b463fa86a71a9d3d667ac82d0a5674b1c1eb8cf90fea0f641c9839725664b4496452d9a0f221e47f952d1a5a2185c3f98f030fea338c6738d8b215a36fc90f9145202d4b4682987ef02461faa66dd1451fe53d2e87b9017228a3bec85692d6a59317a46718ce721fe19546c587f10f921afc83d86d10fe64b2464990ad0bf63d2c18990289e97338c673921f228a08f41ad52c9a0a617ec7b787f8a5731fcc18b83190212389480452d79ede414a959c7f71b7e1fdc96383d719f21fd432a83d90fe21f241c883970d7e43f436a86d10fca1fcc1b592b30fee1fcc1b58c931b6240b465e8c9b1b0600c477f52b3847a3df466192b30622414a959d02d02124aca812c7f70caa352496186bf0cea46f2959d2b31dff1fcc11e8efea58f33e43fa83d90fe212d425992c71c8e1f2481287eca58717946f18db10fe536fe30b90f70fe540966c587f10aa61e7c7404c6b808a3b32963c3d919f20f2c1e88393072e1fe43f884b51b1612cc6c092c721fe31ac09387eea58f1fe43f8849f0fca4b1c72d9025024a1faa812c7f1095a1fdc3fc87e72052336478783310fd640d481281751b7d4b1e3fb87f90fe21fd48de92690fdd31ae3fa85e90caa1a9c95d8c6b0d6e41ea6dfcccb100d46f6087810b0fd21fb42d88553192f1e7c7f051318086360a66bcd8f1b0931ae3fa85e90f36353a7beccbd19823df294fc7f30fee082c6614cab8bf641ea942c79d0f2933e667c928507ae0f643f887c907960f441c88393072e0e546554f098b621fb2654c49f096e472c6644cab9956405c3f68ca919261fc42a986610fd23c0c3f58f090fe2154c3308f0b1e06362c24f84b7095a12d425987e50fce360481a929f1b0638dc63590251992335c15387f3258a38548184f09a2b21af470086f125a6373a654d0530fd6048c3f752cb8e0644ea95dc5fb257540463f7900b10564042969c04f0fcd4a7e65e8cb7198a4a7c81890870f3a3a0281ac7eb206a208c7b84f0b8fe23c2c829866125a532ae80b8f0319561fb496587f10aa6324c0a28ca91e124562655cf030fe232ac24f84b7095a1f943f387ed1952414c8988c9720aa40b440d82a7197a326c8de4cab8cc23c0c3f886bf0d7a08f487e86f10fe61f9c36886db20fa1f9465e87ed0aa632ac6df802f1cba16dc7c24cab8fe21fb42a990532262325c655902d1036326c72e8d829e1338047b85041896e472c8364ca98aa612d46c584b31b0212dc24f86611926042c6df87f723961e7487f8cc91d021fcc3fc9087044a385263ac49f256b1b6c35f52d5809e3b8a637c7f305d6458289dc617227533263f2803105d640ea95dc5fd210d325e6498c969957324c3f887ed0b6216dc64bcfb5203a325c6554cf9a50a0f5c1ec87f10f920f2c1e8839107260e5c1ca835319f2414c95d87e91b161fc433092d31992127c25b84ad096a12cc3f287e71b0231bc3f88d8b20a6198496987ed0fe24b5425984b51b0212b43f3849f0fca146495a87f11982360c63d8c751952410295ad2b50fee1d8487f879d243e3bec90885eb1e1131be3f6855318de154c6c090ff0f3a4b1c74087f3205233649614c6f8fee0dac18a830d256a1fcc81492c51982334430b87b51c8e3a046c18e37059a392c637869724f24b5a664c7f120a6198496987e919924b5495c87f706d61fcc7d592c90de233047a587e6999319848298cc919b633046c18c7b18de40d266dc7f125921fcc3f592cf1ee23de46368d83058e0b0478a4cc98fce1bc47d587f319920b3466c8cdb20524b448084cc999a23c5466482c11b061fac0238282a5af399476652c78cc2185c70a92c719b24b12784c7f305d641f295ac66106d60c5418687f32052185c3da8e470f2a392c93c8283256a3c227a5cf4b1b054ae63f892d522b2414c96987ed0b621e7483192b70a5e1bf495c52d58aa61fb2969c10919421fb43fb90290aa61e7466a52d19cca3ae2635cc7318d640d2668cccd19a2201a967c1e90fdd4b363f887871cce14bc83152cb8fde42943f552c98cc23eac85386f105063c243f392b5808a4ad2963c6171c2a4b1c66792c4a58f201c66685fd1e114b162fd85fd20554b0e3f283651e2a0bac94382c120764ace0188d82a4231fdc6c090ff24214ac63f885b10aa61f94738849f0db611848318ed9229d3b5687e86d120f94b0625a84b31db533e664987ef214a1faa95fcd811c8e17ec30b907aa04b127c25b8c769957324c6c18cbd198a44c48174f0b82361faa95dc36d0fee4aec1b687ed1e1644c43fb4f0ba0a6)) (q (ReplayFast.packedGroup 6 0x492c6df901723ba336c3fb4f13872e1fbc85287ea9dff4aec2fd8f6f0ff1492e6c58d8119264aec83d8f030c2e1fcc80b90f70fee42b43cd91452495347e25a8d8b0966360424f87e522ce4bac2f485e50fee4b0c08487f30fee0dac11e8e251ef6330a972cd8b07ae0f643f887c907260e5c9728e671a3e1f9477f8f131926417c3f685531d5638043f58f79009e1f9c7a98e65230e36046a486f10d793bfe68f87e51b160f5c9728e6725ba0f643f887c907220e5c1ca8eff1a3e0f5c96e83d90fe21f241cb83951f224a8c6af8f750fee1e743f64d5f8fe21f9482f92d9021e1fb42a992b11f6e3f843f987f5109a368a951c7e902164a8c6af4f918fd642943f74eff9dfe1b5435f86c31e26362c73387e50daa3e3c3f8905f1f224b9c3f84f91a5a23ebc3f64eff8fe2362c73387e52096413c87e8e5b0d7e1b0c7c78f1320be391496892e78ef63a3c6af92e70fd14b468538eab1c0213349684f138fd642943f74f7586220c543f68f7525621fca68fd2e525ba0f5c1ec87f10f920e441ca8d1f1e263bfc7c892ed22ce1fb43f885531b16399c8f18d5f0fd216c428c915925b238049748fe10fea396c104904d1b0643f497786bea5db347c97283d90fe21f241cb8d8b0fe2414c96b8daf25da1fe28b3d1671d3a1fca977cf03258d357e085810d20f13bfe1cb8eff072a0e4496e92eb1a3e362c1eb92e51cce0f643f887c91abe0e541c892dd25d6347c97283d707b21fc43e492ef1a3e0f5c97292dd07b21fc43e48391072a4adc3f692e90a321fc42d885531b16399c35e8fa10d854bbe3f987f10da23b6474791bd0fee17c496c4d5f8fd2042c08687f720f217c43f983751abe43f411e9160a5db4aac74090770bf63a3a975c7f52096209c82752e98fe2154c28c85b11b16399c7978fe108ca360497386bf0cea1a3c83d52e79b7e352496c4f139a3e362c1eb92e51cce4b741ec87f10f920e441cb8395214e3eac35e86c30fe63c0c87e8f91256e45843f48eff0fda154c2d885191f433f8423286751b0236fc96c4eff999a414a7c8c3d707b21fc43e48d8b25ca399c7d587f31a3e0e5c8b38f910fde478c85287ea9f230f5c1ec87f10f92362c9728e671f561fcc8b386c321fa1af47818d1f1f220f5c1ec87f10f92362c9728e671a3e3eac3f991670d8643f496c836b040e360c0188efe9f231fcc3f4803506ea3e446c18fa1203e3c4c0859078a3c7041c08492d90fd14b263fc811d259204748294d1f87ae4b9496e83d90fe21f241c88393072e0e543bd8d1f0f3e1fb2785ccbf1b05347e6c58e670fea47743f98fab214e347c8ee87f30c2e3b6487e904b1d3a1fb483d879d0fee17ec3fc8f6f25ae0c448144d1f9b02347c41390fd209e1afc78187ed0fe21e743fb820925be456470092c71e16360a68fc7f50fe241348258e5b0fda3f343ce8e650fee082496f87ef22b2380468f87ea9bc7013c6eb4d1f82463d4a96fc7f70fd20db40858e7920a6326c6c1802f203e445c3f552e5a5ba362c1eb83d90fe21f241c88397072a337c972877b0ef24b7c972879f0fd94b7e3fa92df23ba1f946718cdf1dae1fa41ba823d202d4b7e3f986191f261afc3f290fd20961fb43ce8de70fee1fa4085820906da414c73c8c9b1b0600bc7da92df1cb947763fa92b7041647743fb52a3a5461fb276bc7f1229e3b5a972d2dd07ae0f643f887c907220e5c1ca87ed0aa6379c3f492e50b661f9468f810b021a1fdc83c8fff110e1fcc1ba9167256e19546af90fd047a4582972d2e520c6340c67186551efa1afc8de810d1bc64a92972d2e50216043495287f720f23ffc72d888723c6413a972c6611ef9357e35f8f031abd4ade3fa82eb2095378e33a90789bcf338c66f8de70fe1347e3308f7da5561e5296dc04f05054b8e87e86bea5b34b643fb52dd87b21fc496e85530fd94b7696e8397254d4b463f38cf98fd64b5696a92c78fd6011c1418c7b1c994ace0228eb6a5bb4b7495992c719f21fd41eb83d90fe21f241c98397237a4b4487e86d50da24b8c3f287f50fee1e6c3f887c922b2380496d8f7d2142360c68f8de325b21bf495b52e38fd21f9408387f306ea00d477f52d18fee1fd43cd8c930caa4b4437e87b50f294b4636190a70d7e3c0c3fa92d1205217c46628ca11e4a1fca850cc93193e402a7bec7f3047a3df268fc7f3047a372a96dc7f122b21fdc8568c930ec23ffc37e92c9256d357e3f98107006a4b867128f86a0bf16cc3f64f258de23c943f352dda5664b1c1eb8cf90fea19541ec87f10f920e441cb92dd0eee1e1482f91bd0fee4b841ec83d70fe21f2467c87f5258e4acc96e8785072e0e4c1c8877720be46f43fb86d10fe6357c67c87f507ae4b741ec87f10f924b1c9598785072e0e4c1c8877720be46f43fb86fd1926456496492b69abf1fa41ba8d5f197a1fd436887f30daa1f9487e8c930dfa4b246c180311dfd357e67c87f50da2357c96e86fd0fe60e5c1c883d907ae33e496392b30eee1e1482f8c93047a4b6a6afccf90fea1b443f990fd072208f466152e18e164b428dec7f1237a042c3f684651bce1fa282fc7f10f921fd432a8d8b20a64b5c3fc889b0fee417c1b587f3246a1b446c092e11bc6357c8178cc50e96347c64d90a0a5c31fd436886a71a9d417e3fa9055205a32f46f18c9b0e961d246c18d8f1b0a) (ReplayFast.packedGroup 6 0xe441ec83d107961fc43e492dd25da4a9c7ba910d199a1e149474ccd872a0e5c1c9839107b20f5c3f887c925ba4b9497692a7199a3dd46a3910d1e9642b4649910d095a347c3f39011193e08f47128f7b1df6451480b4f4b8ff2324c3f887c9047a40a46508da31b063d2c8b3925521fa1b0c8538f249e9708f47a54d47913644343f886610f6a1e542a987ec9edf2dc45ee8b8117a237d495cd26b17813dee11e831906d63dec95c4f75872e1fac85287eea5574aac3ca4ccda54e4bb496e8d8b07ae0f643f887c907220e546668f751ede351c7be910d0fe23ac48568f0922264b3477d87ed0fd2188c1bd8107006a1afc32a87f525d60bac10292971b063f8481181690fd53df67be8e670caa1fd49758f41040a09743f68de70fd2407c88b87eaa54f4bb497292dd07b21fc43e4839107260e543f98ccd1eea3dbc6a392a719263ac472090ad1e124b343f481070fda1e7477d91fb0cc21fb43ce87f11abe1e743ca8da30f6a40a26afcd831b1e00bc3f59117204634a46af4e4199261fc466687f7021246f408592e70fd21fac6c191591c02011c6e752a7872e4a9a6afd21b226a40a2966d0ad0eba3bec3ce87ec9e130c648de92eaa5bf1fdc6c587f10caa1fd497392df1e124b327f7c5b50eb23fba7becd4707b21fc43e48ccd072e1fb43ce8f7c9a8f0e541cb839307220f641eb87f10f924b7497292ed199a3dd47b787830efe3eac8538d471e06362c30c8d811abe1fc46498e410dfa1fe48148ca11b46421c6c182251b1e486c23a86971a563f32720c7f7021246f497387f525be360c9638e0122b1351e7ba83d707b21fc43e487831f561ddc1ca839307224b7466692e50d7e1b649258e5b1abe324c78987f7215a1bf48418fe11a8e39048144f6f9eea0e541c9839107ae0f643f887c925ba4bb4666866b0c2e3b64368924b25d6396c8b38f6f0eee1c0c3fb8f131abd3dd61ec87f10966362c25a8d810c2e0e541c9839125ba347c94a92e51ede1c0c38387f70ff20ce47ba8c9320513dd61ec87f1072e3dd27b7d07b257617ec7b787f8999b154c3f64f599db21afc30c8e8ea1434bb497292dd1b160f5c1ec87f10f920e441c98397072a127c85083971eb2333482950a18fe642842ae87871f2542863f8849f0fe61b6c76c8d8b2142417c8328e011dfe1fc424f90a120be1fac3f986db1db23ac46c590ad1d324a943f68e5b08c211b43ce8ed71f26360482687831e8a02f405d920123f6457274cc7f1093e418c3f986db1db21fa4966917908461d748a78fab1e063a6474f8ff71ff64b4468b8ea9098d3bfe3fb81091dfe46f49738e6724b6360a7acd2ed25ca4b741ec87f10f920e441c983951eb21fa41ec87f120be4bb496e8391072a3a043bd8fb723b93a061ec87f10f92362c24f905f25da4b741c88393072a3a041ec87f10aa61fb2740d0630a5e4adc7408e5ca21b1e6c8ee4f598fe2417c24f810b020e04343fb87ed0aa61e7495b8e5d1a5248047ac9134a5db4b9496e83d707b21fc43e4839107260e5c1ca92ed0aa61fb2958c84d20994bb697687f72142042c3f687e9256243dc3f952eda5da42863f590a50fdd4bb6976879d0fd94bb63f887e5093e417c8328e0125da480485087f10fca127c82f90651c0242b46498d8f221a1fe46949134a14342846c1525b893e3a5c977c6bf214e4bba886c7eb221a496a900cc931b4640a433087b50f29368e1a387410ff14bb63f887e5093e1ddc3c292ed1926417c6d190650fee1fac70086fd0ff2496c8148f71068e328497452e5a5ba0f5c1ec87f10f920e441c98397072a4b943bb878524020e541cb839307220f641eb87f10f924b7497292d719b6357a900c7e5093e4bb4649905f20ca1fac7008da30fee1bf43fc925b2052421c7b88ca119724ba66368d829b471f943f8810b0fda3c4c3f48e5b08da368c95887f5209e21343f952ed8fe21f9424f87850f061ddc97687f725d21fdc6d8916704161fd490087eca5d31fcc63a8fab1e064ba42dd85b90fd20db481690551f6a4a7478552e98fca1b6c3f8849f25a2419c211901706da1fa2976c6fd25da1fe28f1c4b509663602976cf6f20a54b9e3fa820925d53dd682984b50966391c7b787f89abf0e5c3f590a50fdd4a8e7ea882f1fad3e467328692a49743f4368904ca5931fc425a8de699b71e143c187770fe2336c25684b50966391c87f87f70ff21f9c64990291e1e4ab43f74cdb99261fcc3f887eb19b643f4368904b209a459c72d87ed1e261fdc63986fd215a1d748fd92c91fc21fa48148cbf1b06445c9254cdb8d7e3b6477791fb1d6231cc8de831525d5492e01790229e271fb4085810f0fd216c47f04c738fee42b47ef4eb1a2ce4bac8de8eb0a5af4b943c2877725ba0f643f887c907960f441c88393072a4b5c947cc930fe21fac95b849f096e12b425a84b30fce391c87f87f90fee0424085810f231640a481a87ed0fd24a3c1998f0f02ea31cc2d888071fc20ba472d903aa56f397438386fd0fee46f43fa820b256d39763f58c930fe240a48438ca11972360c0188e5d22b238048868f789cbb1fc43f4911706ea1fb48118e5c9dff042c3f68de70fd14b5e972839725ae08f43fc86fd0fee0dac80b52e5872a0e4c96e83d90fe2362c9729295096a12cc6c083911a3e127c3f28eff20f63c0c30b87f31e26)))) (q (q (q (ReplayFast.packedGroup 6 0x421c64d902aa6971fdc6d8836b194332848185349a3c63eaa9a3c4791f914d163e38e8f19a94d0e3fc8129210d3c4e3e38f129e1301d47845341850e2094142533f8aae15646c04f07964a3c1c593533d809e09fa99dc7eb03c2395a99cca8925ee2a1a85ed0bd13fe281a99bc7ed0f3a3f8299ac49b22ad46ae87f91aaa6671fdc28b85f126633f7c997c89b1df54cb66898d84a65713dc27e8d84a65312443f352e385c64b8a993ccb3196e4122992ccc5197e4122991c21d20b939563fc83bf1ca94c869728c4ea63f1fdc83c88871ffd4c762aa87eca63712942548d80a633013c17c827ea62f05ac0b38806a5a31fb43cf85bd0aae4b4298acb4f17ba2d7c5e88b71254a4ae2989c9eb1c2e1fa450d8a1d23a227f47c550a19b664282741ce830fe14c462f28db320f54c3e7cd8b6ca4b31fa420e9258a61b38fc6c285f90d3949666849258a6171fcc2f39178a61319bc77d53078cc21bc435e4ecb8fe23b2c41a8fd0a3431fec1ef91a0a187430c5258a56a60b1fdc3ce8efaa6071b4432a86c8a603419c693906a9d1b3a347de928f0ff9489e91387f09c0b4bd483150db8fce25dc6db8e089c1f2c945938f9d0c8e1fca91bc7f31e2a48da8a9c7e722a64542935c7f71d4620243d290789ee73dcc3fc51f3a3e649aa6d6cdad24d543666d690d89c3f387c7074db99b72287a85ed0bd144149ae93590daa37749ac5e14eb39d662dac5bf4e0d9c1a46ec7028b0ea5ff3834585526d9c1a2c22759ceb324d937d65c18df4a5fb358424a87e6a5f70f0c3f752f99ac212c43f352f7a5ee1fb42e181d70fc94bde3f485c10fd94bd66b084af0fcd45c63f687f70fd2145c3b08d291ff23cfc68b8d3b22e13b8e9638ee29eb3220c7ac508f98c6423a979c7e501ca4b9481d4e1599ce3852926d24d0fed487e90f87f69d0319547404ea98dc63aa287bd0f70ff54b0e2f492c2a16742cc3f85291877e4a42941c3752505425e3fe8553212d499e3f787b52382499a904c093241146c60e781d323623fd2978c4910b8a13b47e0511da23a1fc2882c55108ca44126e6d0f70ff5441e1229106a0331fec12190189f031fe41df8f809c6b38d43fb4c4f989e373294ac24723e94a4e3319292a59719ac9654f3797b22f6c79b9294a05b40b43f8525fa4be1fd28acd1590fe13c9e2a7850b0a5a404a6f0cde10ff53ca69478f290eea3c9a70bd0bb1c2d3e862558e5d0fe643dc3fd4e9d8daa124c3614f0b9fb64a761f187fa9f531f9c03a8fa89f6b1ed47ee4cdb8f3e3f6a96bc5531fb13ede05290449c631ed471887f89d031f1c7974ea988da3aa292dc41f20ad3aa62f887ab0d0d4b462858fe09fef17c43f94e9f8f6a1fe28aec7ed08da16f47a852018f6a3922735c6c51dee39ac25180a30fc94a965c08df49d33013481b4eff8fca00b481d505fa3f23612695c50f2025357e3f781e102463caa720c7f90e7a17e483b4f4185f20b7a713c6d51c4d36d605280a91afd35866b08db50fc93b363f38fa910463b32733d1f321b1408e77c87f8a52f36a48e188069ef73dec7cd87f4a59b01443f551138daa1b0a784c7e71f52209475d4de9a2ce37a2758cb6d1efb49b45be8eb29e4b08f48868f8ea28b03b427887e69d5f1f9c0278eaea2bf457c3f74d479a8e3e6269ecd3d1b093dee5b382cf16d1490e6318c61131e26348d680ed0fca493c3f352218fee2edc5de8bd321c63d5c6ce92211d4e3e949218df2a3472d7c8d18df4a3872c9414d8b269b532c9c14c8b24a1e343c46d450f3977e2f4c8f090e3176e3d5c8798d9d17be470a856c6650d79470e6f991c29e9731d476dc6191db5351e02787eaa51f0f743e487f09e433c843f6527da4fa128c4a68e0912f225dc927809512c2384a93ec7e512c635844a6927ca0db41b43f24ccd9982360a8f8cb6723e22da2812ca5314cd48fe3f48423247d44060589100a37b1f944b1927ca33337cc9359198a4ef2f4493b4f4d9e9a1faa95ac4a32569443636887f2a56f1b1c43886bc9ceb1fdc3ce8ff29dd33ba473a8806a11f38dc84752aba10e32e48144f658fee144c77d4d658cbe198c6c04cd78542080411d91f49b77039c0748dbb1c6d3c4e2568e5ca3cf0da48f351dd8da2195491a8ed91b0140b67e888311cd1397633086f11f55347e3f285bd1ee93c763da8f1ca5bf429c3308faaa46719549195295868a201a7bac7e50db6108c83352a78caa428636a86be9d932f645ed8f3d1d914bb652e926114bd39ee1128e7aa00b1fcc7c3884d20094abe72392ae9eef43f436d86d50fe63ddc3fa52efa5de1b0a94cd2990a321fa2972c091012635fa96ec3d707b21fc43e4839107260e5c1ca92dd25ca4bb485092a71eea1fdc1b5929525be12dc2568d1f0fce397481681090216043c3f687e923ba16c47898d291e7e396c69f8cd72062082c1038d831c6e363c0188d852076359487e8d4ea05b0e541cb839307220f643f883d725ba4b9497692a71eea1f2494a92df096612d472e87f706d640b47b283390fea1fe472392ab0f3e1fb266bc339069e1fe46c1874919ad39762a987eca5bf1fc496f85530fd94b7e94a92df0fee1fc43f68e5d256e477478987951cb61c9c88687f70fe246f48128dbf20f544363fa82eb20994b7e3f590a50fdd47763cf91dca52b362c3f8929525bd3dd633083950726) (ReplayFast.packedGroup 6 0x39a280fca3724dd505e5e487f91df21c4486e8bb7282d407680e881b203d37e66fc93d6a6274c4c9eb53db965e4f6a6eac7eb13fe47446ea51d9a3b2508286dd0db1c2647144b05457931e03cc4c65437931e2634a1b91aca8ab1fdc818883d205d514e0378d82a8a3364c6d3544f9b2a4caaa26c4d11bb14f9e52e8a5f03564f9aa25c1e91fa946a685391a8a82b297452f92ed035e06ac7c651e197a247848718bbd17723be4a0a5449a3762f42a23d3af20d537c69668df09b832bf43f98b111f3a4fea9f4d3e920d550d64f587e90fd627fc8e894349e1b1fc47868dc0a88b2c64a1c544394fe4e2aa20cbd926ca2f6aa1fd1bb2441333663d8ccca87b286c9eb543ba54a2db495c8f7d244150e659693daa86f364c9954ddf9bbe44d2a18ca67286150d67c58ed09d4f429c16c8ef6a4ef2d7c6ce8b711c224a9471192b924ee3a9aa19cb4b16b550c658c8a7b26722c12a05d40b17b550be86a8b71285b399c9529196a83b2cc486793d51cce2d3c86e8b5f283950ae7688a40a8533b4470e5427964a2c9c7078645101150965838b18a8472cb4a10d3db1695507e5928297164d440e88193daa83b3dbc86b541b9b2a3d1aa0cca7b2671505e95c8bd1282b2f74a09cdf3215150463fe933f1ca55036a0687f2a81f47649ed540da01220848035197a1ba4ae48cb90d6a8170d3c1a88d82a813107c7cf54078be21e6c8e451078092024c883540583be375aa01c187276d5006872842ca7ff16c43f650eb9b02441623c91049eb73d6c6ea90eb27fb3e7457d53fba16243aa9fccceb1c7e11dc75c525f8d4a497a951d2a30fcd4b5e3fe879f25ad4fde71b8eb6a7eb1ff414f939c9e9f1fb43d58f4ea7e729748428a5ea7e3380480553efa51a060c83153eda19e399a9f5c49f09263a0c3f353e99a1a39126d2c46d0f5636928eccb110fe62bf47ce91d8a2f711b48bd53e7a10a360a9abc64f26ad440e5888b071632440a7f3c6f51fcd4f968e083bf1fb93f2e4368fcaa7c71bc436453e1823e402a8f7c3b923dd4f7e3a1874710114f7624e841920d531c64c6924318e2360a7d2cfa51d4d48ee36a864b21e536de3fe83a7077242326e9c3a70756201a879c4930de21b1274ec64b0de23a729dfd3bf21e54ef69de93bf1ba548869df9220a32b4efc8ca51e1a77e47829dad3b51b6e48ea86bd3bf21ad43ae9de90eaa33f36dc9da919ea19b4ef48664eb5a77a3ad27afcdb71ebd3d6e6db93b51eb542be6db93b5215d42de6db90b6a4df36dc9da926e9c0736dc9da8e029c1736dc7054e099b6e3822768d3b51da143069da90c0a17f4ed485f8a35149136769df8d9c9d4f4efc75353dba77a2cfa9ecd3b514654f5e9da8a30a7ab4ef45a0517b8dc645ea9e9c7fd2112211c7e953d180ea3f5a9e7c10b20a537569da93bd1b6e2c446ea50a9a77e3b0485453cda6ca364490d53cb8a1e4c129e4d3b51b6e42dc7688f551c0542e685c9338a78f1ff43ce92d698f3323c63c8ccca78b48cc3f953c38be24e4a819c7f306f240ca9e0c7fd0caa336a9dfd3bf0ff2304c3dc8c14a77f304c97d8c14a77b2ce43328b3aa77729647c44e7d88ce39f469c53b99c0206e4832512b875e1ff4790912b113e3f6a69cce4510ca38f269fcd3f1a7142160d787ee9cfb3f8473e9084a76f042c88c505b8fea192c36a905aa76b289c9468a28a4c7292c52b9262a7671ff41eb829f24fd4ec695c8bd09b631fdc1058db0a16b42d46cb53afa15600ec3f453ad893a1b6c30c86c0a757082c8045157847a3c0c8ab87f2a75346b49d3ca5d0356297a9d2c1e3039e02541ec81caa7474a3444187f107c6491a9d0c697112a1a5298ed359202940663fd83d7203135866c08d6520f546f67818ec49c2736dc70991bc9b6f252c4a68db71ac21f9a9aeca4114a64d72946d28d263a1fc29cfd26d16393cce3fa86e308da3cca9cec3af24fe211c844539b8cca49fa9ccca730b3a29c29cbc54f0aa23602709ce131c12493c4bc53958ff60f648bf53938fea1b446a753918d6a3c927c3c375202941c6943915b1f813a86750888b20e131c66388c791f0d4e3e3fb8d83041239629c6c49d22ad4c5699c8a6714f5328e6518d82a70b4e147f24e1f8daa387a710c10b20a9322e83e8c8b2095387e2368686a6734ce470f4dd3a672430c52c8dd314d6431c53f90cb1c423ad493690cf163a399c59890dd16824c5486b4d97a672365a9c5d3391c41431699c90c4a7134ce46e94f5ba6723d6a6ead3391ba94e1e3fa879f1df94e164408fdca707124c36d86c8a703396c7e685590fd94b463f6846d25a14dfe3f881e11cd14df61d483ad262d4dee1d6906ea6f31fc41ec9246a6ef1fec9bac36d202d4dce094832ea6e34b346e7536f8fe64d641b691f926db108c3f4536b8fca1b8c211906aa6d309247635225963e4892729c7fd0caa394a9b3c7fd0f8e19847f253659b46476c6c15363a4c21fb2923c7f1248e20c48f253619422152c509535fa3721fb29aeca69146e38729add35906d63f7a69ecd0f1a7a3fe29acc37723f61fca9a9c6f126a547a69068e5c9b4f2c945938da723d14d5e3cd8cd4a6ab3d642ad91e2a6a748346c086190d8941fe83f88671ff14a6694c87eca6a31fb423285591fc1458687e86d122c14d3e6ca8d849aa71fdc71f8d85243617bc6a99074a69b)) (q (ReplayFast.packedGroup 6 0x3a3ca5a90ff299a44ea6fbcdf71bd1492636894ed0f921ff432784ad0de24924981861729861fb278ec7fd0c9e3c72851ccbf1966387aa73d3e52575370e3f986191b85387e3fc8129204d4f8696e8fb2a9db53b4124823d0fe61b44781864b1dee1bc43f3804f214e1fb4a7487ef03d24a8c7cb8fad1f654d6e3fb8edb202e1fcc9ac932fa65e4d6aa76c7ed22ce3b143e483d707b253b4297852d202e4d649f0884f04a61fdc96987ab0a2e3f7c77d889b0ff21fbc8558e1f0fcd53b6a7690f729cd387e02794a983d2395a855c4ad21d635446d553e18c961f243f687f329d253ac3f3804f29561fbc0f48fad1e8638dc9f084b31f5615447cc53e18fce14b48a794b51b1a4f827ccd18f22b239947cc53e1a5ca4f42a58ccab1cf63952a73d4e31d8a1f241eb864b0fe653ac3f3804f0fda53a436894ed07960f448b387ef03d2539c946854f0aa23b6ca5a90590d7e4b6c97c940529620ee40d493e0a9cf1f241eb864b0fe653ac3f381e92956013c3f694e907b216c470290630966539c28594b527a1539e3f685b107b21f2470283d70c961fcca7587e703d2013ca749167202e0db4a738ff5272642ac152820305623eb481b909f1afd539e35287f30da21fb42d890630966381c288850b29cd381e8488ff91a1e381aa76c7f722ce3b14a7694a90ec2405aa54c7ed0fee145c3d5864b07960f442d88fdf1df6226c3fc922f1ff252a46878ff51c7e42ac70f87e50fde3e041a2921b279a11ac8c68047052205e481090a30da203e407d9236a9db1fb43fb87ab1d8a0f5c32587c922ce1fcc3ae93330ff2485480b814b29d61f9c02787ef03d204a40b154eb8de212b47d552158fda1fcc3fb87ab0eba4ccc28b8fdf0c961b448c685b11fea34f420d921529ca185c9cb54e98fca11b473854e79db63442875ce3321d5539668787ed0f5634a490d8f810fdd538e9ac9016a9c3326c6529034a36b46d43f954df9b5e373aa6ec5b10fd9536ea5c94d99eaa50f2a02c7e7009e0a6c14c9404a9af2f946f954d5824240a2a69c1731cfd3b9e7738f22a9a31fdc289873f2001533e3f98edb22f1533673d827ea99711e434954c98fe6224432b8db31db6370a728ce511b01377e39c873b1bbd531e966804f1f9151fe3d5947ea98b1fbc1df81291ea54dce1df9372a4cb1fbc1df9264a98716c49cb9062a9832c4458e54bf8da23b6c36254bd84ba2beaa5dc37506c152e670b8f4927ad52de7238caaa7a31f9c7a193d0a96b1b4476d8ea6a9631f9ca5893d0a7ef1f9ca5893f6a96739ec34954b1996632ec1444f098fce038c78450038ec2400aa56d4ad0ff152be6598cbb050152b60908337205152ae6598cbb268152a63fb8cef19e6144c69e8fdea25301348944df786fa37dc1bf54a78aa616c4a5154a59fb6227c7ec4fa98fce038c7d454a3a0c621cc7f14e05837e3812a50c5b3293f127c831549d94ce4e2aa3cc7e5093651e2a4dc41f20cd3cce4478f32a9332cc49ea549787b219543fe4ff79fee3fc2711cda71b223c1aa1dcbb727b22d7c8698e67287551165888f9d288936766ce8e22a92b38dc75d54939cca4a8aa48c7c7255e12cc361548f8f8e1ed474086bf0e121c1c8f1548da51a154c8455487a90e1fb26a7ca4b233d497e235925ea39347246888d4e9e83025c7a0548ba5fe2c72a44cb6f1be95146a288f06a77b28fc9de53578da21f1c9ab509f8312427aa43c46d0b6634da9bdc1d526f54636352918ca90b44f489d8d809f633ec47a0545b88d2516aa41d35906ea3d12a30ce6728c15206287931ea8ff360489e850f1df551f625a84b323c644f42f48caaa8f714248094e079a7638fa70cce191c0d4cae4c7932b131951e63f286e3083244ba6d2c7ed0a9e16cc6d254779c123e2aa3ac47709cd51ce59893d8a8e32d5c8765245a48a1fc2a37c98f22b626329abd35726aa185c2fd8e14a19b2bec9df506188c63d2a9dfcf5d27b62c4485850f1a1e23acc9df4e39831238e29c9c6d1272621ac8304e0d80ea4a8a71cc7ef03d238e2a1dcb4b2875504e8dd922117a23a4c5ee90e328254c8662a8c5726414c4630b8ce9262143168628e0ca7134e2470650c7a18a431a708d389218d36766ce8e109c33367470c53d5a7aa4332a36d3d516a14f669ea8b4e9b7336e49ec50bda17a4f629c5ca8127154f5e50e93d6a68b19849a24f1f9e3e1ff28abc49d22ad44869469120a80f501c3fa53dda7ba1f929f5d2f927d54e960c193a4a73b4e743fe52d3a14e1bc49698282a6df0dac9b75369a6d21fea820c49f20821f9296fc2f925bd423e630908e9c2b338c70a546ba5ee07628bdd17b0fe934e669c87e4a71b18649c653b9a5ea4ee2750cea10ff14bc697887e69bdf4b346f74de5a53237926cbd2cd0fc610c26f6d2cd1bd9407e80f8d96a80b1f9c9439405100d4ace3f380e52565513e4c7898d289e46b29efd3df17b551a610d905ca7a338dc6eb5463a8c63df2937d26f1b2d50ee5b88b5b2875502ea058bd8a28b1f9c8a293d0a8cf3d4c641900aa8cb292c9ae546396da4ce65ab8b5aa77f46ec9df519fa33e4ce2897d12f0fc93c7e1d78e2b27a5439e87385cc9f971f9c78d8fcb1e3d5186952945f97921fe43fb8bb71df2465aa2ece3f1d51516e3529060a8b33b4470d53f999de4fe270fc7ab1c3d50863f881e30306) (ReplayFast.packedGroup 6 0x1fe489e8f891df53d3e3fb93cd0fda16c47a78465229e17a429794f10fce013c3d58517202e4d6477d913d19ba1fe29e6d3cd1e6a53c43f3804f0fee1fb428b85b11fba4854946854f0aa21fbc0f493331d8a0f5c9178ff51ff2532489e84b5248233ec9868dab0fca4a8ca698075231953263f781e9009e1fe47c08e5524ca04a4a62821f1906329ca64521b990637a28c6ce2525a5534e08f94d2a993360c0bc8162a6671fdc3d585170fe617c499986d11db63f7ca648f812306463490d52158fee1fb43d585170b6234a490a922f1a1e48cc6c285ef1fbe226ca7252158fda16c43fb94f10fce013c7ee87f30be253cc7f1921524bb380480b814b1c993cd679a9359202d4f369ac90169e6b192c3fb87ed0f56145c2d88fdd1df63cd489f85f10bd21fcc9e6925d0a9e4e5c8f1922f0fda3fd47fc8d3d19f635b4929846b1b561afc79886ef0dd61b4c96b525d8fee1fb43d585171df617c43f9913f1e6a16c4694922f1a794b5e2bb8808a79b0f5c76254f18fee1fb43d585170b623f74a789351279a4b5c297852d229e497484b52d78fda3f749e694f10fee16c4950864f1d721fe484b92d70e0a4c6c3f7812919b64bec3d5851726a243fc2a9846b27ee405c91a93590fe648bc687923322e2354c81453cd8fda16c43fb87ab0a2e53c49a893cd0a5e14b47c4921ea79b1fb4a788fdd294e0f647624f89a6b2405aa78cfdd29e2533457e8a3721823a744b18e13217642f452190c329da1f94256864b0de21b0c8b089e9297228fc52c8f89218e43f492a86d30d961fcc7ce8dab0fda44145bc8f9b16ae30143fe87f70f56145c2d88bb7279a3be49fc935b1c6a2f94a79913d14e23ef467d94430b8a171c5888ff524da432c3ab94c110123d9c59887b327aa4fb47674e35a9e2192c3fe84ad1fba1bc43618dab29da3a743f29161299a43f492a87ed0fe64f349fc8afd146e43044b18e13217642f452190c313d252e451f8a591f12431c36986cb1f3a2de47cd8b57180a16c43fb8be529e629c47de8e351622510c2e285c72832432c9368ea3160a4b649129445168a4d729adc7f70a5a4d6c8a753cd8fde1fb43259105095a16c47ee87f91caa3e0410f93cd1aa2453c9f794f31f7a380493294c5194e449a9e6c7ed0c9644143fb87ab0a2e4f3480b914f26b237429e6c7ef1f021fb43fb85170b624f349ac9016a9e70f6476253cd8fee4f3479a54f18ffa0f5c7624f498e9a480a93bceb5219d4d6e2f4935aa6bb3ad4a1d530da14e0be46d54ecf94e252e47cd8b571d9e4c34396935d1792506486e8b051eae511493b4e35a9721fdc3f6935d0a2e1eac8ea93611c6a361296cc6790cee4b629aeca4b26ba3d2476854ef823e360a91bc3bb250d37a688b8162a27748246bf54cd8c9653aa93dd1d526c236127cac04f1f2952fe32586f1297d3f767ee864b24f608f488687f3214e1bc43f3804f0fda53a43f781e9254601dc7d68fb2a4f71f247624f6583d23eb2886cf03047a443477b4d118fe617c43cd8ff71a22106c87f8f64a307460c3f94fdd84921f24762532da3f24cb2773c6a31dcd36861de8da09ac339ec98c54b18bca52c483d52338fda14447fc8d3b21214f3668793cca49349046c054eda9da1ff492482490caa3c0c11e87f30da23bdc85387c721261f9c91984b3096a4bd463a87e522ce35843f685530f3e3ae43fc87ef252204a40f492b31e123c3c8144d618ffa19543fb8f2d0f3643fc6b0868f1fb939b63ae85171cd9394e3fe85530f8e394a999c7f70eba4cca75cc7fd0aa645de3cf94a49bbf3f046908dde9f8b3f1c4398fc49e5b1fdc3ae850d0e0a39b2924d4ed0ffa193c76287c924921f9c0278e1f19b61fb270fcedd21d707a43f74cdda9521fba924d4ed0ffa49242a987eca4934924296852f29da337487594ed0f8e1ff2875d0f721d61fda66eccdd29da1fcc924852d0a5e405c87587f706161fbc3fe864f1c3e1ed4a528f2d0e0e391c98d847922ee19cc75c4e1f8ffa193c3fc81291c3e40a473d92fb1d9e3f6c33984ad22ee4c0a894c7f9025240a2875c7fd0c9e1e6c7ec870321d61fb266ed4ed0f8e1ff2924d24921ee33726fbcd7f009a395a66eccdd0fde37dca768cdd225249ea6fbc7e703d2013ca7687f71e3a395c3fc4ccf82e6360a93dc7fd0fca16e474e93f70aa61fb29fbd1a129453376a7687c70ff944a6a7687fd0c9e44a43da8cdd19b61fb2986d1d526c24c3266ec7c70ff944a63f791290fce07a40278e570ff144a69249129109e405a894d1290de253b43fe87c7095a36ac924864f0fee1fb42d8910525ae43fc80b8cfb250544a692487ef225233749fb8253202d3376a7687fd19ba1fb4a53927b1d893376a7687c70ff94fde3f381e9009e1fe4094809705f24a8c9fb828900ee32bc6bf8163194a3274814819321493a3e1a2833f100d4c0e25686f126053b9e34f8e3f08423b9a981cedb2605492676287c929da1ff432792490f6a336c3f65249a4923b143e487ef29da1ff43fc81290fda154c3cf929120520c2c80b4cdb8ffa154c66d50a382de201a93bd46d24ed492676287c90fe61fbca7687fd0c9e459c3fb875d0da2370c92487e7009e07a4851855b1d1d428e3f987f70eba3c743fc812921461ff43cd864f1fb64a4484d9029202e058c6578cdd199e052c6fb4e8f8aba))) (q (q (ReplayFast.packedGroup 6 0x3ecc8fa87f10aa61fe466a93750fed33563ce8cd4a0ef0f643f887ed0aa641dc3fa8d8d072a0e441c983d707960f449479167195e32c40ff820104061fcc3fb879d207a1fb483b87f504061fdc10087f303fe32c465783d91b1a0e4c1eb928f055e3baa81ed03d18c24cf424f92f9095a4d5c3f287e71c6e41b415382e719aa1fe488787ef24663a3a99ece5d0fce4b7c99e87eaa07b080c3fb879d04021fcc0ff8cb1195e459c3f885531b1a40f41008cb1195e1fc482087eb0fe6524472e87e6a07b492c81e879d096a4d149a687ef19ee360a81ed03d25be33549a692bd1b0540f63f386f11f561b043c1866d0c323604287936526094e1e84781a5035a201aa48d2df267933563308cd4a6cb47ec80b5041854e080c3fb879d195e459c6c684b526ae41049b29345221d3bae3f88eeb1cb61e743f885530cc233549a694910fca01bc6c18045270e40f48f14eeb8fce12b472e503da07a37fa9c3d2df04fd52463f8849f25be4cf43f54cf7a2e61faa83bd07719ee32c491753578fee12d48f184b321fe143c83c4cf78fe641dc67b83d70caa0f643f8928f1b1a41dc8b393570fee080c32a86d126aa52443f687b50da21954797948f270e1c2435c8eeaa9233eac25a94910f3e1fb267bccaf0fd639543f75233834a423a83bc24720ee0f5c32a83d90fe248bc3f993570fee52343f54eeb88ca477283bc395252a1fe29e2cf0304824f1269fcd291a7e36129e6d3cd0ff9358e3f5804f1ec9351e6a390649aab35546b190769a471f9403782e701ea410a703c7e500de492a958c7f52562413a7ccc7f519224ac47cc54dba1761fac4ff8a0729b5513663f8c85209d39163f2846d0daa39127cccc911912413a6e9c1730fd547be6c0920d229952367c493750fd13c2e1ec8f0aa5173e243f553cf824a4f3aa3ece132176281ca1e9464a1232f74854cdf321514e4e211875d0a813d061718f409dcf15447e653098fd63dc49559116a35f143c8d754b1a8ca4e2aa79ca4b24dd4f7e9ef8bd8a8971f9c03b944aa03b40743f44d9f8412445aa76c7e712f2485c85b50a99d8242a47d287c91c31333e23a8fcca2931fd432b9148a3bf284450987eb23be333a9f1cc95193a40d29b3c7fd0f6a4d9a8c7d0a71f5545ce0b480471da536863f881e3238e39a2a09cbcb28261fe27eec36d06c13e267c48249047a1fcc3f694e91fba192ca75910d0fce429c02787ef03d24a8c7cb8f651f6549763fc87e7009e04a475b92b303d23e041df92ab01c649746c153cd877e39827c4cf890ffa1fb47ee93cd0c9e3ae29e6d3cd1b4245cc3fc8f890ffa1fb42a985b1279a3f748ba918f279a1fe47c487ed1fba1ff48b9864f19b64bec2a985b10fde44b409493431cae0884023804d220a3dcc8e38edf2605463e3f3804f259e4b7c9518e650c9e336c8c792fb295a4f8c04a80971dbe47726d0cdcd0fe54f8e3f387f92536375c0728e371b7f3c3c10f902aa94f453ca5350698fca1b8c2119068a2e71fb47c487fd1fba193c66d84ad0fce013c70f4e298ffa1e6c71453839db64e0a9b5c46326d538a687f8fd89f134f347ee8f891c521f943f6854f22e61fb471487e5279a0f5c24f91750fe60dac1b051738daa127c8b98417272e36fc8504e29a79a38a49e68f89251a4f8c3f3804f0fda154c3f781e91b4215442a785b11fba53b4a718d9f29e6196476d86d10d7e1b1c97a8597096a478c85386ef1e121794a58930920c235346c9811f24ba37a47c08ee7290a4e4c1d79090a9e71fbc3f381e90aa2153c02794f31db6192c368947d0fde1f9c94683d7012e0be47a0928b291a0b948f7547d8d7e1b1c97a90a71d6e418407380e9023e49740b18f8102e23274a3e8dd29c5337343f94da18fce0f5c04b82f925160d846db8eb706d236849434dd39ba640ba830c7e71bae53c471b4db39a6a3612849c6d11db6424a9f1cf89279a3f749f18dcd0fe553ce3f783d1077a52329f1c6d1095a1fb42a785511db6192c9f14f89a79a3f747c487e50b72127ca79852f0a5a3b1c87b8db307ae41843f954f3a9e6418a984c04f29e13e267c487f3279a0dac80b4f898fda16c47c493090fce013c7ee8e2925ea02549648f989c5338a498487e7009e53c487593d0a12349748178c9d192a058a714c6d10fda16c47c493090fce013c9e68fdd214e192c71486c70966185c76d94f326ea453c2858fe321223804a71944d1ff2343c70387ef1cca348ca698eea9c0f192c703869b1c9e1fbc73d8e549943328482a4f99a0c614b46d98f98a9e353c496d525d994a326c0b14f8987ae3b1aa26d1cf1c9947be3f38eb723de0ef49435309a79a3f749848ec707b21fb42d892c9294614b487b8db3289a1fca984c3d71d8d53c665a827e9f331b448ac86bf1f56380476d90a71f32038c771544d8da212b484991591f56513476d50618fca4184738549f8b72527a8aece7b04fd537e70094dea1e343b48784e53812640da9e6c7f70fda16c428b87ab279a1ff49a88e530e06453c8ae9359202d45763fb87ed279a1ff42a9915d0fca16c4950846b0f56145c9a894f10fce013c7ee930921fe3b147028f891c0249746878ff52466361467d8cf71b2a4c349e84f89896a16b27a7c75d0fe54c269848fd8a79b53c43f3804f0fee1fb43d58517279a14bc7a78551272e1fbc2f481e91cae) (ReplayFast.packedGroup 6 0x127c96785b10aa6499c3ca879d0fee3ddc74b86bf214e3c0c027901704fe0c5496953b98fe2127c7dc84611e9533363f587f10fda16c42a9804f199a4b949dc8f78999b3db43f74d279b9a1fda7b6c1e91e113d3e8b3820504123d3c98252619c021fb48c38e651ea54fc63f887ed0b62154c256915909b21b0c7d590fd0fe63e0c88ec7ed26b20dac98287f722ce3d4472d907c9bf70f643f883d70fce1fac94787ef27c637ec09487f90cc244749f8836b29d61fca9f8c7f10fda154c66a87f6a23b12b43788f829bf752bc3f483d90fe21fb43f3928f095a154c8ac8e0107260e5c7a9900b19064b746f281171bf652bc3f483d90fe21fb42d887e7251e12b42a991591c020e5c1c98f532016320c73285c7223a373c7b892cd18da32b46c18d9527e2334c0bd854d0a86152c9308d851e7e42047b68d270dda3f1a9f8c3d90fe212b433086f11f054f8ea5787e907b21fc43f6855307260e5c9478c95193e4f8c3f384ad27e245627ebc7f704164d2a7eac04f0fe23f549518fd725f21f942dc86db1eea3e3c07690769d034c149ac9016992f396c64b87ec9d3f1fdc1b5929ea5174a2c3f84f19a95e1fa41ec87f11f121faa81ed4af0fd240f478c839507b21fc474f8e810fd94d0699e87ec9e33080c78c9340a07b40f466682030fee1e743f64ccda07a1dec6c694af0fd20f643f8928f199a315c62c8fb3072a41748cd903d0ef61dcc6c68661295e1fa41c88393072e0f643f883d7251e38043f58f270b1e160480b92d31f561b0c34990fd1cca41f46458c989e4f38043f8949f0fca4bac79387f1293e1f943f58e0105d61fcc78987e7009e3c5c8318e0523c6404c6d787ef201639fc7848f389e4f1fc4a4f87e525d61fac6458f6120c6528c3f691e30fce3c9c0278daf0fde402c79c8e7e999b4564259914f1fc616c43f652d38fd6429c37892d30fce09dc7718c8b289a095c6a392a30fe603b47ba4f399e72327c66692d30d253c5e2d887ec9933315c62c87f31c76396c8af8f5319323c5c99b9108a07b52bc3f493410cc20e541ec87f1251e40f43ca87b5252a1fe274fcc5918ae3ecc8fa8e9ea07b154c3f65341a2ce080c1008efb1e9f3d3c3fb54afa95e1fb2770cc751e064dd29aac78726a931ee63d8ee0a95752ac9758cc1196e4d0283bd0651c023b8a822c51726094f86037906ca95f52bc3f552bf8cc24afa855d0ab1d0152bea5793e1208a0f643f8855320ee0e4c1cb83d7251e198481e8c6f0ff2404494783d707b20f441e5839720ee41149f094af0726198481e8c6f0ff2459c3f8855319661fc42568f13260e1fcc781922e99671f9c6598d8b25ba4f3c092914b0fee40a494c879d281a0bd483c93490f2950363f3804f281932ce3f38eeb227540463fa879f221a404484d87ef196604a474787ef009e07a47a9921b24cd3a3e3f38f13245e1fca808d0110f2a1c149a45011a6ea1fda9a4d1610e064d243f950798efe41e43f79011034a3a3a637c66122ce1fc42a98cd50fee0db46378661095a3e0a637c7e718de154c66a87f706da362c7a686611f563bbc25a84b3296e478a7a6c7f3047a48ba637d2e518de08f49174c6f8fe63bbc77b90fd0da21fd41048c6f1e9a44ea637d2e5009e31ba7a6c06d2642034483654afa7c2411483b90a70de21f9c02794af1e9a4a3c1ec87f10aa6497466a87f728061fba7a6d2e518dd44ee7d9913a98df1f9c9e881e90fdd497685386f10fce013c9f0907724ba4b94a0692dca4bb49743f7540d8fde07a4706548f82ca523a9f0c3d907ae4a3c3f286612079458611e922ea07b40f436d87f3047a48ba81ec7f1093e3e3c9ba922f0fee1fcc81e8f130fcd41161ec87f107ae4a3c8229161208a4f84a0651618fea1b548b087e4a7c343f41ca8391047a1fcc36d86d10fca41f4645806d27c1503682290fd07b21fc42a9839507224a3ca0683d70cc243f483b839507220f643f8928f22c231bc83e8c8b29d601b496e913b0fcd50363f286d50b661b6c6458eab0fe6503470083751c4a3d346618cd50ff1458632a916127224432822c6612089523e08f8f70a08b0f5c94790450d86523c37887e6a91f4a3ca4783d9207b1fc42a987eb009e33543fc94a90fdd523e94790451f1e4dd43fb5045a0ee0e441ec87f1093e12b43f287e7208a4824a478d7f207a0f643f8849f0fca12b43f39045241241dca478d7f25ba36446c591e3096612d42a9928f21fe4d5c8d290170bd21e741b6837526b21fcc73a92131db638546ac8e2ea34b0f643f883d70fea31bc76d8e150d1e3bda81ec7f706da3882717d1831b09523e82283d90fe212b43f3849f0fca12cc97c84b50aa60e541c98397291e1e747758e2f207a1fd48d28e5b1dfa43ec2f487f323c60dd42878dff1efe420c2c18e25235636bc7cb548f8fee41149ba4f97a02206ac3f7504587b21fc41eb84ad0fce127c3f292f9072a0e441cb928f1e060d4c11e8ef71d4e1fcc82283d90fe20f5c781824b095a1f9c83b8f971afe4b7403a87eea08b411425984b50aa6362c8f18e211c2a1a3c9ab50459f664c8482291a50fea396c3cf948f21f61fe472c91cb18d5388671087f69f2f3bdc7cb87eea6af1e7487f8794a67b154c2d88f509dd738bc990503d9c5e411272cc7f706da3962658cc8b198541de1ca83d9251e1fb483b8c5918ae)) (q (ReplayFast.packedGroup 6 0x37ec33094af0fd20e541c883d90fe20f5c1e583d1251e3ecc66c94950aa61fb2a4ac7ed251e0f5c1ec94af0fd21984a0287f31dd61fdc7408dfb072a0e44967850b009e1fc47c48f43209e0824a4a804f1e8641dc6c18ee301aa47faa4acfd525be127c97c94950fc941de03a87eea09f1fc4827907d20ee43f475392c125bd33663f88f891f661fdc94c8d7f1b1a080c82a902f209e41f4789836319b243f4665880726aa1fb40ef850b20ee478c96f53d1a5ca35fc02493d09d030f64a5787e9280a1fcc3f88e5b1ce201bc96e806d1f663a04a0283d9295e1fa43f887f31cb639c494786610fda154c03792dd00da3ecc99e87f7259237ec285839507220e4c96f92f90966478ca5a8d8d1afe1fac3f6855300de4a648ff94ab1b0652b495792bf29c23bd2740c7eb009e3b8c0f487eea80b37ec94c94af0fd20e446d885170fd937ee33094af0fd20e441ec87f107ae4a3c6fd92d50fce501472d8f611d021fcc9508db09d0353ac3f8540587b21fc41eb92d50fce12b433094af0fd24a3ca0287e50b723a04a0287e51bf64b543f394af0fd20f643f8928f07ae19841ca8391223a154c3f6511d8fe21fac7c48db10b7212b48ac911d0de23a5a740c7f30db63eac7ba8f59099a4562a02d2d50fce1faca5787e907b21fc47c48395072250143f982eb047a43dc83e91671d021fb2a02c3d90fe24a3c1eb866129d54b563f592d50fca50141ec87f1295e1fa47b087ed0aa6325c94783d70cc238c43f98eeb197a01bc96e806d1bf60e541c88393009e3ecc7a7901329c6319c70090eb1dc64be496f50eb809e38047a193d11c9a360c96f81790b1e3fe2633c06d1f661fc43f68e5b267a1fdc2a9806f22b212cc8f190171db636346bf8c671b065384a568ef519555016a02835307ae0f643f890eb09664be494794af0fd2198471887f30fda154c77583911bf64b543f294dd250a1fdc3f5839507260f2c1e88f89009e3d3c80991e31db649e413f93d125b639ec0ef907b22ce4b0c8178cd919a149e693c907d22ce0c2c962907aa0271fc4296901329be42caa02c3d9295e1fa43f887ed0aa653743f5804f280a14b480994df216550163f58e310fe60e44a0290eb0d6e0f643f894af0fd237ec942905522ce12cc94787ed0aa64b2433091e320f639ec95f8e550fdd50161ec87f1072252bc3f48dfb25aa1f94a6e928520aa459c1eb90eb251e198471887f30fda154c77587eb07960f4402794050a5a404ca6f90b2a80b12cc97c87f323c63b6c83d8ea7236a39ec14094051b9217ec3fc50eba51e1fb41eb83d9295e1fa43f88553072237ec96a87e529ba4a143fb87eb1c621fcc330839507960f447c490eb0412080c7448661251e0f5c1ec94af0fd20d4c7d590a70fe2154c3f592cf1dd63f540278ee300ea1fba744ce890d7e3c0c80b4e898cc24a3c1eb8fab214e52bc3f487eb259e0f6477583950722492c7ea804f190a4f4496e92e4a0ef1fac7ea804f190a3b8a875cfab214e1fdc82a902f25d60d4c1b18cd9250e43aca26804f20ed40d681a8e891c994b0e8b392c325d54a161ec87f10fd6198494787ed009e4b3c76e9284a1d7351c7d54eeb8fe212b47d584d922b1319e633803d06a6394a718d4af0fd20e5c1ec87f11c621dcc3c08cbd1dd61fac8759266997b396c7b08fe09dd70e5c96a87e51c623bac3c0877305d652bc3f4839507220f643f883d1251e1fb42d88f3f210a4b743f78e3b035606c40d38cbd26a2332415f8f4b1b1a41748a78cb71952418a7a5c7e505d64b946bf8f4b18f23bfa664c7e5040208149728d831c6e33227a5ce3b0fca0bac9728d7f1dfe00b40748e371e2a08141394e31872237ec6d8866107b21fc494787ed250b154c9424cbd8fca0bac83e8201197932a66548d82a5ab0f643f892d50aa61fb296ac3d90fe20f5c24f928f295e1fa47dc85b91bf619841ca8391072e4a2c75587eb1c024b5471887f31e963eac85384d91faa39948c387eca5ab0f5c1ec94af0fd21fc42dc8eab1c024a3c9458dfb0cc20e541c892d50db61fcc88e8db09c6336c47188e5b1ea138c67cc92b10fda32143ce8e310f29447636d87f30dbe1b3c87e87ed223a3d447b58e5b0f2a3cfc7bb907d1aee35bc6a0916710121d5c77d4dfb8cc252bc3f483d90fe20f5c94787ed0aa616c46fd8f79207a1f947558e0125aa4fc41eb928f07b21fc43308dfb1ef240f43f294af0fd21fb42d885531d56380496a90fd1e320e541c8911d047a405a9f8c6db0fe54b563f5849f1d2e1afc8538f0325a940f67bc92dd251e0f5c1ec839307220e54a5787e90cc240f478c8dfb27e24f8c3f887ed0b62154c9728f4f1b06379424f8eab0fd6380402192ef27a243f436d90a70fe644747c14de587b252bc3f4928f072e0e4c1c88395207a3c646fd8f7927c61fb43f885531e9e360c71b92dd25ca379474881db079643e499080770fdd43e63f58d7f0092319c87c927528d53d3e7a792eb196e33148158cd520620d4ca554cbda13e413483e8d7f197a360c63392f29ef34a3c1eb83d907220e54a5787e90cc240f478c8dfb27e21fc43f685b10aa63de48428c911912420495887f3277233343f24f79a95e1fa41ec87f10fda19841ca8391072e0f5c9478f79251e0f64a578ccd0fd13de63f28f791cb639c499e87f321ee1fda7bcc7eb0fe2) (ReplayFast.packedGroup 6 0x3efe7df87f0a13f0a8c84f5161a2c21fea7e2cfc50fcd528ea5187f0a413092c90451058ca24412988cce3262137166e28b669f6b3ed43fe4c7587ae1fea96acc5f18b6477a630cc6518c2477a740c7f10aa616cca514fb99f7e52d67008f529aa319b48c34c87990e445a81cc1e9207244b2667c45b199d3b5e284931e9b970dac6e54cc186d6405a804cdf516da2dbc7cd8b4721d94b4e37e8fb4a987530c3f852619b263eea7bbd135200147068e09291113a3f92651cf7118da328aa52d4a50ff938ee7818ec4a5b71fc4813d14f298540ae3fc902b1086409a6e9c2cb262d439e84c90e71bd931fe6448c7f201932166488c85201937165b48f7b1b893b464b187e512ee1f9c76893b51422284c8ea8dd3289d4a2e3f38f1b1b0a11dc7e352f3a59a373a98cc24926314f160238e4ca53f1fa4285923e9cf31f9c17c804f2535464e3fb91931cf13f761ef82491fb94c9e9929327204d4c8e0ff9322a93f21947f65335a66a4b346e752cfa59e1fe2a77ced31ee2011ca774c6d9ee231b46e74fbf9f7a21fc7df52dd9b5e373a7ccc7f10f8e154c96494c2a13f01b484f52a19cb64a828afcd7f009a058a9d5c7f306d64eaa65ec7c90fe14b3e10f8e54a5632d8486a8e6721ba3d5c6ce8fa51be63a7e5ee8bd125724a94855d33916e53bce3b08ef2a5d33c843ce93d2a80b3ecc76253b98d521abc404535399c6337c67093529957179c65551818fca1b6c8c054afa95e1fa41ec928f0fe20f5c9dc87e7095a0e5c3f6855322b21fac700940524ca1fe42a98f1319aa1fcc87b87f6a80b52bc3f483d9251e1fc41eb93b90fce12b43f6855322b23804a0287ef0cc20e441c993070de23c4c78186c30fe643f497490ab19aa3a7c3fa52e98fd61fe40948e571f024aac7b88ca725d142ae3f88f890fd55016a5787e907b24a3c3f883d727721f9c256839507220e5c3f685530b624b248ac8edf0fd63804a028c9119063224a6287f90de23c4c3da87f321564ac2a02c55324ca1fe466a8f130fee43dc3f94d119f362d1a9dcd3b90fd536fe3fc8dbf1b05501ea3e9418a77352bc3f483d90fe24ee47c487f4a7871fd43f986d10fee1e6c3ae93c3280e34429dcd4af0fd20e541c883d90fe24ee43f994050eee1e1496784b5093e12cc3f290ff05d632f43fb820b1f1241f2967d3b90fe650143c28777295e1fa41ca839107b21fc496782eb197a457c7cc92dd27721fcc96782eb220e52bc3f4839507220f643f8949f1b1235fc1008f8920f9527e7cc92dd27721fcc96782eb280a0e541c8839307ae4a3ca4f929f27721fcca028785295e1fa41ec928f25921fb294fce4721fe1fe43fb8fd704160dac94f907d271e4f1401892f2a2bf3e248264cbd9cb63d8465e9299254236c27ccd2cf00de4ee43f994af0fd20f643f88f89072a0e441c9839725623e64642915ea59f52bc3f4928f259e4ee43f994050f0a19841ca839107b21fc41eb87e50b724a2ca4f92db27721fcc3f2949f251e0f64a5787e9280a1e148ac866107260e5c87e8e3b04161fdc37e87f91eee04949304f77a7721fcca0287e507ae43f471d820b0fee1bf43fc8201251e0f641c88395295e1fa43308f771afe0124a5487eea5b73a5c75f90a71e064b6c027827f202e094c9694e3ba7721fcca4f928f07ae0f641c88395295e1fa433094050f0a4a2c7bb92cf07260e5c83e8c8b2096396c96e8fcd1c76399494f87f70dfa53143fc529f8fe60dac94f90091b961bf466094d4a93f4a3c1eb83d907220e54a5787e90cc250143c2928b1eee1fc4a4f852f21fe3b5c3fb8d5104160dac35f901721fa38ec64592dc9eef1fc43c2949f0a5e16e43bb8d8921fe3b5c3fb8db11aa24a6435f8f771cb63f829dcc661295e1fa41ec83d7251e4ee46c494b51f724ee41ca806d213e1fba7dcc7e51f723e4aa5ac3d90fe24ee41ca849f0fca01b484f87eea7734ee46b187eea77352bc3f483d90fe23e2433094af0fd20f643f883d7251e4ee494783d707b20e441ca94af0cc252d474092d50eee1e143bf8c750fee1fa47758fb3009e52ac9678fd51dc651349e853b98fca39c49dc87eca89b080ca264c758fe21fa465e8eeb0eba1c1438186fd23c61fe49678c751f665244a55822127a131d63f492cf1dd61fc43f28e710b723e4c36d8c75084634647ba8f031ff6344c7ea92db209e013c8ae903504aa1a5c2a18d5c9d0352bc3f48e810a2e1fb2740d4b50cc252bc3f4839507220f641eb83cb07a24a3c74087851dd653c469892990fee1fc472d8e7100de1fb496492cf206e363410191e31b024bac8179381198a3994a709131254553c6a788c5319b153c66bf80491dd61fc47d994f120aa1f9473893b90fd9415696793d0a06f1fdc6bf92e50092375c05b903706a6415410493d0a9ab1fe46c18f0f29a952d6a5787e907b21fc4a5a8f890fea37ec1eb83d90fe252bc3f48661214e3e24a5a928f1f5612cc25a83950e0a391c3fb87f9292a35fc1eb83d90fe2198494790a71f5652d469894af0fd214b424f87e525f23ecca718e991f463fd42d887ec9bf737ec2868e80a92b1fd41019294a96b0f643f883d70cc24a3c8538fab23c636346bf8049296a1c1c3fc94a90fdd52d61eb83d90fe2198494790a71f5612cca5a87f5295e1fa46fd8e810a2e1fb27c8cf911d753a0674094050fe6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15ec6af87eaa36b46845bc5203a72e4cb2720c1bf27361fdc3f687f50f5639043f9917b0be23cca720d0d70fd540060b685430fd140de6c08edb206d401e14590069fe73fcc43d90009e5315e48234d698d82225435f4ea18a2e1502a56c6db2959419e51b8d4ea66b1fac7b88c85222d46168c287e69f8311e48c351478fce1bc43fc93671e0616cc3fb86db228e460487986c1226a197c2cf85950f821f146348fc1259a4b746b2933508324f743f58e4d1b5e419c0b68ea1047a35a4794887b25f6159c72090471e3535a68b5931f1ad2221c94c8515240646d46c287b31aa93f063f386f10fee4e347e08e8b1aca1a243468d2b0a1e147498f8fcb0f4a376c3209202a5bb4b7469553b9a7722da29d3d3a7289d4bb69d38f8d25d94e6e9cd87f31a9608f43fd539b9a964e6c12487fa9cbf1b8c72f4e4388ce34e2634c7e9229e48fe3ae8517247d4e6e9cd8d4b18d23c0c0df81bb03724bd40da8e431a9606fc97a80951ee9390e3f38f130de21ff47218f132475390e3f2809b1c8616742cf85950b0a1f043e291f90fea49fc3328e2b1cd64e5477687ef23f61b346c587fd24fe199475692fb05421f9c37887ed226e482c3158db31a6a3c8c94c8d171bf636147e684771ca144de89b91fb2532324c7fa8d0f1ff218b43f48dcf1ee24b348e78ee51a4236143a285f920e944de89b87eaa0eb1aac83a4db38c5618a47fa51f98da2192c7354e43a15a36ac93f87f49eeb1fec11e87e51dda45fc8fd8f750fd94e6e0df92f527361f9c04a80ad0fca3784776917f23f63dd43f6539ba7361fec6a582491e254e6e3fc8d4b1e0606fc0dd81b9036a4e6c3fd8d4b1e0606fc0dd824924754e6e3f280a12736390c3f7539b8de21ff43328e6b0da21fd475683bf0fdd48ee91d86db0fea4e6c879541ba4864754a0d91de993705d4403506b88c241aa88ac7f305d600d488a4c9586d60d8264ecc9d192a3dc2652cca519363dc29e2c7eb02d24f1294fc7e90a5a4a7a7dace471f69352e0df8ec4a65b11849494f758fe61b6c3f484230b623dd4738930108c24cb430b8d4b23f246242cf8db2a65b1fcc36d87e9084616c468c914f0a22142c7918edb26594d562118ff4a33f4ed451b8e1d1c2652e4a3287ed2172467c9f992ed1b2a477a9e3c7ef02523dca942c23d1d8953769528f7d250f36b4a094dbb9b760cf41a192869a2b34847e08d151b0943ae28b8d189f3319ac33687f1229e3e62809d4af20353d3e3f9823d0cc24a343f887c7095a1fb43f98f4f1bce48bc3f44f4f95fa29c451b90c11e9e1fd480989ff1b72290c8618e110fda4a343f887c7095a1fac8758c03168e1fcca6e87e913d245642d88e0114962f94942879d278e4d549a085171fb6405c87f87f91cb63cfc97d836b08c204a491587e512c64aac8148c6d194a2c441758e1323e2360ca6d8e311f164fcc8428c85147e510c806908f14a649b46408ed114ce2c745ab8e1d2832432485a8b051d6a3d74858922527b650ec5bc82dd05b640ec12d9048a50b1fcc3fb836b202d537691787f2a1d742543f94c679496294a665d3f3199531fe63f9116a94f529c3f85013872e061c0c494949e9f1fcc11e87f10fd63e2491787e8a1232f4486f9090a00f08148034e3193fe36e4a6d8a4524c5325e43e8ffaa23b1fac02494a89deb2d2ca289438a57f0f6494787f1095a4562957d20d295b3b6c360533d9e06405a834c7e522ea16f4236886f20d14d563fe86fd278d4cbe779932e99974bb43f78d8f274e360a960ccdf1db64532753cf03047a45343f950778ff63ecc76254958ff63ecc7624e99813a00b474c4dfb9b0e35fc88c87eaa7ff1fc494693ff294532366408c8d201941563308fb4a0df07448374cd99f76363c6e24c53994604846c14d319a621ff2898d0ff278d4bae9ac8eeca06f3594655545d9c8e4d9a719ce3328b938a63fe864f1c5134c687f879d1fd1408697d9138a1133c843bc9088a0af221c82b4e7382d2010c072802f1ce64082a78cf21263d35763f986d11fed40d63fd82491d8945763fe83af2799435e7c494bb0fd151865db8b6121aa42aca304e9f96962d8486a8e6721ba3a7c86b5045a08a1fda7dac7b51f6a22047f2504f9efa51c6a388b6ea29b14bc8a64e63a5f2166c7314d138d7a4adc36392f921fa4f8268cc7e9229e3fd29e8c7fb04963b12a26c5530b6644b27c3c7fb1f0e3b8e7c487e89e830a7c7a04fd583d2013c0b151c1877e4702778c7f706da3bc29f0c7e51c6e4f846c154ab88c234e2915d22b0fd5527e3f9949f20b13bae71e8d39275f4ebc3f952a18fd204440b2901c9f9b11742398fcca8fb061c0c48fb2a3fb41943f58e01009e373a97dd2fb0f721fe2692c4230b72131a697cd2f1a4a3f126dccdb9142242f493889eb13d221145094deb8fca3e8c6f551c1a3821ff2a77d4ef0fd547be76d91ee9bef37dc3f5519f9c06467a8dad1b523f9380e701947ca80f380ca03548da91a1fea70fce1f0fd5422e3fe829f07ae422a7b0cf61254152a6a5487eaa2e745cc3f54f6d9eda1f9a9bad3750ff5523ea4787ea99571bfc6554fd9a6ea1fea7b2cf650fd5534ea6987eaa21b092488654a1a9421fc27c3cf870ff552ee11e94baa6f70bbc9bd51b3a3661fdaa2dd45b0fe9497e92f87f49d5b1ff4756908a9fd31ff47f488971fb1) (ReplayFast.packedGroup 6 0x27a26a5d0bf218628dc521544fa17e29148614f47a17e430c51b8a42992f325c3f44f8da29e3f643f4501d8f924f4478f4f9184921fea970c6db093e35a283fd07f0fd1367e6cf849f0fc94d2e1b5934b25c1367e25687e70ff652bc6cf94951ac61fba77bc61f0c5a3bda64ac23d192932c63fb87f30fea082c14f8cb09baf375c8538f909e5f1f9c027944a9b3f367c3fa864f0f8e1ed46c484b51c8e3cbc3f64d9f895a1f9c84f87ee9c431fa43fb810b1c42367c80e5457a486515c7c68f46a61f43bc98750b99c0207848ac54618fce02540f18f08a5671f9c04a92b2a0e31fac0f0818320e14e9e3788ef69f873e8c01a8ff49fc73f8c43b8fc2a6bf0db47d3526fa16a49bc9af93a6a8e32d1c8779470a4fb1f942119300a10347443f54e69a5f2127c73450b18ff60f6476253dba7b62c4485852a98fd6013c9544ffd8ff2088472a4c97992e3ff276bc73f1dad46565db8bbd24421f248ca4e718fca119c7384f11809e3932897c7e5093e44ba902d2051e2134663f48ce319be1d7420d8d18a0e351943f74f2ba5f61ed47564dbd9c320f8c6ce4c8999e64d8a807c7eb009e373a66dc7fd0c9e336a9fecb112192432c9fe926ca1234ae48484c91991632441c6900e992332446449048996b4dd43fb5319a632092417c804f196a0a0a753c1431fa93fe693194429a770f5c94786c29d7f1b6c75f51578cda3f327cfc98f1c15451e8a387eaa63b4c743fd53cba7961fda930d2611b8951963f587f91f02395465c8c82a7734ee45b354358ff2087c19a902aa627292c52950c9a1922c4458e5025a04a25dc7049313286a51926b8c04f04fd416682c93d1292a315c6b850258fde37e40c187eb146e28fc0f4804f20493e2e7098f8aa8a704a46e7549fa51a4a3c4249064a0b3314462c8d709bbb0c2c188901c9fa71fd403782c305ce4122905c7fb06ea405a954c7eb02524aa2a0ed26d21962c7475a941c9ab71fdc2f6873d1fe535c688f87ee9acf281ca1e50259b9e29c4a0c87ef1496063c52e90249fe73fcc3fb5465a8ca50643f7818314e135ce6b98d671ae220228a8ce091c2625e42498962a0a31bf49b34cbb8f3a4a4466a87f898f331e471b8cbb20a14cc699887f69b97372c3f94d1594ae29aaa56c7fd0306450264fcafd04b22bea953c7c7254d3f8666f87ed0b664e5c23085151fc1390623684c6a36b46d43f54d5f9e36390a6efcddf0fcd47e675687f4a28f047c0b28f70a36b04947b8814320a538b60df87ef1c5a02948da4e2da34206fc84a8e2c98a71f1c9834e2da5ea06e40df939b0fee38b40da81bb0fde1f9c62987f3237a1bc43fc87fb1d8a451c3fd81bf20364bd40dc939b1c5a1fac0da81bb0fde1f9c62987f3237a3c4c37891f90fea1fe404d94951b16048c88c8d5f0b2a53ac6e78f711aca4b347204d5f9abe4b346e74d5f8fce1bc46908fc908f21fbc88c92990246362c9ac87fd1d5a0ef41dc92fb0fe61f9c37887f71f9246147328d5f193e52b43fb8d1522a2356c9058fdf0cca3f4aa56d4ad25324d643f987f71b2a17b46ee8fed20b2527c89e8fa3083643f43f4837306ce050c8ad81632086011ca2954ad9b0a34347f685e71b0239047b851478fca1b6c8798d690cca198c2ce85950fda451c7e78701295a44f2720d14d1c813f4e7908fd298a71bc47628f03212a1fcc78991f922821fd2641c7ef025231b493294c51906314a721c5b31c854d569aa87e8a95b1fec7769359212a3b143f98f451e0652b420c85ed0b3e3e7c6c28d0b22ad3cfe6b19076a40f1fec1248ec4a36b358c83b4e2d8fde4e6c0df81bb03724bd40da8e2d0fca028404a809b16221f9c3fd8be51dda3b1484a94950fe62bec6c591b50fce3c4c3788f0323f21fd45ab9141180a2d1c9ac89631c2642ec85e90bf16f24d7c6c98bb70fee16742cf85850f821f1490386651fa63c843f68a370a2a290c5258f3f2186295c2ba85791a7629aca138ff9218e432c75a94db147e294c533938b24da2c7459893d916be4354733945f254a2dc45b38b691ef637143f582c9008e048c6f452078b0a16542cf859d0fee1f9c78986f11e0647e43fa91410ff232ac3f287e70de21fd478192070ffa3ab41de83b91b1633cc6768ea70fce1bc423c8fc9259a3eb2753cd810fd64294091929926e23a9c7e48dbd0fd239947d1837306ce3cac83893632102410a8dad4eb1aca1fac7d690a502464b347b88ea71c83050c3f450819cb64202a65c663299538b671687faa2831ff41df8eac9d1707fca344e2d837e42543f981bf25ea38b46aa8ec49c5b38b40df8eed26b24e6c0dd92f523421b6c7628f03048e35a42ce85851d161f9c87986651fa63c848a04e8b9ac636d2a3dc51d28f538b68d08e2d27361fdc97a81bf1d161ff40dd8e411d5a0efc3fc913d08322bec8da8eed26b22f949af927d0db618647a28d5d1ad21c3c3868b470b3a167c2c287c10f8a42ec85e90bf180a2c443fb87ed146e3cfc5218a4b0aea15e469d90c314ae509c9c98a6b2626431c51f90cb14a63ad4533938b24da2c7459893d928c22d2ca1c8b19160a42e4a1a8e1c9d173b146aac6db0f8e19847c74e2d8fda339c66f8e41037e4e6c3fb81bb25ea14542d9939708c2198c99691870fce39940548e2d0f3a15aa716c5b30fee14543fe8e2d1fa638ac2d987f71bfa)) (q (ReplayFast.packedGroup 6 0x361c6bf87fb048e3b12a56c6ff0e02531c90686fd295a1cb439594caa95b1fec3fe83d90fde52b43fa94bf212a1fcaa63c7fb0492531a6a5c7e90eba352aa63c7fb0dfa1ff41eb8ec4a3eb47d43f74f959f2a531a8fac7fb23ea4e846d086ff0e021fc48f1908d1d8a37643f48da10fe247d43fd8f890fd537663fd86fd0ffa0f5c38091f52742368437f87f123c642346ec92690de231cc32b8fab0fe60dd480b5269a5521f9a6ecc7fb0dfa1c048fa93a11b421bfc3f891e3211a48bc6ec4c738ff61c0476d87f306ea405a6ecc7fd07ae1fcc3688d68a11b192c7924da1a74247d437e87fd0ff61c0437f83d91d8a192c12582471e4a4be48f1920d1b421f9a9d0d1f50dfa1ff41df87fb11364a3c9d094ad030642347908dd90dfa1ff49478c731d8937667628247047a1fcc2f886d11bb21fa49ca926925d631546c48f0d227a3d143f253a1a3ea1fc463993a09bb31fcc3ae8dc3227a45243f64c738ff608f43f982490dfe1c048f18c731bb21fb2639d4bf25521f9a934cfb324d24bac63953a18dfa1ff49478ec4a3eb47d4395872d0cca1a4c37892a90fcd422e8339262a87f2edc5a3947327f64344a388e6716c242ac7be92a5287d379e3fe83d9295947d68fa872d0e564aa43f386f10d2547d638091f51bce35928fad1f50dfe1c0437e87fd0ff60efc3fa8ead1cc2422c396872f0e56226c9d051f5a5521f9a6f3c6ff0e021bf43fe81830fe2478c3fd947d0fea1fb43f591231c0207a43f386f11d8a4a3c6f351238fd604a466f87fb28fa361c88f822122461fcc76d91f522ce4c8c0c187f123c60efc97987e91d8a4aa499a83d7251e0e3c3f390171ee21bc495794831c0e445a9d0c7fb07b21fc48f187f507520f4494783cb0fda4e84a6586f11aca1fac0948d2f1e0608f436092a90fe643f49d687e51bce38049b88f711cae320c9798fc704ea0b243f4816b26fa456c13e8d989a5f4aa437887fb07b21fd41d483d1251e0f2c3f6901726b234bc7008de69a5f1fc43f581291b0e1fd41df900b298a4dc47b88c831f8e34bc6698cad1b2a4c8c164821f100e4dcc14a8cbf050e331c824926518fa36146bf8d0d236a43aa6f3cfc919fa3efa932d0010fde04a41df8d870fea4a3c28a904719124994946838f223e379c826932318fe1fa29e4d2a528e24f226a5c41b21d54bce979914ca7934ae47be91949c1338249eb89ff28ed3fe679987f4a103385ca15908113d13cce2f887ab1e6645ea860d0c11ff144de70d90672186498c89b52dd8e024b729e3d3c70ff13d7ea5c8f5ea7b32ccc9ec546d966651b29eacb3327a94326598946ca5ff4bfc8645389a5fe2c7a936d26d21914e2e534938aa83329a4a0c4db99b72290a7f0cdb9148942fe6dc90bea17b42f45215067a17a291270dd0bd217d4ed69da8e1a9c3b4ed470e4e17a76a2902709ce131c2d42ee70990ba9c13382470b5465a8ca1fba641cc830fd5380e7019066a65f4cbc3fb53038f8e4c0a7dacfb50ff95176a2e87fca80b50143fd4d4f9c06353a7cccf990fe141c683887eea6bf4d7c3fd4ed78e023b5a788cf110fd5339e6738fe0a5a74b4c3fe5157894e455a828d0510ff9404e80987fa9cbf397c3f94e439c861f927f7c7a71fdd398e9468e62a7ff060c9ff4e99847e3a62960cce12581415682a87fca70b4e143fe5205a40a1f92a3dc70128f5532e37894ca991333b4644544f8de2359436454db94e2384c85d90bd29b6513c9c494432792352a728cd6529d534d630b8cab8cbe32aa68bcf7515fa345c2a98d351ca21f1c6d985b11c62258ca508eab093e14b486d94db1cd638244bc84d309b2461c9c150db9a6a29c44ff8db9289e29149c49263288538c67098e309f33126c6f34e519a6a394435d8f989a6b1fec728824307be3b1268bc7fb1ca227fc6dc87eb0fe229cc1ef8d171a6a536c86d89e91e8e49c451b9389140e290ca21943d0fde4bb45358a4b14ad3e667cc8db29ca31fec3f58f7515fa39443fb8f230f8e40fc3f391610fd21d748a88f030c4a185c87584b306b6013c96f8c9f050545468b0903f13fe36e47ba8f230f8e4544a6d944f1ca21fdc57e94b10f8e127c36d8ebf1db231a2a58c9632792352ca5890c4a07f3dd43fd8f230f8e45447288afd1c621fdc11e91611d8a4d9480b87e904c209947b087e90b621fdc28b8d19095a1e7471681b7207e032c36d929f09e248442308d24a1d71fa42d890ea9c6327fc6dc94db289e29c47189136a2a32bf470491511cba25e2791c7fb1eea2bf43f88f231926536c8a8823d1d8a0f8c72e4c9394e627fc6dc944f148a4e2493194429ca31fec1b5823d202d4f264ff87eb0fce25e490b93c89bf7281c976943c9b6727fc6dc8df9289e29c49c48db32885345e4ff8db91bf22914a278a732712498ca214f2394e627fc6dc89791e8e38249c494db288629149314d3594e627fc6dc944f148a4e2493194429ff3430c7fc5137a8864e227fccff9271136ce52292629cd725dc70494daa973382485d4d4b948a29049dd4f759eea29c47088d4b13fe36e27bacf7524e242f4a5c8e6b0fda36cc3f5804f226e1fbaa5cc9771c1252e4a278a4524c6431a6d9c7fb047a0f6476252eda7e64b549b092eca26f1ff42a987c726761fe466a90f70fed39ae7ba9271217a42fc5398e11218628dc5214f75a2c2) (ReplayFast.packedGroup 6 0x391c8394f379c024b343fd93bd0b663cdc682849f2415341626a8ea52945482e3f385b320c6355496f8e2d253633e279bc7fb093e35547634c8f991e3a526cdcc9b1b364ee2871cb5716be43545db90d917964a9495c8bd121c61fe45ab941321522d2c5ee94391b523cda9c5ca37147d35ae5258a531ad64e2aa45d48b2445456e5b382cd16d14bb698a92ed2831381e5258e070fdd511e5829446a83750aca0d8e16a77b4ef43e4915b0ff61fcc70092cd24164ef48ad8be50ff62bf43f98b5713fe3f1ca5c8a07244238042d992cd07ae0f64a5783cb07a22de45388c05162245847ce8e4d047a532c87b87e9202e1fd45a38bb70a2e3bcc1b28d0919363dba905c7fd0f3a3fa43828703047a482c80b8edd0fd23bcc7ed85170cd249227b7c9ff217e3f848618e1121963ad48678e670fde422c72b94430ff22f249cf8ef91edd326e5b38b6924c20b341628c9aa5e750ac9794e41979230145db8b110fe63e748658b471d6a1fd45f28afd0fde422ca21939f28e62d7c74f90d5281e399ca2f92a516e22d9c5b48f7b0592477c51b8e41285651629ded0950fe549263f4914f249150566028be5273a4f4ca0a8bb7075a0ea451b9297277934266848d051ff535ee6bd90e6a2b71fcc87b87f69f8f25e426b8976a1232d7c848537195f62c4451b8b4728524e2c9fe939f1d6a50645829223163231cc74f90b52872507c6654d2f8252373aa23d389288d381e51b91911c8141ae211906b25b535e65258a530fde52749c592ed1ad728dca144e41a8324bb498a4e9f968e3a7a9aad3550fd13da67b487faa6ab145c9aa4d079a0e34147205073a0e635ac6bc87669edf4374a398f6ea727145c9c9549b9a0e526a822d167208934ae3808d2aa0fb1fd410583af20f93aee3f3807501c63aea79dcf3b08c61a2c3435483a97227fc5035313946e28fc98950af92c242ba9fac3d727e9315e62b8bbca7b32dc48558f7b1de9488ea39922327b13dbe5af8f6f21514bce52994189e1b2d7c868909196e2399c9529090a88b51148665287a1de4c3c5b98df521b24242759cb7316da3acc6fa928698ab29c43f587e923a237e4a158c67283131ce57d8f5d277e4f6474f52a18fd20db49505131a2621ff2a55c5b32955521678190a705ae1af2757ce2d1d5d39062d98e409a731b6c69c9205083235942309484a4d3124c72e5195a51e4652889cd8d0fd6258c4b091071aca444c3fa8d63213e35fa658c7f30fee1fd41d782e119613146628911f2149357e6af87e49bb342d4976901e9fdb34147f6530fa61e51c2846c1290fdd36863e4919587ae1af2803d0070fe5432678182490d813c1e7838f9d0fe5401680293d4a88f4f64802cb1116313af63f38077009e38dc0488ebc98a712b462953ab8fe60dac9d5900521fa511a72fc7f31db6397c6c053238db643ca660c23d1981317e3fb85170f4e1d6c9984db1a532145c3fb83af1b614d563f4875d26a932d637e8cb4a75f109c9d74dc78ff60f7c9b44e139c264f5c4ff8f8aa8272edc5af90d51cce1fdc5e58b5b21564ac49528bd917b6474ca098fb9a3b6315aa0cca372832292ca144c758dfa31d43fe4e798fce0be43f387eb1cf233e2891cb5f21aa399c8558b5b25624a945ec8bdb23c21d2c62bcf7d19b22db26d5c7eb009e079c7a154bf8fce25dc92790b6a44350f47aa8e08a3c346ec8f09220a3eb50a47aa8e1ca10f088484354c7969650fa807c7eb03ce403aa56c7ef255252b29d0cedb25c1532e3fd91611dc552b6396872b0fce52b4a65913ca95b1f9ca5687f10fd61fec37e87fd27424a3ca638a7112ee52e470d86ff0e0248345bc91f517ca301443694bf0c323eac9d68dab215a1f944b187f5168e315c57d91230a5e1fa44f58df913fe4744a3b90672856430c9dd8e11288649b475a8fb91b8e52d43f74dc793fe51dc8e88b4714e2371c62f8c65283e37143f78a4b14a628dca14941924de2c149df938916962c44a1f4dc7a3a2371a7dcc6ff0e021bf43fe91f5298e1f9ca5693a1251e1fc43f5920d19be21b4a5f8619215a36ac3fa912318ae3eac5bc8fb91f1a4c8c57d8b4714e21fc44bb94b91c362f94602852f0fd227ac6fc89ff23a251dc833942b21864eec708944324da3ad46e34fb98dfe1c0437e87fd23ea531c3f394ad27424a3c3fd94bf241a1fc466f886d0c3242b46d587f518ae2bec5a393ad12c61f947d583d10796361c53889772972386c5bc8e6517ca30147dc852f1f1a1fa44f58df913fe2edc8e8947720ce50ac86193bb1c22510c9368eb50fde292c1df911f14a628dca628e61285207741d4941924de4a5c58293bf27122d2c86491949f7339943f787f1077e447c0948fb90fd952d63fe947d22b9448e9068e650fde0efc09487ed1f7e380489194b49b8f2edc5a38a710fe21fbc525917314a628dc9f39429262a42d458293bf1eba4e245a5946d232b2d8486a90ab1cce4a9495c91951efa1a245ab8b691b8d315e66f87f10ff608f49178d4b0fd952fe3fd87f3047a1ff49478d8719be1fc49068e6524161fa48a787eb1f121fd466b87ef077e447c09494b51f7e1fb29d0c7fb0fce4e84762823d0fe61c04a6386fd0dfe483462c94bea7431c04a6387e70dfe483437e93a118ae36843f994bf9b0e337c3fe94bf0fde1fd488f91409b431fec11e8ec4a743))) (q (q (ReplayFast.packedGroup 6 0x72a66ac5530f8e33529dec7ef0fe61fec11e93bd22c227a493887f50fd236c45f28b5714e23e745888b47093e2de457e87f927ea16cc9668ed329be33f480b852d1aca3bcc1b5837106ca34243fb8bb72632154c2a88599272e301489e925907a2326c95b927113fe281c9108e1312f225dc3789112a56f3dbc0f487e70de24adc7e78d491eed49663f9823d22c21fa480b836b0a5a27a45ab849f0ff21fdc77c89ff24e22de43f9925912f225dc37891131c814c663f993bd0ff64fd42d9849f20ca1f2494254df8fe61fec11e849f27ea16cc7468ec49c83384c7c58e40a4b31fe43fb8ef924e251dc7048e41a26e39029dec7f30ff608f41ec8ec4996350ac6b553f5a59a38043f78e570ff64fd47c487e919624ef43fc85530ffa162c2a8854f27420f5c683917d84920f5c8be53f5a77a1fd43fd8cb10ff2154c3fe87ef0b12161c2c585510a9e16cc9d093f524b21fdc9aa92cd1c0239340b694df04920f5c36d8edb2632132ca278cf5085e131c23385610ac644d4823931d20bd4c6612483d70fce4c646b082f91e82445c8a28d38a4b316cc65893bd0b0e1fbc2a987fd0ff615442a7858b27424fd43fb916126a932c63f987fb19623e248b087e899631fcc7ce8afd277a16345388fc7297227fc50392212116510c588939f168e51cc3fa87f919623be489b926d2932380496687fb0fde3eb411e8553180a1ff452585870b1615442a785b316ae2d7c86a8be522c21fa44f492591b6251dc9248b7907ae4fd414f82e1176e36347d887e7249e400c96a926116e24364a2f8df516da2d6c5a58e07281d49263f9916113d251dc3f48be516be43545a38bc92972281c91092490fe645844f494770fd22f945a387f5047a2f243fc94b9140e48841b5820b2716294c976940f169642ac5ad92a51b5a47847be8b6d261e2d9c5b48f7b24c23eec6e082c923be31746e591b9216a31c417590aea4932edc73392b121ba2d2c854940f17ba4bb45e88a53257250ac95292d518c237145b85003976e51dc5a387f517923014a158a5325da503c5a590ab16b64a1c86c8dc128be407c6fa896116da2d9c930925505564f4a6c6c7e91b1a400c9244cb18fe61fec11e93bd0b1a29c42a9858b0fee52343f987f706d61ff45dc8f9d1f8e27fca5c8a07244244dc845944315fa49b4588939f29321fbc11e8bc90ff2301452587f5168e32c41d7947316f22d5c7eb8be526ea448c3f489e9169651dca07938b1c67294c9764ebb8fce025c75d5487998a51526d2cda5290e38ca7f0c2491d893cdea1c946ca77b4ef45ab8fc713fe52e450392211c024b345888f370ffa30143fd8be51fc2171c2e2887309aa1fbca4887c907ae0f649708fab275a389ca508eef1e86537ca298f030c2e198c6b28b4723f61fe47c6929f22c233dc57d8dc51c1d52463fd949104923b12a48ce01259a1fec7f087ef1f5a13542e285c717ca3cdc6028b11277a2d5c7e389ff2972281c9108b79265a52448b08dcf29be39346978cf715f6047c8bf816d0ff237143fb8bb71a0e2d1c70785950f8229c47b78e23284e145439f8f28a9231fbc43987fb0b661fa47c487f5292216449aa901d0fed524636d932d0ff643249d0931d253d383e5db87f70db62de470092e1275a4e847f7913d1a56143c2c98a711ede2c945938e0f0c8a186c9354fe18ff62f9479b8c050ffa2c449de8b5713fe3f1ca5c8a0724423f8470092cd292247448b08afb1e864f146e28e3f0f920f5c1ec8f9925c236cc5bc8a71294227ac7818cff0c2e3bbca3b93751b2e50ac87293bb0a66510c29893fd273e3394a5591fb28fe2d1c3fb8ef9176e38045888eb5219e399c7548b5f16e24a9495c90df21522f745e88bc91a5e1fbaa55c7f91a5e1fba71fc7fb1c7e09247624e3f9c024b3471f93bd2956164471d92e0a9574ef43fd94911e6e45fc6838b470fea1fdc9668e011c9a05b48b08afb23a22c445ab89ff217e3f1ca5c8a0724423f8486185b3272627aca3b942b2776431ca55859514e2510c9fe908d1f8e3cdca4885b3277a4b3470094ab0b2a29c46ba86db093e4f147a18dc516222d5ca4d8ded21d2173ca0a8e451a8a4262a0ac7fd16f24f44a0a8e2b1f5a1fbaa0ad17f0fee3be4a0a8bc91a5e1fbaa0ac7fb1d8a091c9e88b470ffa39340b393c522c22bec4ff94b9140e48847f090bf0fde447ca0a83bd1d5938fe3fc8d2f0fdd51fe3fb85f128fd3aa662a92229a0f1b6c24f87f71a0e17c43d5864b1d5238fc97591b2a11b2de48bf8bb7278a3d0c6e28eb5219e399c3fe916115f627fc7f093bb28864e7c5bc917f1c9a3d0c6e78be5180a3bb40a1908d28e641643f7941f22323af4a4a508d96be2dc4952908d28bd52463fd8f370ffa4ef470092cd0fd23e64a4887fb04923b1aa48c7e9093e4ef421185b329224d543ae85170b2233f42968d091ff635946a18d7b1f5552463fd87e91f121fd479b8e01259a1fdc9e894910fdd3e662d987c907ae0f6497094a11f32127c36d86170a5a35948a7906b1f56461c8539492a95746f497054919f5a3c7a73cc2491cf13b7697a8e2d20c53cde3e387fb277a380496687ef1e6e163c67e8d5528a61fe476394af1dba3a6ca2e4edda59a38043fd8f3728a61fe4a6f8edd277a163c6aa8cfd0fce365c96f8cf9292243a403a91451cf61dac95194ab1d86) (ReplayFast.packedGroup 6 0x453685f90c3146e36e2730c7f70eba145c2d8928d0a9e15447308edb1e424cc42f39397229e45346a5841b253e15028aac97913fe51da6bec7411fe5454e3fb94ad22a6189c3148ff2a9e31ff462c8c51030e4a64a7893cc9fdf1f047f7537b86e64dea9bec7f70ffa3b14a3e8ead236535566aa937c98cf27ac4bc8e09146e28fc5388c67262938ce0858fb2a6333824a1589ff28ed536685d8a0729b242dc98c8e32a4d749ac6be915498bb0f5c9b4534fa3aa4d849a74e038dda1b343604d5f8fca12446778d5ea89b51bca79532983d24ca4a26519fa33e380a644ca5f19122972632cc6518c6369a676cceb19da3c1a62dcc5b18ba369a8cfd361233d4136826937ca3933f6c97d92aaa09b1fec1248ec4a6fb1fbc68587fd0aa6414476287f91e06314c95487e69a171fbc685818703125252a6cd4d91c254d3e9a791de9d3f2de47898e9e9ebb2bec8668f5d28d94c5e3fa931726fa445c03782cb20993fbe36c8fee9dcf11d422e8ee6a32f4a946029196a0673ff488f526f92c63e2c3f2942924dd44563f9803505d6082c88a88532065342e6858f690fe5342e68587faa1af4c6452951b38be21eac97591b30da217c432590d71c764bac8e44d0b9a163f343688f890be2435c71d92eb1aba476c67a91829f9b1fbc3fa87e51f9a3fdc8fd87f912c652ec4f487e90b621d7428b89ff1f16342468c8e130fde2f2496686f1095a33542d88b790fea258c85d87e51e5632ac66a8ead1c5a07846e78fad032e313ca4a4cab94e22f94762901b27a242547818cab272e34a478f831721493f363f38d63213e5252694ce1b20ce430c57d8e1116ae30145a387f51df22edc69486651c56362c6c08fcd08f2422c6ab94431b0a4ff48ea8eb5285934a65db8e1b20ce430c57d8e11180a145c3ae8ef925d24cc42f68a371a52292c8458a3f1b0a294c8ea9370a97752ec57d87ef1fee47ec3fc8cd50fea3ab41de83b90fca2c445bc8b4712c62f948bf8ec520362edc123837306ce51bc7f687f919aa30148e88ef9179242ec96689771ebe50f4a6f542da5e650b26f5d01b1d4e5252750c5b10eba453c7505481a90236027fbc2491d89342e1248ec4a3f71fec81a91fb0fde45043f792cd1e261f9c0f49452a3f71fd48fd90351c761b442f88f8921ae342c7fb8cf51bd610b48728def23b7192c9d351fba3f6406a7f6cea71edd342e6858fec9d672d6c5e590ed250e3acc5ec8bdb23a6476c66c4d3fa63e44fc69f5183a3063fc46f894011bd5444e3f7945d077e1fec6aa812927a2421c88f911322821fd47c38f331dc61fda889cf6922261fca6aacd550ff63e1c3fd8ee31a0d355690387ef28ba35543fb94ad077e4ef49fa849f0fce1bc47e78de10db63da471d901b274e50248fd8665211245aa9dec7ef28ba4b340f48e569bc33da43f94d558fea35546f087f2a8bb127ca2e4ee38ff645fc771545da8ba4ef43fc93f50b6650643e487fb24b233f4a4b83d91d7133f63e485b31d1a419467e854f0aa23b6c850525987ae496480c54198ff651747c487e9277a1fe48bf8d069d3f301474f5459a8b25062a04d409110e496aa2ed45d0ffa154c67f941d27ea16cc3fd83df1d55517667f941d07ae1fea6afccf11abd50b65888b47160a511c58c8b5f27b24354a164cffa6d250769de87f927ea16cc966849f0db61feca0e87c925c233fc30b939720ca38b41ec87fd28ba3c4c3308d511d2e39948d4541da59a50746c48551265a1fbc3f38f652929496e685925aa813342ca04541da83a2bec9de87fb0b663ddc3fb92810a9e4e842cc935527323b6c3f787f919aa30143fe8be50db62de4966929f26163b1412389eb24e22c448e887ef176e2d5c5a387f513fe45cc7698df902ca422c89b8dc528864ff49cf8eb5219e399ca2f92a516e22d7c91192f328ee3e2c4bb89611ac63dbaa0ed3bd0b663ddc3fb92810a9e4e842cc916126a944460c18e2d22214a069de87fb0fde1fe47bb87f719aa1ff45db86db16f22c4484a8afb1d8a3c0ca3e9281253e4c2c4f59271283a4ef42d98b7920361fbc0f492711c3647443fc87f719aa1ff43fd947d04962bec5888a4b180a3be45db8be5168e1fd45e492cd1d4e5254715909f00ee28dc9748961221642f451f89ff1c46422c8618a531f16431c6798d3726e2396c7db8a70a83b25dc70487fb0fde30143fe87f91df22f945a387f517924b347768ead06e60ef41dc94df8fde2d5c7699173028e059c0b28dc529be4a5c538941c9d4f048c7539052a61716cc985914f27254a7e966816d1da54a063f49281253d3dbe84f913a9c471fbc5ab91471da6388c66c81471ede29c40c194dea53f1b6c3f48c69253e179ca674f77a77a1fd46aa87eea2271fec36d849f0f8e19847c78ec49aab1fec24f8ec727a23c0c6aa82471e3e1ff488f923b256f358c3f352598aa61ff2848d0cf288e4242979ca4b25e54c6670b8f552855349ea5c908b196247443f489e91c2e35e2a0ed08b226e510ca0e50198f920f7c832544ba806512c6bf53bda77a40643fe8d2707ae1fea693c7f3250a1fea885ce091c2625dc84f8960a0334ef43f987f927ea16cc2a987c71d56406482a87fb07be090c8855019a77a1fe43f98cd520321fda9dec7f9277a1fcc3fe855320a2349a9dec7f329964ef27c3c7f3047a3e1aa6fc1e11c5a)) (q (ReplayFast.packedGroup 6 0x2de487d94a30fde07a47ba918319ea335469a87fd274a427c67b91472412358c7888fb3227638ac0b581671d16360c71b806f00ea32bca7686191c763bbc9cb83d10796410c2d98d471c4e3f4c6e99386a087051c0a4806f2086348ca349218a9db4b846b486d121fa410c1b083d107963f4c98b50fb8fea2d148a48ff90f5617c432586d11f3653344b190fb162225e4a7690bb2552013c8a38d631f123d7c5ab93d728561fe483393bb19aa34d478e90c3196230149d290c527fa315475a948b219e2d7c5b892a523e64bd47818619227a46bc5f293752286505c77d52f59ad21b1c97a90a71e5e3ecc8304caf895a4bd47844fd385ea3f4c6578d70a08705240a39042a8c74344a315027a592409aa31cb6121564a948f9946323c133d63f792a90ff153765a38b1122062d2c5b090ab21aa5374a3893fb18b633d45ab8b5a9eeb1f1c3fe9183294627fc7ba89eb1aaa3f8c77c87ef23661f248888a711bf247444bb947725e649c4845942b1ad644dc97f8cf722c22bec5829389200a1f1c3fe87fb0f9245fc5db91610fce44445388be5180a474471d8ec5203651f41b3837326fa0efc1dc83bd179251bc5ab91db15f62c149c487e70de2292c4bb8b79168e31cca23901f16be258ca1786db16d24984879868909d63f128d9c7c90f8e1ff43f78fe31ac6528c3fd917f2306525484f91b30fe94df63fd87c90f8e4df48fc4fe38f8e1f248c187f91c761fbc81992a90fea1f9c8edc6d123b535563e387fd0f92444a7bad4a30f8e1ff43e48877230616c47ba8d351aaa4b049cb87ef1fc61fbc8c18f751a6a21dca5187c70ffa1f246aa92c1272e38042c88daf0296406a6d7cf711e2236bc09187e71a5647bc6c494949fc744447f1914f1b1234663fd8ec520365254123814d18a13dd6a5187c70f92406c762814b0ffa1fbc72a827b1da541868539060a947460ca5187e90ff63e243fa8f75230616c428b8d190eba3fbca708cd51a6a4e5c3f7903928f63dd43f485b12306145c68c94e11a6a4e5c3f790390ff63e243fa804f213e358c7d9907f0a5a39446b291e31f56429c951807519f141fe3f487fb1f121fd43f7909f1ac63ecc0278f750b62460c28b8d1929c234d49cb90390eba41fc7fa8edd29a63e8c7298e2b1afe3a2c71b90711ca235948f1918f1d6d51ee3f386f1095a53ac72886650cc614b4695947b0e024b748b492db20fe343c9ff8daf259a171c1ec8f7124fe153469f8d5b0f4a36148f684771f89528e3fe8cd51e261fbc3fc92a90fcd41c602792dca9c31fa43fd8f890fea3dd48c185b10a2e34643f794e10fce3944838852d0a9e528a729c04f0496394aa09c7fd0aa634c27bac7c70ffa1f2443b87fb0fd2460c7c487f51eea1bc43f790331a6a504c9aa8591229e35549a35355a826460c3f78f750f921fa42d89355209a1d7428b8ff520fe1f1c3fd8f890fea40cc69a86f10ffa1f1443b8d191fde4a146c58c5902463b146288d651b023bb478183171dee4e9c23c93310d9a3f243d28e011dc94a163e493d10fd216c43ae85171a1e34643e387fb1f121fd48198d35272e1ff480e92851c563ecc9748d89227a34fa772cee51ee1504e3f487fb1f121fd43e387fd0fde427c6b18fb3250b1f2476250338ffa1fe48a093d120653dd63f487fb0f8e1ff47c487f50fce1fbc84f8d630f925252a70c7f9223a358c84f9120a2c71fa42109162a307460c3fd4e398fde04a471c51219ffa35fa8c1d1830fdd3bce7799016a307460c3fc92a922414ab695694e11b0544868c187f90fe61f9c256823d22421fcc8b091830fe63e744bb94b915fa3dd45bc87e913d23e247048b4720ce498c5ab928517ca43dc94794af07b227fc6028a7128ee510c9368eb516224e7ca3994131c0e4762890c7fd0aa61e743e386610fde3b148e0812922c240a48e487e9217231b465291209a771fbca298c83009a447a890cd8328ce06f47a74d0b895a171c3e28fbea227444c6855183a306448495487eea2431fcc8b091830fde1fa428b85b10fce12b43788cd50ffa52b43f9823d224214b42978ec5202e359487b928f1de634ec6d094c51c0244b49cb85fb1a923fcc62f94d10e4a1ca47f38e771a12377aa62c3bf02521fcc3f48f890fea335c17587e7295a08f472b922b259a013488f8c83298a401c10f8e651f460cbc7e48ffb1b4617142e3854d1ffe35cc727512199aa1ff43f48f890fea379c3f982eb0a2e16c4256823d1d8a405c9478e8d1de644847008fc3200e320a8c1c7f322c2460aa34c2cb270d460e8c18cd50ffa1fa47c487f50fde427c0f487f3009e441c175823d1d8a358c7a18e2b1afe0804a3492551b0601d4645838f1921460e4f4897713fe51dc8c187e91f122d1c3f98f9d15fa3dd458890cb1d6a3824938906724c61fd45e4823d19aa30143fe8ef916f22f947fb83d107960f6480b8dcd14e20d945db9443273e51cc9588b4b281e4bcc508936116ae326c7864ff7a12a1fca8c1c7f30f92425267ad47116da4fec67692609abb45843f9836d22fe3bbc3e492e09e0f27fc6ea901f14ba297c64493fb0afe3c1a897c7e50daa44ba8bdc7f50caa45ea6dfd1351fe540861b1901aa76f05fc9db506f86d20ed4177906ea15352bc6018be521514e3e3fc87f7271e40846df4fcda35a0d0ca374dbb9ec644a47d383731b75) (ReplayFast.packedGroup 6 0x1bc64680ca9bc743ec3f7923707ae1ff42a983e10f3a3fa463a92a90ff13d8e3f3809703d23d8c17c8de29ec343ec91b83d70ffa154c1f0879d1fd231d43f78b570ff204a4381870517ca0f7c5388c0310ae0f341e987e913d216c47c492710fea2d1c1718f6119764c6ca5390b923fa19a474d8a4b202e395c4ff8c6d12ee3f6c8e4896328ee382497d909b27ce419c89b9263225209dc5889443194a3f3418793fd164a37146c194d9176e3ad4a338c852916433c5af8a3723ea42d48818b4b1d660b6c7a793fb297a412265dcf890fde1f9c0f490fb012e1fd491b83d70ffa3d84171855307c21e747f48c750ff204a416d82d919764c9c7d492ad2251449689294eea38319843e391c0a46f43ec1248ec49ec71fe47d3837306ce3d8c91b8dbaa9674beca59902a9ce707a47394fd9a8063ecc7ec4e558ff204a43f38fd502ca07a402792091caa4b3c7fe8de91d7a447c03a913b25463a9c13c9016a1f71fec87d89772972528c8e889ff140e50f483391831eea1f9ca668b4729d6198c32f8f13180a1ff425687ef16f2444467b8a7129ba3be4a478e0103d63efc8a78be522c227ac6d98afb28ee50ac9dd944324da3ad48718f030c324dd49cb913d16222edc81c939f0b66258c8488a7112ee52e48e889ff140e50f483389eb28ee50ac9dd944322c22bec588939f0cc6186489e8f0326ea2d1c6d9926d1d6a2f9467b87e7202e4d9451b8c5506ce0dcc6ad8b05163250dc4bb94b923a227fc503943d20ce51dca1593bb28862bec588939f0cc6186489e8b470fce1bc46c9927326564b347ca94f31a421a248668dbf16d2531aa1bcdc5286e319410f943926e62d2c1a0944d287d50dea5c8a07287a419ca3b942b2776510c57d939f168e50dc6c194f31b2243346df94c6a1232f24848929f18ca51cc9588b4b28722c649798b04a1c7460c7ba90fb0fce53345a394a30fde3c4c3fe911129d6197c33184ad291e38047df914f1b66458457d8a7112ee52e48e889ff140e50f483389eb28ee50ac9dd944324da3ad45f294dd1df233dc6028b7925c2438c87d87e7095a3dd46b490fd29ba460ca6687f529d6198c332865f1e261ff43f794ad235a087c9b98741066a4c9465f8cc529e201b494a904b1afe3c846c39480a35b528c3f7918321f61f9c78987fd222229c44bb94b923a227fc503943d20ce3dd4a75865f0cc612b4a478e011f7e453c4f5947728564eeca2194cd18aa458457d8b05168e511c51b92e112c636cc9368eb517ca33dc6028b7927ce46b4a5187ef19ee4f9c8c190fb0fce3c4c3fe91111eea12b4a478e011f7e458457d94eb0cbe198c8a7897713fe27aca3b94cd18aa2c1453894b923a2281ca1e906728564eeca218b47288e28dc97089631ad2380c6d9926d1d6a2f94a6e8c050de23fbc5bc92a124e62edc9668f9522a61a243468a4b16ae2da46ed926f219e2d7ca1b90cd1cce2dc46ea8b4b279146b66e291ad21a253cc8668b4b16c242ac95291f3168e25dc5258b571baa51c487850e3979242446e290e2a12325dca5c91d113fe281ca1e906713d651dca1593bb28861f9c256816525423b4c5db8f950d124bcc5ab8b692121523ea6e8ef929461fbc8c190fb0fce3c4c3fe911114e233dc4bb94b923a227fc503943d20ce3dd4a668b4729d6198c32f8c05095a2de4a478b1121922f2469d8f030c324dd489e92db17ca45845db89eb1b662beca3b942b2776510c9fe939f1d6a4a7c632947325622d2ca1c8b1925e62c1294fca712972281ca1e906728ee50ac9dd9443273e2edc77c8d831b2236fca3992b1169650e458c92f3160936fe5938ced0c3a186c6df4d3ba1f61f9c2568f751ad2460c970896321922f2458894a30fde33dca478dc529ba3c4c3fe911114e227fc85f897729724744503943d20ce430ca668b4729d6198c332865f180a2de45f2916115f6384469d92cd253e444c726908b28864ff49cf8eb51cc23194a399463169650e458c8b0525e63e2c4f592db08363a82730c7fd07960f4487e89631b8a444453887f5180a12b48e891ad1b064c5c85b806f0586438c9258e9513d60e3473090269a77371453887e7095a25dc67a89eb28ee438a67ad2c125b54326a6e94a323063dd487d87e7299a1fd4a7586651e261ff425686f10fde52b49158e5702d6059c02690c921f61f9ca5187ef23063c4c3fe83bf02525374a56948f19ee3dd4a6687f529d6199487e8cf51a76360c99a8c83048e3b14037838f249543266b490c91c764d949bb83d11afa34ec88f8cf5279a0ea490c4d7da95a088494a937322ce35f267ac7fd0fea087c9b98741066a4c9465f94f100da4a546fb50e3968e42fca5c8a07287a419c8618afb1c2250ac9dd944324da3ad452592f3288e2c14a318b4b219a28dc93754dda9461fbc8c190fb0fce3c4c3fe911114e233dc4bb94b923a227fc503943d20ce3dd4a668b470fea53ac331865f180a12b45bc87f902520efc8439029259e28dc5ab92632182510c58893fd1d6a34ec70081dd03d63efc8a78be522c240cc4f58afb079651dc62a9447160a2d7c58c8fcd29ba3c0c7c690e316e233d49ec54dda972281ca1e906724c6510c5a3944721824ff475a8b7925c2258ca7994dc99eb33ac9304fcd9f9a0cf48d6511187b2444287dc7fb0fde07a490b8f7513fe42fca5191d12306)))) (q (q (q (ReplayFast.packedGroup 6 0x43ec3fb94eb0ff652249e985530f8e3b7c3da86f1095a19843fa90fb0fee0b8c7c88f8323424da462e92c922b252bc16c82db07a6391c3f78e01294a11e494993811c9649441048d1d258e3a5416282cd1b064c6ca7754eba9d637343f94edf8ff24f4c2a986610f8e16c43fa90fb0fee3b7c89c87ef25f6426c81c9453225209ec18490169dbf52242d893d30aa61f1c3fd87f921f61fdc7498bcb13fe1bc42568661168e1fd45dc8dcd1f061fcc57d836306d20db478989e905c646849b4927114e2456476f82db07a61fbc525914d1c0204a4a1a92a928a638445ab8c6d224a25dc9f38e0928ee422ca21926d1d6a322c1859129205652cc97d83bb24ae09dc588847708f251bc74a8b25273e4d3c9c19473146e381c4b1926f234e3d6c58290cd286643b2645c7f719163c3c6c18c9d205d522687d94890ff61fdc3f9823d06d6405aa44c7e727a6154c3e385b10fea43ec3fb87fb009e52243f790391b3e4e6ca308f650fce19843e38d89213e3cbc7da84b525bd3d967b283d926ce1c2438391e325be48827b2c7e7009e3d9483b4d9f8aa61f1c2d890390fce013c9648d9f25be3d94951807500ee42a2910cf6521533ecc67c4d9f8cc21f1c2598d9ea9131fbc3fc92a90fcd367e6cf8fb4a1bf437c6ce50eda1a643b486c948921ba4ec45ee90a8a7a743ec3fb93d321ee1fca9e9d3d30de212b43fd922116f243ec3fb87f50ffa16c45a38bb90fde40cc68c87c907b20f441e58fab14e2292c33286630cbe27fc81392db229e33d4946854f0c324eb49188fbd1a162c449668fc722ba4abc70189630b8a132ca5c8b5717921b649ef898f216e3d7ca6c91371a4e522c97f8eb521a6399c86e8ed31b36469c95293b117ba50f46ce902917ca37ca68cc7ef0ff64f4c3fe90fb0fee48843fa8bb9273a199415182a129d62d5c68c8c951d8a40746b38be51dda40844f48afb1e0651f4628812312ee0da491d91411b6e3ab4186896317920ef45ec946f168e49c451b90bd1c36382493190c7147e382c6bc926d1d6a1ff41de8b790fea27fc5258e1d233e2c14a2390d31d3e399c9df90dd1bb231d4538913303c22f746c78f70a0671bc425687f92066379c3e48fab0cca198c32f915d251a409a9e9d0fb0fee4f4c3f3804f0ffa43ec3fb92210fea0ebc3f7909f03d2359c7b7806f00ea3db4a308caf2546024c8538fab0cca198c32f914f298618646b48fad237e3b529e9cdcd0fe53dbe7b790fb0fee1fd43fe83af0ff61f9c02787ef03d24f4c1ec8a7107960f4484f8d6716ae25e4a5c922116f22d1c5dc89ff29523eb47a18f111b9e45345e48fb329c62f947ec90f7202e27a457d83631c1245547088c9b2116510c9368eb5219e399c6bf8e8b23be360c63d92f302ea511c8d392a52762438463a8d9d205237cc5ee8ec905ea0a0a7b7c7fd0fea0a8433290fb0fee1fec3f387ef213e359c5ab81e9009e25e4a5c921724422de45a38bb929523eb47a18bc91c563ecc9728f6f1b4e418488391ff13d23eac57d8dc52816382424f906712c6386c70b93bb218e2f948588a71288649b475a90cf1cce437463a8d9d205237cc5ee93b1254a469ca398b11273d35fe7d987f50fee4b946bf8e5323fe3e8c6c1820925ce331416382c1205e479c94c8177192d359e6b1901ca33336745e49198a2671f245f291329eab3d546b350a3a05236726c7d3b1254a469c64dcc9b1b1e428a984d0291c314c6e0b791e6a0fb1fd4175907c9ebf38247aa8f5e9deb511c58290d31632399c86e8c751c3240a46f98bdd27624a948d390c316d22d6c3588ef4a4431ff43fd83d726d13a563fa806f059e3a528cbd0cf234e399c8cb548398ea2f74899d1331c3131763fd8c5d1fc94c0e5ee8d9d226737cc8145199a33240a27b1cbbd1ec54f1e8e393c6a24b2d9c5b49125059a0b140239132a24b2d9c5b48f7b21460b341629124a1472d9c5b48dc5059a0b148515105a1a62d6c73390c321ba4a947ab93b11b3a2f7486fcdf31f4946ee8dd90de9bc746ec5e952b9a572437a7b1d2b917a53d865b08b72a1a72d7c86950c396be2dca70dce1b218542fe85f90c29eaf300c7ab4ec198063b027d2cc031f4931d66028f56a87b30147605029980a3e928e4d4a5239140763e3901ca65f0dac997541b9c12506a7f0cfe10ff5381e70387eca8a7514c3f54d51893235426a5ccdf1a9541be1e7906e9a17342c3f8537b87964dea90ec24b2439421e84387f8998333043fd53b59c2e4ed276bced70fed455e2ac9156a58312d49604e179c26385aa59d4b32051521ea4392e6a1f743ec3fd4f5f9ebe50f291bce0128cd434675a90d0a1f743ec3f7923707c20f5c3fe85530f3a3fa463a87051ec245843f98f631bc644149814de3a1f648dc16e90fb246e0f5c3fe855307c21e747f48f6122c22bec1ef8a710fea378c4bb94b91c361fbc63a8f632906488483390c31c220b8c5a387050e064c6c3fc8fa726be2edc8e88be5079a0f4c9848e01265242e488d89eb23824c649dd944324da3ad467b89ff12c625dc8e88b570ff204a45e58c03268644a49558fcd280e511c5828b5f21aa321c76992cd04ee2c448c28b25163243d4a1c944116964a1c9fd8a4b203d321e0a48c86a61343ec17187ef246e0f5c3fe855307c21e747f48c751ec21fe47d381291ee205240a391c12612) (ReplayFast.packedGroup 6 0x4e24a798f5ca72b1fac9ca87f11e0e4a3c76581e724863bb29cac7f1272a520a80dc36d2035520e3f587f30fda3c1c3f387ef251e1fdc3f28ff922822f945398afb12c242ec4bb924f1ebe419c70d8e110fe228dc931944324da47445ab8bb7092646048d08b7929061fe477c8bc90fca1f9c927897715f61fcc4b089ff19ee52fc9309459160a4e248028f5d232e53cca238b4720d227aa783c7f31e0e1fb481a87e50fde1b8c7d787fb07ae3f827d7c49f1f5e1fac9708e9d1c4e3c0c3f390a703d2013c8a28cf8a06b1fc43f78f070fe640d4a1083d90ff550863f28e9d0fce192ca1092b51e063b1281ac7f107b640d2783c7f30fca1fec3f78f07295e4c1497e849f23ca1faa982c7e50cc252bc36d8f8f1d89455e3f286db22ae13a476d92050a1e188430f93049e0f1fbc3f287f31e0e1fec3f5901f1e063b143f987ed1e0e1fac3f287fb0fde407c78186190c2e34545db87f717ca258485d89ff1eaa419c70d8b79168e2bec1ec87f114e216cc24f93971c2244b483293f5288a1fa44f58cf723a2451c7c5942b1b8a4eeca21926d1d6a418c3fc8bc91df24bcca2390c31cce437463a8d9d205237cc5ee93b1254a2d5c8d350638fca0f643f8849f0fd6407c30b85b30c324e5c83293f5288a1fa4831912d1e0634543fb92a902520efc91587e7201648dc0b691172302357c72894651b2a44d42878d331b0a4d8c8234d158fca1b6c9ba8d150fd21fc42de8423093e415a80fc6db25c235a43f892fd07b247928b7c7f322de1f92921c1471e21378e99c92a49f8334d46b29037272e3f02a22c7e50db61fc42d984232582415e74392daa2df107c8c4916f20ad3c1e3fd824907ae3b12743c7e508c23a1a91fd23f0fd1353e57d896113fe353c5828b19168e1fcc7839445169a43bc99c8de2a88b25843f29439288a490c80f5023a0462eda877d0ef209d4ce699c8f60a1872d5c8694f7b95f61fcca238f7b232d520e3f287e7249e25dc4b08a3f1ebe1faa7e7c7e70de23f3a7aec7f91df22f24a228f5d21a6465c7338f9b29062d1c8614db58fe236d474151bd8fe61b6c8de8ff0a3eb25844bb94bf23e94d7e3fd935f1ab93c4e2498f131cba1fc494e9488a6d34da47638f03254d4e0e3788661270548ee3fd93b324763c0c762529da53a32f2a44cdc71d8e22649e3cf0326454de69bc87fa9e7b2f645ed8f3d28160d3407793c69a2b34543fd53099aba1fea77ac2dd26d13e4e85e8e1a99bf338466f849d1f254de67d98ec6a6d71f9424c936aa78f03c440354bf92c252fc3f25243931e263492184ff28a1520e3fc8bc92905378e9528de298af2f7477c8c56a0473a4c8114c6d9f4a36f28fbc7f9025207848fb8c6d278d430e5a592a516b6430a981c7f102fe4dfa906d20d260d437e7ab90de9bc74ae45de8c751bc64c0a68ac3d91d893d567aa8e129bf7292c8458dfb1a29501687d87f1280a0f643fd5405a1f650143f793790ff53dee5b38f7b1de9501687d87f103160634a02543da87a4c22a41d3b11df2520a8dbcb6716d20b1416691b6a9074374a414c5797961fe45ee8bdf17b22f6c8e98bcd0692315a87dd0fb0fee522432587fb1dc61bc4886948c9dc71feca44864b21f61fdc3f38f89009e3b8c3f487c91d721feca448f890fce1fa490490fb0fee3b8c3e4804f0c964dd41238f25221a4be4853944b0fdd3ae63fe8eb919b61fe43f792fb21364dd473981e9286a535413c8e0ca91352244f592710fd22d1c3fa90fb17721fdc88a87ef1caa12b437887fb06da3e0c7778fa7075e500c888917d26f642b49508a7116f23c4c9708d69273a521c7bd924300de4fcc4b190fd07a241f476a924b146e384c6478b5715f6080c16190bd2182498c9729317288625dc6ee926d276a2f6475a9315219e511c73391a7254a4ae45f2937518ea52d48cc52a18ff652243f487f521f61fdc1b68eef1f064a8472a86f1095a1fbc1d790ad290e33dc6c14fa78ffa3e9c6294e558fde52243f487f521f61fdc72a87e7009e1fec1b692a124123e0c7778ebd0fce07a4027911500ea32bc95192df0ffa500c7b64ebd9d7a318c3fe90550cc2154c3838709196a3e9c6ae912b23c6521471092e320d93af6a4487e90ff643ec3fb92a10fde3af43f381e9009e37a40918fb326e93db61d787e703d2013c0378f6d195e3aec04992e51ad238ac1018ed4a15b0a7c856506d848e1fd43fb8fb325ca01b48368e3718f208241408cb928a9318e3fb87f5075e1fa463194871c4238aa7c1c7c922fd521e3fa87f70412521a72ace550de212b487d87f70ff252243f487f5222a1fec1b68fa7202e3e0c7898665296a1fba647c7f500de323c8364e55a9121f9c3fc87e91caa39cc3f74e558fce013ca4487e90fea43ec3fb91150ff239542a986610f8e27ac93889791c12419c90b8b470ff60db47788eef271e318c9f980e317ca37347d390171aba404c57d8b791a26091c4b190a71c2e2c4475793bb14e2536ca2193fd273e3ad49f092f925ca35a409286d923fa387ca1353e18fce038c63187f706da013c9f0929b1d9a0bbc17381df03de01cc7199192a84f16bc37794890fd21fd487d87f7222a1fe472a85530cc21f1c7498bcb168e2ee47ed8797284e319ca398b05163250e45a58b5722093956a4487e90ffa1fec72a87eea91352249e986610f8e)) (q (ReplayFast.packedGroup 6 0x1f9424f9368a6eb1fec3f88f070fde05fc0c08fb326ea3c1c3f887ef030205fc7d98f0703061fdc3f687f30fca3a94762543d8ff61fb4783928d0fe61f94a1e8e490fe247443f4842328fa0f5c9478e852942118429693a0a8fb50f47838ec728fa1fba8e8c7e51c921fc424f8be50fda16cc538943d168e3c1c9468afb0fe6258485d87eb13fe47447aa90671c36384476c839707ae4a3ca4f8b7926124b849fa87f7176e185c588944513d640947c58b0528564eeca21926d288e3ad48618e670fde28dc6af91fd2552063c3fc8bc91496297477c90dd285237cc85a90cc9abf2d1c5388afb12c242ec3f589ff1eaa419c70d8e1123a23e2ca1593bb288649b475a90c31cce1f943f8849f0fda1fcc3f38977249e357c8c0923d1496353a76cd43d1e0e3b14a3e87ee9c9350f47838849031a062c7d98ec4a87b1fb4783928d0fe61f943fe943d0db639243308ed90fde50f43fe86610fca1fcc36d87ed19be1fa421185bd1d0e419494e9269263e1f9c95487f8a0cb1fbc783818102fe4de276cc7f1093e1f1c2d987eb1db2419477093f5288a1fa266fcf070fde39240bf81811f664dda900c7fd0dfa4802724c7fd0fda1fdc3ce8f07251a392466f92a90fdd337e3f2943d0fe61fb43fb8cdf0fe23a94a1e93530fcd39263fc86fd0f6a39229a9c7e509261fdc3f986db0ffa1fb4783928d0cc24d4c99690ff264550f612487fd0fda3c1c94687f30fca50f424f87c70b66371c8328e011d363bd473c543d9b8e1fc26f9cc751be650f43e490a2a3eb27fc3f587e50fce493c8fa4e298ffa1b8c327879b0be238a486f84971e75437e3fe90df1fc93c1e78387fa99bf1ff43ce85530f8e1b6c3308cdf22623a5c7ed86911aa13c1e78387fd248a1f1c3f287f30db63e3c92c936d0fe61f9436d8f07248a127c92c8f591f1d4db63fb87ed0b66198498f8ee126da3a1a7acc7fd0cc23d6482852598fca491424f8f070fe609243f685b31d363b1477a92591c0239e27c7c7e5248a127c78387fd0f8e1fcc36d87f90fda19847c78e9b0fce4aa43f74e9b8ffa1f1c74d9269270646846708ce91d02504c7c687f6a4c349848d35245a48a1fb286fc89d1fb5315e5ad90c32672399c95293b121c2315c86f52458fde3c1c3fe86610fca1fcc36d92450fe21fac8ab92fd0fe21b6c7ee51578fd216f42118e8722ae371c3f392a91ac61fe498f929d233a02949bc52fd8fd61ff433087f125fa124c24e84990fce013c99d919d0ff24a747da4fdd8ff60db47ee933d22fe4a746b4531f8ffa337c7da51579b8e3c4a991c7fd0cc21f9436d87f70f3a460474d926926464d4c3df87c31e06185c8ab8edb267e143c724931f0f624c749e5913f0c3e36147a49204a48b3c1c3fe86610fca1fcc3f887f70fd61b6c3ce8ea5248a1fa42de84230a2e1d747438ffb0fde0784734927d1a3e458c92687f92552481c91587e720024d4c87f8db49d4b1ff4330879d253a4b4c3f787f925521f9c3788ea50ff5491678387fd0cc21f943f987f10fee1fac36d879d0fde07849228e6925ee34d43f592450cc21fc495487e7245a051c3fd90151fa24f1a69ac7f91a6a1ed437e8e7d1fd6155c99f918927ba44d42b1931e9cfb1f9436d84671cfa4f7499f4fd18fe207847e8937f028e05041b0909d220143be8e887e89a233ac468890ee9e0f1fcc3f68f07251e4e547fc87c70ff64ecc6ae87f524fe0a8c7628fb324761f9c6b187ee9abb1fec3f294e91aba1fa29d9c7fb0f8e4a3c9d987f529d2406c3f44ff98fca1fcc3f68f070fee3fe494787ef0ff64f447628f0304924fac3328e2b26464ada9f5cafb12c242ec3f589ff1eaa419c70d87ed27d61fdc3f987e5272a3c1c3fd91410ff24a3c3e387ef2116431c762824916f2292c9758b571a6a1cfca2e8bc917ca14548e98bb719124ba476b8fdf146e339c81b85f1147e31a4960938d168e294c8e889eb0b3e52747c58a7124da4bcc7bd51419ff24a3c3e391410fdd4fae3f693951e0e4fac3fd91e510ee1f943f986db0b664a3c6ae87e908463b147818eed26b24dba8c4c7e50fe61b6c20f918922dd47963f987ed0fca1fdc9ca85b31e0e1fec3f5928f23ca1fbc3fc88770db6356c3f68f07272a47943fb87f30ff234d43f288770db616cc2338e431a5a4f749cb8dfc9ab74bac7628f0322de36142f68d5b1e8a45e4380913d0fd23f046c48deb0fcd47963f987f70fca1fb47fc8f07251e4e543e391410fdd39f63f28ceb19e239f29f5c7fb1e0e09249478ec49ef72c4475a8f7aa19b43345ee8b4b1bc64ec29cad39527d63c1c3f7928f0fe247943f38e83014a3cfa9b7d36f260147963f28f130fe536d63f286db0fee3a6c991918122da3c0c76d8d85263a17b49e55395a3421fc28c4ce871db54c0698091891b094fae783928f0fde4fac9ca927f054248ec3f38d631b694e563f287f30fde4e543f487ed1e0e4a3c3fa917525fa47943f5523b8fca1fcc783928f24754fae3f687e50fe61b6c9ca87e9084616f43f787f11e0e4a3c3fb875d0a2e1fac7fd81e127d645d468f927d0fea2d1c8b1914116ae506c8de85ed1b0a4004788541b8fe61fdc4f489610fca27fc7c587e908462f943ae8bb714e62bec85d8e1320ce386c70887f1251e1f9c4bb924f28364eeca21926d1d6a46f42f691a124f62de4a038b05146e) (ReplayFast.packedGroup 6 0xccc023921918ed41be57d90fb14e636e44bb94b913d23824833926328862c449cf94050ffa1f9c3f987fb0fde1fdc76383e31cba4be4789896307aa3ed4a1a8b57149628dc8c8913724da1fa43fc8e9320de2ee409481e116f22f2c9138afb21f629cc6dc8977297227a4704906724c6510c588939f0fee1fcca0287fd0fce3c4c4b187fb0fde3b1c1ea8fb5286a2d5c5258a37232244dc93687e90ff23a4c8378bb9025207845bc8bcb039a06cc94b918b22523dcc8db8fcd18b651b47058e671c0e3cda913d22702fe3ecc80b836322be4bec0c893c114ba2d1c816515fa10e44a48e3915f1f9a487464d8e0b1c3a4f9ca368e07216a399c8eb8ec127b6468a63bcc7702c54a5e57d90fb14e636e44bb94b913d23824833926328862c449cf94050ffa1f9c3f987fb0fde1fdc76383e31cba3c4c4b183d516ae292c51b9191226e49b437886610fd23ed43fc8e9320de2ee40948b7917964bec1dd93c1252e2d1c662948b22b6381ca598e0b0992263a662c977297227a4704906724c6510c662537581364dd27dac7ef1f6a4e8c3fb4fb59f6a1fcc3fd836b047a405a7dac7fb1b7243ec3f787e7280a371c76383e31f694b4e3fe91770ab2424a7dac7fd1cba12ac3fe86611cba129c7da4ec78ff6491c763817f03023eca6dcc7ef1b721fdc9d1900f0ff14e8ea0287fd0f3a19843fd920127464b4a6dcc7ef1b721fbc3fd809521f6079c85f9239030205fc8e283e3280a1ff465a90549b73403c3fc50bfa1ee42fa79bd1d71d823cdc86792a4a17f1fbc85f900f0ff142fe57d89ff0ff643ec3f78a37217e29cc7088db90fd227a493893031bf6510c93694050ffa415437e8bb90e121c1c3da87f320de198404a81e7009e36ac8078dc71d6a2d5c5e48b7923d20f5458889791e124e7c70494771b4e381c8eb8f3727aa433c73392a51d822f6c79e87231bad40b698a948aa6071fbc04a90fb0ff60f8c98181e7205a06049bc5201a4021ff28bbc7fd0caa45da65acfb3196948063ce92009d6b02540f3902d26060604a4a548b8ff64e7ca4591d71d6a378c7338c5b19da49847604cc5a8e62c449cf515b9d6a399c3fd8ec1254a469c5b38b6922b61ab46629297199650c46f14f57a8e6399c8d38f56a7571fec8ea943d0fda4eac1ec83e30ffa415437e87f7047a0dac80b4de3a7aa378a9d5d43d0ff608f47624de39cce508c6f18ec09c4b50f43fd823d0fca36442338e2527553b069d892b91d813d564bc89ff12c227a47c587e90fd63d543f64f57a1ba3d5c95292051b793b068698ec118d94386a2490e11eae36747d290d329ae408c8e652059f4a4ec486950098fca10748045165a2ca4812811d023177142fe6dc90bea01313ac71e50cfa34e4ce47cd90cea87350e499c8b5b201153666a48ff29f2728dc7c94f5f9ebe292c3f794d921de4bcaa36d46d2932475c6d491c31dd24c527aaca4b0fde25847aa87e525e63184a6c51d58fda1fec8ea9121223a1f9c3f783d913fe1f945388a4b249e25dc4b08cc11fd227a49478dd9146e47d2947d43d23aa44743f387ef0ff6448494783d90fca1fac66090f7176e1fdc5ab8f9d12c2493c4bb8f5f217629c489b906724c6510c4ff94bf1496435c97692ff07ae3a745a38f8116f252bc5e5938928e63ad4588942528464ce45ad92a51b5a4ec48708c751b3a40a486994d717b6474c7dc91cc9fd34584a1e4cc1a87a45843f451219ed250f2867cb472845435e7af90d6a7ab2d5c9ea4f55a1763d543f554d797be535a760cbdd1d81434e5ee94d6a7132c1c9c44c7597ca31d27abcbe51ead4f569ea90d29d6b3ad48695499a932433aa36d3d5219d4f6e9ed946c9a974f6c5a65439a8722d32693cf5f1a4d37ee6fd87ee99c7338c6a5511da3aa1fe43f587ef1c721fe488e87eb1ac64482930d261254947563f687fb287a47543fb836b0ff650f411e9016a3ab1ff48ea929d0fca33042a9943d0f3a1fec7f48703047a48bc80b87e926b2145ca7487fd0aa614bc7a854e9a48253a28eac7fb287a08f47624cc1a87a330494e87fb047a3b12660ccc10fe21fe43f287ef23aa3a7480787e6a3ab4754a1e4cc1a87a3304a2b500f8fd604a480754e98ffa4cfc7a854578fde1fc43fc87eb0252403ca1e87fd28ae1f943f38493260e3c0c3f694e90fde1fac5f2943d1f3a2d1c3f287fd28ae1f9c9348afd162229cc4b090bb13fe3d548338977297e493c84093bb28864e7ca398e1b1c22432c75a8bb70fee2de45e58a4b29b2503c5a58b5718ad53a691787e8a6eb06049134f518b7a1ff469884611ea1515ea1e91d58ff6090c3f883df1d893d7e7af87ea9d0f1f942de84230db63a1a630cc6123aa515aa1ec7ed0fe61f94a1e846d26ea1fa421194e920d23a143fd5069a9d21ff494e943d0fda1e7c3f993750fd241a43f38f07251a193c3f794a525521fe2a74d3750fe650f43f687e929d245d478387f1031a062c9bc51758ffa1fec3f287f3287a1fb49ba87e922ea16f42118eed25a24dac24e93591cbd4dd63f687e5287a11b43f986e31e0e4a349ba85b328f24da48bf928f0ff60f5c24f864b27d23b846d287f6a2ff45fc3f9943d0fda4dd4a3c87e50b6611b43718f07251a1fdc24f93e91b4b1eac6d25369a87a1fcc3f6937528f21f94783928d26d24a74714935f0fed4da6a1e87fd26ea))) (q (q (ReplayFast.packedGroup 6 0x49da927cdcd0fed3e2e4b090bb13d2384c8338e1b21ee1fec7e583d914e248fc57e8e1113fe3e2c3f587e9287a36c411e91d50fca1f9c4bb924f1ebe349c97f94471d1a14bc80b8ef324061fec3f2849f0fce1bc4296852f1aca46542d991d5287a4afc3f387e50b0e4fd499692f129b2453a95fd2bf272e352499790091fe53a3687b87fb1f960f643f2929d0fce1bc45db923f15fa475477c87e9287a36c424f85b31f3a3a34a5093f50b8e17142a892f1298644f49208b110eb61d5c8eb50098aca402489a54c3a53a43dc3fd83d90fca52842a7849f176e48fc57e91d51df21fa4a1e8db11f3a530c3ad87571622475e8eb942327721fec1eb8b7926724a94a5790d11cce4ae463a8e192052434c7b18eb116ae2d6aa61d0f70ff60f643f4929d0fca49047f98d65298635248ca523f8fd21f9491f852d1d0d3f2e3fd943d047a3b12978c7e70de21f94978849f23aa1cfc39e91351f963c6c20e85c722c951d66788cef0fca3c6ca3a4ccfa3aa1f9437f8701227a4e5c6b28ccea4ef258485d89e91c26419c70d8e1123aa3be4931944324da49dc73390dd18ea386481490d327624a948d3947316224e7a743c7e923aa3a1c67152038dfe480c89e529da53a3da4a1e50f7a1ee4eac3f850f7a3aa1ff42a990f724021fda87bd0f7287936b6a2391d7234e508c9528b5b1d6236b28d0d1a10fe243ec3f54dad9b5a51248dd8c7521a640a470cce19253a36728d0d1a10fd5338e6719036a343468474987fb047a48bc76387f70fde49c49d187f8a4e327a49388ec70fee1fec84a83d51d2608f47ce917715fa2edca0287fd1a2e371c3fa8b790fde2d1487d8a7302523c145e58b571f3651846e387f5280a1ff43fd8e93212a0f8c7828f9b16ae2f2c9388f9d22ee2bf47638bb70fee345c5bc8a4b168a43ec5398e9d12c6384c8339263288649b493b8e6716224e7ca3991a7254a3b048708bd917b63ac46d1875316b6332ca1191d723224c52a30c7e712f251847ea8e0920ce498c80b944324da49dc588939f28e6469c9528ec117b22f6ca208345256605d417a8f14a32328dc8c84f058fde3b1c9d187f6a12b425474951779d8e1fdc3f791770ff650143fe8e931d8e371c3fa87f7212a0f8c11e8f051cb645248bd86551cc61fa47368f2d1cde1c0c87f835b23ba424c68d8d0104c209943f391b11f0945de9d187f89d8f43dc7494ec18ff6399c7604e938fde3a4c3fc93a315f643ec53994050ff63b1c1f18dc70fea1fcc74987f90ffa19548bb855725a625e4a5c8f931c221fbc0f086d10ab23b6c9078a37217a4a3491c89e91c12498ca21926d0d8e429c7d48bb90fee2f245bc879f168a4acc5ab8b1128163e6c92f9277273e51447ab4ec78fde43ec7634e939b8e1fcca0287fd0ff63a4c8a493c30fe6371c74991490fea17c43f781290ff61b44a0287fd0caa1e7c87d924707c64ddc3f4875d1b8643fca0894e72621491e3f790fb1d8d4f0e9e187e9248e0f8c73152478fde078487d924723d605fca4a4e63839e371c3f78129280a1ff43fa865503c21e7c73187e728c202540278de924524722731c7fd1cc63972749d4050ffa371c3fa87f30caa1fbc3fd8e9307c64a442ab85592126403c3f352919b8e1fd43f787f70ff63a4c1f18129280a1ff43cf91772522421c8fb53778ff6073c9bb93b726ea3eca749c7ef21f63b1aa4ac09b29294f0e3f987f50caa3cb476d93c29b8f371c74987ef03c236e43f394050ffa3ed40e7930721f61fec3f78fb5039e4dd41f1924702fe5252983ce631cba4c1c3f98f03245d398e25584a71cc634c27dac7fb21f63ed43fc87ef1f4242541e783d507c63e7411e8a731b7225dca5c89e91c12419c9319443226e4cfc57e926d21ee2edc17587e90fce1bc4a0287fd0cc23a4c525812903c22f2c80b8ef316ae2c449cf8e99251a44a4a0287fd0ab2155c58887fb06ca2bf44f48e090fd2145c3ce8b7921f629cc1dd93e528de1c0c87f920d19f6340c94192410abe258c51b931314be387498a90b523ae37049ed90cf27aa352ca1c90d91a2144a689493432556402c7a994671cf6329c7328d830d2649543be90449d331fec7d08fb50ff23a4c3f78e99212a0f8ca0287fd0cc21e7409481e11e164a448e49087238e499ca338ca29a232d6c68890e0a67f3e8487b8e930fd2145c6dc87e7280a1fbc3ae933f24213e866dc8e930fd2145ca0287ef0fce1fcc3ae8fa1267e48463fe879d1cba12ac2538d310aae484299fc7fb21f60f8c923817f030252527d0c7fb1f6a1fe4a0287fd0cc23a4c3ce87ef025236e43f390fb1d8e0f8c7d08e5d094e34c487f933f27ca4aec9654e938ff61fbc3fb8e93276e43ec0e793751f664dda749c7f721ee2d5c5258db912ee27a470490fb280a1ff43fd87e70fde1fcc51b919114e652e48339263288644dc57d926d0cc21fa47da87f90fee3a4c5dc8b79179650d47638f1307c6258c72e84a7162241bc2ab9093168e522c70393152752382a837d06f162236e43f394050ffa1fcc3fd90fb0fde1fdc76383e31cba129c97c8fb50ff219847d08f1312c60f545ab8a7312ee52e44f48e0920ce498ca21913715f649b437887e91d262ee40f08b79179601b40c09375039a462c97d9297270a155c99f90931a9a2d1c349948b09923e7c703518b8ff204a48c591291ee6) (ReplayFast.packedGroup 3 0x1b7c36791950b8e17149448d4924d53eee6778ceb1f761fec1ec8a7112c242ec4f48e1320ce386c7089263288649b4a1e8f9d16224e7ca3990d107ae2de4a578f5516ae36b27e7ccf119d633bc3f2849f1f9e4fd49454ca1a1ee1feca1e87f706d6082c1d78ca11c4933866708ce925b54a2e3f287e70de24a2a762d43d0ff608f47624ee78cc63b9a927d24f22c250f2927c7fb0fd2493c3fa8f890fd5493e3f487fb249e3e243f5524f8fde2d1ca1e924f287a373487b87fb1f961faca1e83d1079608f47c5804f03d2405c72b8f1106ca326c5e487fb287a43dc7e58bb7247e2bf41eb8b7907b229c4a578f9d16ae)) (q (ReplayFast.packedGroup 2 0x37da94ed29d0ff643dc76287e5093e493c77383d90fd233848ea8ef90fca127c9278cef19d633c43f5945d25162f24a1e87fb21ee3b14a658b470fd239c457e83d91dce119c2d9929d1f7613a471e8417199e4b6c6b290f7287a1fec6d8924f1ce21f94233849f0b6608f48ea84e922da1bc4a3a8eeb21fa) (q (ReplayFast.packedGroup 1 0x1b54325912f20b6516c78093af1e42459c318934b0fed4586a1e91610fde493c3f58fcf0fca16cc24f90f70fd239c4650943d253a335c6b181e91c72) (ReplayFast.packedGroup 0 0x1fb48d0916127561fc28b0d1610fca493c2338d91287a1fec11e87f50d4a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008804000004040000000000000004004004080000010040000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008804000004040000000000000004004004080000010040000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008804000004040000000000000004004004080000010040000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [42, 52, 79, 86, 98, 110, 174, 182, 206, 215, 219, 234] 0x40008804000004040000000000000004004004080000010040000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 21 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 43 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 49 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 55 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 54) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 54 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
