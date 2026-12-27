import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1be35c6785f)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10de14426))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1f22e45b899) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1c22844f89d) (leaf 0x14167b284))) (.fork (.fork (leaf 0xd219422825) (leaf 0xdd5b324a)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1181e9)) (.fork (leaf 0x1722644a889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xc0d7a2f2)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x6b056)) (.fork (leaf 0x15e2ac5388f) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xf61cc31833) (leaf 0x12d82a)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1d239462865)) (.fork (leaf 0x16626c49883) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1de3ac738e3)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x14c691520))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xe75c738c)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1de3ac738cf)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13666527e))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x122814)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xbe16c0f81b)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x14f86e))) (.fork (.fork (leaf 0xfe1ec3985b) (leaf 0x1035ff260)) (leaf 0x1be3746d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 12 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(bitC h 51 1 5 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 4 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 15 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 61 [63, 57, 45] (by decide)),(inc h 23 6 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1e6394718c3)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x17e2ec5589b) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xe2dbe24e)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1b627c4d893) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xc7d8830e)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x19222424809)) (.fork (leaf 0x1762dc598a3) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xf21d439855) (leaf 0x12f8ae)) (leaf 0x3786c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ae2644b893) (leaf 0x1398c2))) (.fork (.fork (leaf 0xb615429813) (leaf 0xb7d68236)) (leaf 0x1161bf))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1021c43786d) (leaf 0xee5d53a8)) (leaf 0x1ba35469855)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ea3cc69873)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x10aa13) (leaf 0x124818)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0xea1942a845)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x152874))) (.fork (.fork (leaf 0x18628c41803) (leaf 0x10960b264)) (leaf 0x1fa3746a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 14 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(prev h 6 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 2 2 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(prev h 17 6 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 11 0 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(inc h 25 4 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19e2444788b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1722d44c839) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1111f5)) (.fork (leaf 0x1c22844e891) (leaf 0x143856))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xdfdb836e)) (leaf 0x1be33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d638c5586b)) (.fork (leaf 0x1b627c4e89b) (leaf 0x12be50278))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xc4581300)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0xfb5ef25c)) (leaf 0x1be35c69897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1d239c718a7)) (.fork (leaf 0x16a25449815) (leaf 0x138840))) (.fork (.fork (leaf 0xc214426849) (leaf 0x11a804)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1722a453889) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0xeadce252)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1de39c6786f)) (.fork (leaf 0x17e2844f88f) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x123816)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0xde1ac1782b)) (.fork (leaf 0x1722dc53837) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x105e04406)) (leaf 0x1ba36c6a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(bitC h 57 1 2 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 13 5 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(prev h 5 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 21 4 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 16 6 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 24 4 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1e63ac718c3)) (.fork (leaf 0x16224447889) (leaf 0x13683c))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1ee39c6b8c7)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x128820)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x10f1ed)) (.fork (leaf 0x1ba2844e89b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xcbd9031e)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x420740c815)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x168eca592))) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x1005f93f0)) (leaf 0x1c23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1ae27c4b817) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xbcd722e2)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x4e01c)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0xf25dd256)) (leaf 0x1ea3746a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xd219431825) (leaf 0x12589a)) (leaf 0x1a23344684d))) (.fork (.fork (.fork (leaf 0xd214424809) (leaf 0xf61cc2d853)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x154878))) (.fork (.fork (leaf 0x13623445883) (leaf 0x133836)) (leaf 0x1c237c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 7 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(prev h 22 7 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 3 5 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(inc h 18 7 (by decide))⟩,(up h 106 [110, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x116a2b)) (.fork (leaf 0x10f18d) (leaf 0x1348b8))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1be35c4f897)) (.fork (leaf 0x1822e45a839) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1822844e899) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xdedb624c)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1de3ac658ab)) (.fork (leaf 0x1b22e44c889) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xc2d7e23c)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x610a212422843084)) (.fork (leaf 0x15e29c4782f) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0xf8dea25a)) (leaf 0x1ee3646b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1da39452865)) (.fork (leaf 0x1aa2644a893) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xb1d5c2b6)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1161a7) (leaf 0x14d693524))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x1298a2)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1de3ac678af)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xd1d9c244)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0xda19416825)) (.fork (leaf 0x17e2e45b897) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1021fc3d86f) (leaf 0x131832)) (leaf 0x3e86f0dc1b63486509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(conC h 10 (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 13 3 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 5 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(inc h 20 6 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 0 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 9 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1d639c718a3)) (.fork (leaf 0x11518f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ba354668c5)) (leaf 0x1f62ec598ab))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ee35c5b877)) (.fork (leaf 0x10e1a5) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xe3dc024e)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13e84c))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xc9d8c240)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xda1341680d)) (.fork (leaf 0x1e62ec598a3) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0xff5f725e)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1d239c728a9)) (.fork (leaf 0x16e27c4b893) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xb9d6c236)) (leaf 0x2023045c8a1))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x5)) (.fork (leaf 0x1d62bc558a3) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1021c434851) (leaf 0xf05d9256)) (leaf 0x1ba3646a855)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x17e27c4781f) (leaf 0x141852))) (.fork (.fork (leaf 0xe619431843) (leaf 0xd8daa248)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0xf61ac2d84b)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x153876))) (.fork (.fork (leaf 0x15226444809) (leaf 0x10a60d264)) (leaf 0x3b83f0700dd1b43506605c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 14 6 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 7 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 22 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 2 6 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(inc h 18 3 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 11 5 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(inc h 25 6 (by decide))⟩,(low h 110 [109, 112, 106, 102, 126, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ce394718a3)) (.fork (leaf 0x19e2bc4788b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1da3ac568ab)) (.fork (leaf 0x17e2f45d8ab) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x14e29451883) (leaf 0x144e82502))) (.fork (.fork (leaf 0xe21a432849) (leaf 0xe0dba372)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1762744d88b) (leaf 0x12de54278))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xc658523e)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x18620c21803)) (.fork (leaf 0x1762d459893) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xfc5f13e0)) (leaf 0x3d86f0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xb5d64234)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1d22c454889) (leaf 0x1478de))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0xecdd2254)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x2023c4748d1)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xd55a3246)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x1722dc1c837)) (.fork (leaf 0x17e2dc53837) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x14622c41803) (leaf 0x10760740c)) (leaf 0x1c23746a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 93 [94, 95, 85] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(prev h 13 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(inc h 6 3 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 21 6 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 1 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 17 3 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 10 5 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(prev h 24 7 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1a224446889) (leaf 0x11762744c))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1b235c6a8d3)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2023e4748b9)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0xe65c5388)) (leaf 0x1e234467851)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1e23bc758e7)) (.fork (leaf 0x13a26c4681d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xcdd94242)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x13e25c0f817)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x1025fd260)) (leaf 0x1f23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x13225c4a889) (leaf 0x125e44486))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x11d88a)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x5b036)) (.fork (leaf 0x1d62ec5582b) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xf61dc39863) (leaf 0xf45e1258)) (leaf 0x1aa3144a855)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xdc5b124a)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023e440879)) (.fork (leaf 0x1822e45b8a9) (leaf 0x15587a))) (.fork (.fork (leaf 0x15626c45883) (leaf 0x10ce12422)) (leaf 0x1be36c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(prev h 15 4 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 8 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(inc h 23 4 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 57 [59, 61, 49] (by decide)),(inc h 19 4 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 12 5 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 69 [65, 77, 85] (by decide)),(prev h 26 4 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1be35c4f85f)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x10e615428))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ba3544e895)) (.fork (leaf 0x1822e45a8a9) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x14227c4c821) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x12681c)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1722844c889) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x11e80c)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x79072)) (.fork (leaf 0x15e2ac4782f) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xf61cc29833) (leaf 0xf7de825a)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ea3b472865)) (.fork (leaf 0x13a2644a893) (leaf 0x1378be))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xb0d5a2b2)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1111a7) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xe7dc838e)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1de3ac7386f)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xd0d9a244)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0x1422741081d)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1f61ec3985b) (leaf 0x103e00260)) (leaf 0x1ba36c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 57 [61, 41, 25] (by decide)),(inc h 20 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 0 2 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 15 7 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 9 3 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 61 [57, 45, 125] (by decide)),(inc h 23 7 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1e63ac738e3)) (.fork (leaf 0x11018f) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x17e2ec5b8b3)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ca2d452825) (leaf 0x146685508))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xe35bf24e)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x120810)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xba1340e80d)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xfa1d439855) (leaf 0xfedf625e)) (leaf 0x3d86f0d81ae34863096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xe615429843) (leaf 0xb8d6a236)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x2023fc60881)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1021c437851) (leaf 0x12b826)) (leaf 0x1ea3746c8d5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e638c69873)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13be70280))) (.fork (.fork (leaf 0x10218428821) (leaf 0xd7da8248)) (leaf 0x1da344668c5))) (.fork (.fork (.fork (leaf 0x109147) (leaf 0xba16c2684b)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x15224444809) (leaf 0x109e0c264)) (leaf 0x1fa3746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 14 5 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 22 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 2 4 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 11 3 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩,⟨⟨⟨(bitC h 34 0 4 (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(inc h 25 5 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e639c728e3)) (.fork (leaf 0x19e2bc4888f) (leaf 0x11161b268))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x3703e0600b916c2a04c038) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1822844e821) (leaf 0x144681286))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe05b9370)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1d632c5586b)) (.fork (leaf 0x1762744d893) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x11f80e)) (leaf 0x10e1c5))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x12620c09803)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0xfbdf025c)) (leaf 0x1be35c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1aa2744c895) (leaf 0x11de34270))) (.fork (.fork (leaf 0xc214426811) (leaf 0xb4d62234)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x10ea1b)) (.fork (leaf 0x1722a452889) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x12a824)) (leaf 0x1b635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x2023c4768e9)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1408d0))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xd45a1246)) (leaf 0x1d636c678cb))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x1622bc1882f)) (.fork (leaf 0x17e2dc53897) (leaf 0x151872))) (.fork (.fork (leaf 0x2022043c841) (leaf 0x106e06262)) (leaf 0x1ba36c6689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 92 [91, 96, 84, 76, 124, 28] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 13 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 6 0 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 21 5 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 1 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 10 3 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 64 [60, 32, 128] (by decide)),(inc h 24 6 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ca38c52865)) (.fork (leaf 0x14224446889) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1da3ac668cb)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xe5dc4250)) (leaf 0x1c234467851)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1161ed)) (.fork (leaf 0x1ba2744d895) (leaf 0x133e604be))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x121892)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x13a2540e815)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x106a0b) (leaf 0x1308b0)) (leaf 0x1b235c64859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1d239c64869)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x125643484))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xbdd742e6)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x5702e)) (.fork (leaf 0x1d62ec558a3) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xea1cc29833) (leaf 0x12c8a8)) (leaf 0x1ea3746a855)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xdbdb024a)) (leaf 0x1da3346288d))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0xea1cc32863)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x15623c45883) (leaf 0x10c611266)) (leaf 0x1be36c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 15 3 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(conC h 2 (by decide)),(pinD h 23 1 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 3 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 12 4 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(inc h 26 3 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2023846e8d1)) (.fork (leaf 0x11518d) (leaf 0x110619268))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x14227c4e89b)) (.fork (leaf 0x1722d454839) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x1422744c821) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xdf5b736c)) (leaf 0x1be33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d638c658ab)) (.fork (leaf 0x13e2744d893) (leaf 0x13c848))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xc357f2fc)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x640a813024043084)) (.fork (leaf 0x1622bc56831) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x12e8ac)) (leaf 0x1be3646b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1aa2744a893) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xb2d5e2ba)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f63cc758db)) (.fork (leaf 0x15229c52889) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0xe9dcc252)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1fe3bc738af)) (.fork (leaf 0x14227c4b88f) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xd259d338)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x7e0dc17827)) (.fork (leaf 0x17e2e45b837) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1021fc3b86f) (leaf 0x105603262)) (leaf 0x1c23746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 13 4 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(prev h 5 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 0 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(inc h 16 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 9 6 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 63 [64, 59, 55] (by decide)),(inc h 24 3 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1e639c718c3)) (.fork (leaf 0x12223c46889) (leaf 0x11562326a))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1be35c678c7)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1111f7)) (.fork (leaf 0x1161a5) (leaf 0x148689510))) (.fork (.fork (leaf 0xf61bc35863) (leaf 0xe45c124e)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x10d19b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xcad8e240)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1722d459895) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0xffdf825e)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13a844))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xbbd702de)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x7)) (.fork (leaf 0x1d62ec578ab) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xf61d439863) (leaf 0xf15db256)) (leaf 0x1b235462895)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13d673282))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xd9dac248)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0xb212422809) (leaf 0xba16c2a853)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1922a444809) (leaf 0x10ae0e264)) (leaf 0x1c237c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(bitC h 58 1 2 (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 14 7 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 7 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 22 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 3 3 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 49] (by decide)),(inc h 18 5 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 11 7 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(inc h 25 7 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d6394718c3)) (.fork (leaf 0x19e27c4780f) (leaf 0x13583a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x1f62f45d89b) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x145683504))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x12789e)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1762744d81b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xc758723e)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1322240c809)) (.fork (leaf 0x1762d459833) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0xfcdf23e2)) (leaf 0x3d86c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1aa2d44a815) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xb615429843) (leaf 0xb6d66234)) (leaf 0x1121bf))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x2023fc7b8df)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x10616f) (leaf 0xeddd4254)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1ee3d479873)) (.fork (leaf 0x13e26c4781f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xd5da4346)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0x18a19426845) (leaf 0xba15426845)) (.fork (leaf 0x17e2dc4b837) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x14624c41803) (leaf 0x1328b4)) (leaf 0x1ba3546689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 6 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 21 7 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 1 7 (by decide))⟩,(bitC h 30 1 2 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(bitC h 54 0 2 (by decide)),(inc h 17 5 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 10 6 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1da3a472865)) (.fork (leaf 0x13625449883) (leaf 0x117e2844e))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1d239c728e3)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0xe6dc638a)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1e23bc738cf)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xced96242)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x1021041f831) (leaf 0xba16c0e81b)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1021e42c839) (leaf 0x102dfe260)) (leaf 0x1b235464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1101e9)) (.fork (leaf 0x1b22644b889) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xbfd782ee)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x6604c)) (.fork (leaf 0x1da2b45282d) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0xf55e3258)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x14227c4e891) (leaf 0x1428d4))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xdcdb224a)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0xb613425843) (leaf 0x2023fc4087f)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x10d613424)) (leaf 0x1fe37c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(prev h 15 5 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 8 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 60 [64, 44, 28] (by decide)),(inc h 23 5 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 4 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(inc h 19 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 12 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(prev h 26 5 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19a2744680d) (leaf 0x10e615266))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x17a2d44e895)) (.fork (leaf 0x1722dc4c839) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x14227c4e821) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0xdd5b3364)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1b22644a889) (leaf 0x128649276))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xc157b2f4)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x73066)) (.fork (leaf 0x15e2ac5382f) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0xf75e725a)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13783e))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1ee3cc738e3)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x10d1a7) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xe7dc8250)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1de3ac738af)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x122894)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x13e26c0f81b)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xf61cc3585b) (leaf 0x1035ff3fc)) (leaf 0x1ba36c6985b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(prev h 12 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 4 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(inc h 20 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 15 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 61 [57, 53, 45] (by decide)),(prev h 23 6 (by decide))⟩,(up h 109 [110, 105, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1e6394718a3)) (.fork (leaf 0x10d18f) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x146685286))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xe2dbe37a)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x17627c4d88b) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xc8589310)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1762dc59893) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xfa1d439865) (leaf 0xfe5f525e)) (leaf 0x3d86f0d81ae34863056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1e23a4738e5)) (.fork (leaf 0x16e27c4c897) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xb8569236)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d62b4558a3) (leaf 0x148860))) (.fork (.fork (leaf 0x1021c437869) (leaf 0xeedd63aa)) (leaf 0x1ba3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ee3cc69873)) (.fork (leaf 0x13e25c4781f) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x124898)) (leaf 0x1ba344668c5))) (.fork (.fork (.fork (leaf 0x28c3183305609c12023806) (leaf 0xa213c2684b)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1528f4))) (.fork (.fork (leaf 0x13224444809) (leaf 0x10960b414)) (leaf 0x1ba3544e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 14 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 6 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 22 3 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 2 3 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(prev h 17 7 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩,⟨⟨⟨(low h 35 [36, 39, 43, 51, 3, 99] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(prev h 25 4 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1d639c728e3)) (.fork (leaf 0x19e27c4888f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1f22e45a839) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f23dc798e7)) (.fork (leaf 0x14227448821) (leaf 0x1438d6))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe05b924c)) (leaf 0x1de33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1f63ac5586b)) (.fork (leaf 0x13e2744d81b) (leaf 0x12c651278))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0xc4d82302)) (leaf 0x3883906a0cc19031442044))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x11620c05803)) (.fork (leaf 0x16e2d459893) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0xfb5ef3dc)) (leaf 0x1ee35c69897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1de3a4738a7)) (.fork (leaf 0x16a2744c895) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xb4561234)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1d22a453889) (leaf 0x15069928c))) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0xeb5cf252)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x114a27)) (.fork (leaf 0x14227c4781f) (leaf 0x140850))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x123896)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x1622b41882d)) (.fork (leaf 0x1ee2e45b897) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x2022043c871) (leaf 0x106605262)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 13 6 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(prev h 5 7 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 21 4 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 1 2 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(inc h 16 7 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 64 [60, 56, 128] (by decide)),(inc h 24 5 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1a224447889) (leaf 0x1368bc))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1a233c668cb)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x1288a0)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1121ed)) (.fork (leaf 0x13a26c4a88d) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x121812)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0xba1540e815)) (.fork (leaf 0x1722d452895) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x130830)) (leaf 0x1c23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1f23a473869)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x125643274))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xbd5732e4)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x4f01e)) (.fork (leaf 0x1d62bc5582b) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1e61d439863) (leaf 0x12c828)) (leaf 0x1ba35462855)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13e675282))) (.fork (.fork (leaf 0xda19431845) (leaf 0xdb5af24a)) (leaf 0x1da374668c5))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0x20238440861)) (.fork (leaf 0x1722dc5a899) (leaf 0x1548f8))) (.fork (.fork (leaf 0x13623c45883) (leaf 0x1338b6)) (leaf 0x1c237c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 3 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(inc h 12 3 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2023846f8d9)) (.fork (leaf 0x11218d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ea3545a875)) (.fork (leaf 0x1c22844e899) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xdf5b724c)) (leaf 0x1a233c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1de3ac5586b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xc357f23c)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x2402803004003004)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14b866))) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0xf95eb25a)) (leaf 0x1ee37c6c8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ea39462865)) (.fork (leaf 0x16a2744a893) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xb255d2b8)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1171a7) (leaf 0x14685c))) (.fork (.fork (leaf 0xda1942682d) (leaf 0xe95cb252)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x14227c4d897) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xd1d9c336)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0x15a29416825)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x150870))) (.fork (.fork (leaf 0x1021fc3d85f) (leaf 0x1318b2)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 13 4 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 5 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(inc h 20 7 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 0 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(bitC h 18 1 5 (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 16 3 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 9 5 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1d639c71863)) (.fork (leaf 0x11718f) (leaf 0x114e22442))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1ea3946a8c5)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3ec3f87c0f71e43585b076)) (.fork (leaf 0x1111a5) (leaf 0x148689288))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0xe3dc037e)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xca58d240)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1e62ec59893) (leaf 0x14d86a))) (.fork (.fork (leaf 0xf21d432855) (leaf 0xff5f73ec)) (leaf 0x1f23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1d239c72869)) (.fork (leaf 0x1ae27c4b893) (leaf 0x12363f272))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xba56d236)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x85)) (.fork (leaf 0x1762bc5588b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xf61dc3a873) (leaf 0xf0dda256)) (leaf 0x1ea3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1be27c4781f) (leaf 0x1418d2))) (.fork (.fork (leaf 0xe619431823) (leaf 0xd95ab248)) (leaf 0x1ba3446684d))) (.fork (.fork (.fork (leaf 0xa212422809) (leaf 0x1a233c2884f)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1538f6))) (.fork (.fork (leaf 0x19226444809) (leaf 0x10a60d418)) (leaf 0x10e1dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 123 [124, 121, 127, 107, 91, 59] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(prev h 14 6 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 7 4 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(prev h 22 5 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 2 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 61] (by decide)),(inc h 18 4 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 11 6 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(prev h 25 6 (by decide))⟩,(bitC h 45 1 0 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e63ac728e3)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x17e2ec578ab)) (.fork (leaf 0x17a2ec5589b) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x15629c51883) (leaf 0x145683286))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x12781e)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xc6d8623e)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x12222408809)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14c868))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xfcdf225c)) (leaf 0x3d86f0d81ae3184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x16a2744a815) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xb6565234)) (leaf 0x37c3f8600bf16c2b84f03e))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1d22e454889) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0xed5d3254)) (leaf 0x1e635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1be27c4d897) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xd5da4246)) (leaf 0x1d633c6584b))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0x20230440841)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x18622c41803) (leaf 0x132834)) (leaf 0x1c23746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 6 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 21 7 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 1 6 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 17 4 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 10 6 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1a228448889) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1ee3cc6b8d3)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1458da))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0xe6dc6250)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1ba2744d81d) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xce595242)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x4207c0e81b)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1021e434859) (leaf 0x1025fd3f8)) (leaf 0x1b235c4c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x10e1e9)) (.fork (leaf 0x1422644b889) (leaf 0x126645274))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xbf57723a)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x5d03a)) (.fork (leaf 0x1da2b45288d) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0xf4de2258)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x14227c4e899) (leaf 0x142854))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xdc5b1360)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023f44087d)) (.fork (leaf 0x1822e45b899) (leaf 0x1558fa))) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x10d613266)) (leaf 0x1be36c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 15 5 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 8 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 60 [64, 52, 44] (by decide)),(prev h 23 4 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 4 3 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(inc h 19 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(prev h 12 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(inc h 26 5 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fe37c6789f)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x134838))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ea3545a895)) (.fork (leaf 0x1822e45a899) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x14227c48821) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x12689c)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1b22844c889) (leaf 0x12964b276))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x11e88c)) (leaf 0x1ca31461845))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x2102202402803004)) (.fork (leaf 0x17e2bc5382f) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0xf85e925a)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1da39462865)) (.fork (leaf 0x16a2644a893) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xb155b2b4)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1131a7) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x129822)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13766727e))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xd159b244)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x14227c1081f)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x103e003fe)) (leaf 0x1b634c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(inc h 20 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 0 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 9 4 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 23 7 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1d639c718c3)) (.fork (leaf 0x11218f) (leaf 0x114621440))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1f63cc5d8b3)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ee39c6b877)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x144858))) (.fork (.fork (leaf 0xde1b43584b) (leaf 0xe35bf37c)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x120890)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x13a2340e80d)) (.fork (leaf 0x1e62dc59893) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xea1cc32855) (leaf 0xfedf63ea)) (leaf 0x1c23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1d239c728c9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x12263d272))) (.fork (.fork (leaf 0xe615429813) (leaf 0xb956b236)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2023e460881)) (.fork (leaf 0x1762bc558a3) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1021c436869) (leaf 0x12b8a6)) (leaf 0x1ba3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13be704de))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xd85a9248)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0xa212423809) (leaf 0xbe16c2784b)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x19224444809) (leaf 0x109e0c416)) (leaf 0x1ba3344e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(prev h 14 5 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(prev h 22 4 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 2 5 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 11 4 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(prev h 25 5 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ce394718c3)) (.fork (leaf 0x19e27c4788b) (leaf 0x11161b434))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x10e1b9) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1c22844e821) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe0dba24c)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1b62744d893) (leaf 0x12d653278))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x11f88e)) (leaf 0x1151c5))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x14620c11803)) (.fork (leaf 0x1762d4598a3) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xfbdf03de)) (leaf 0x1ee37c6b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xb5563234)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x110a1f)) (.fork (leaf 0x1d22a452889) (leaf 0x14785e))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x12a8a4)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x2023c4768d1)) (.fork (leaf 0x17e2844f81f) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xd4da2246)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x1518f2))) (.fork (.fork (leaf 0x12622c41803) (leaf 0x107607262)) (leaf 0x1fa3746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(bitC h 27 1 0 (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 13 7 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(pinD h 6 1 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 21 5 (by decide))⟩,(up h 107 [111, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 1 4 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 10 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 24 7 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x16224446889) (leaf 0x11762726c))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1be36c678cb)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0xe65c5250)) (leaf 0x1e234467891)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1181ed)) (.fork (leaf 0x13a26c4a81d) (leaf 0x13466127c))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xcd593242)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ea2f45a895) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1021e43b869) (leaf 0x101dfc260)) (leaf 0x1f23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1d239c54869)) (.fork (leaf 0x115197) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11d80a)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x5a034)) (.fork (leaf 0x1d62ec5588b) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1e61d439833) (leaf 0xf3de0258)) (leaf 0x1ea35462855)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xdbdb035e)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023c440871)) (.fork (leaf 0x1722dc5a839) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x19623c45883) (leaf 0x10ce12266)) (leaf 0x1fe37c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 15 4 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 8 3 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 90 [94, 74, 122] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 60 [59, 64, 52] (by decide)),(inc h 23 3 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(inc h 19 3 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(prev h 12 4 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 69 [71, 65, 101] (by decide)),(inc h 26 4 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x202384688a1)) (.fork (leaf 0x13e2444788b) (leaf 0x110619430))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1f22e45a899) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x10e1f5)) (.fork (leaf 0x1822844e891) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xdfdb824c)) (leaf 0x19e32c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d638c6586b)) (.fork (leaf 0x17627c4e89b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xc3d802fe)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0xfadee25c)) (leaf 0x1ee3646b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xc214427811) (leaf 0xb355f2bc)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1622a453889) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0xea5cd252)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1de39c678af)) (.fork (leaf 0x1be2844f897) (leaf 0x13866927e))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xd2d9e33a)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x620bc1682b)) (.fork (leaf 0x1722dc53897) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1021fc3785f) (leaf 0x105e04262)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 13 5 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 5 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 21 3 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 0 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 16 5 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 9 7 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 63 [64, 55, 47] (by decide)),(inc h 24 4 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e639c718a3)) (.fork (leaf 0x14224447889) (leaf 0x115623444))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1de39c678c7)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x112a23)) (.fork (leaf 0x1171a5) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0xe45c1380)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x10e1ed)) (.fork (leaf 0x1422744d895) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xcb58f240)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xde13c1780f)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xf21dc39837) (leaf 0xffdf83ee)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1e23a473869)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xbc5712e0)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x87)) (.fork (leaf 0x1762bc5582b) (leaf 0x149862))) (.fork (.fork (leaf 0xf61d439833) (leaf 0xf1ddc256)) (leaf 0x1b235462855)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13de74282))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x12581a)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0xb214424809) (leaf 0xea1cc2a853)) (.fork (leaf 0x1822e45b8b5) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x11e23445883) (leaf 0x10ae0e41a)) (leaf 0x1c237c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(conC h 8 (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(prev h 14 7 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 7 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(prev h 22 6 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(prev h 3 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 25] (by decide)),(inc h 18 6 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(prev h 25 7 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d6394718a3)) (.fork (leaf 0x19e2bc4780f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x17e2ec598ab) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x145e84286))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xe25bd24e)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1da3ac728cd)) (.fork (leaf 0x17627c4d893) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xc758730c)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x15222414809)) (.fork (leaf 0x1e62d459893) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xf21d439865) (leaf 0x12f82e)) (leaf 0x3d86f0d81ae3484b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x16e2644b893) (leaf 0x139842))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x11b806)) (leaf 0x1141bf))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1762bc568ab) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x10a16f) (leaf 0xee5d5254)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1be27c4d81f) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xd65a5348)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0xda19426845)) (.fork (leaf 0x16e29c4b837) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x18624c41803) (leaf 0x108e0a264)) (leaf 0x1ba3546685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 93 [95, 89, 85] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 14 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(prev h 6 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 2 0 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(bitC h 54 0 4 (by decide)),(inc h 17 6 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(prev h 10 7 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 25 3 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1d2394628a5)) (.fork (leaf 0x13625c49883) (leaf 0x11862926c))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1ea3cc728e3)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe75c7250)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13f84e))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xcf597242)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x1021041c821) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xfa1ec3985b) (leaf 0x102dfe3fa)) (leaf 0x1b23544c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1161e9)) (.fork (leaf 0x1422644a889) (leaf 0x13b846))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xc05792f0)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x6a054)) (.fork (leaf 0x1da2b44682d) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0xf5de4258)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1822844f89d) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xdcdb2362)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1722dc54839) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x19a2b44888d) (leaf 0x10de14266)) (leaf 0x1be35c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 15 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 8 7 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 61 [62, 57, 45] (by decide)),(prev h 23 5 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(bitC h 51 1 4 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 4 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(inc h 19 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(prev h 12 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 70 [72, 86, 102] (by decide)),(inc h 26 6 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e145a84fe19f0a2d3a7efcf8516993f767c28b4a9fb73ea45a14fd99f222baa7ebcf9115d13f567c88ae69fa73e445724fd19f3a2b227cbcf9715713f3e7cb8ab69f333e645554f8d9f322aa27d1ca9b1f463e345464fcd9f462a227e5c96b0d253f264b585269f8f25bc23a4fc592de10827e1c96b080d3f064b584049f7f25b40f14fbd9306246c7ddc6a910a93ee615d82a89ceb39d47af4fb79ed2113c3a484429f6b038c4b94fb398be3db46304fb182b625d27d7c96d1f1e046a7d6c07b00e93eae41888331ec1392e4be821f1c96089a76acac115863e2622d89769f0711c44c04f85968e3dac5a44f9396ca2d9c7c7cf8f0a7a260a7c7c975023225e429f89829f172d544e58b569f0f2dcc7b98b749f2b12744bd4fa796662cc458289c5160d3e8658d80d716393ea67d48b2d16362c747cd8fa91f3e3e445968fa115b62bac57e8fa91f223e745968fa1165e2c4c58a8b05160e2be45748fa715b13e6e57789c315e13e8658e8b1b15a226e45694fa99f523e847c88aed1f3e2b7c7cd8acf1f2e2afc7ca8f871f163e3c7c98f851f06388470f8a4e9f073e0c52e4f859f0a29aa7c9cf9314e93e3e7c78a829f173e2c5494f879f0e2a8a7cacf9515613e867c88f9f1f3a3e5c7cc8b0116062bbc5788aeb15b62b745688ad315962ae45558fa11f1a3e245458a8d150e29ec76a8a789f432a6c54a8a9701b63e827d4cf911f3e3e7458b8b19160a2c1c7d28afd15d62b747d3cac9158226d45614fa5960e2c1457789bf15e13e8e7d18a771ece29e27d1cf8914f53e8626c89729f232b847b88ae29f3f3e747cd8acc9f3b3e747cf8f911f1a3e2454e8a9f152e2a2c5468a8714f63b4c53c4f9f9f322ab27cecf9715753e6e7cd8f991f2a2aba7cdcf9715793e665528f6f154d3e5e5598f6915693e567c38f9115413e1e7c58f8715213e2e7c78f8b15013e3e7c98f8f14e53e4e7c98f951c3e38745264f959f06296a7c9cf8514d13e467c38f8d151d3e1e7c58f8714fd3e2e7c78f8b14e13e3e7c78f911c3a386c5254f919f0629627c7cf8514cd3e367c38f8914f93e1e7c58f8714dd3e2e7c58f8d1c3638645244f8d9f06295a7c5cf8514c93e267c38a6d1f123e2c70b8e1514893e2e7c18a529f133e145304f879f0e3e2470c8e17148d3e267c18a549f0f298c7c2c96d14bd3e0e4b48a509f0300244fe800a9eff00244fd800a9efb00244fc800a9ef700244fb800a9ef300244f9800a9eef00244ed800a9eeb00144d080069ee700144cf80069ee300144ce80069edf00144cd80069edb00044cc80029ed700044cb80029ed300044ca80029ecf00044c980029ecb25bc4b5898c9ec725b44b4898a9ec325ac4b789889ebf25a44b689869ebb002c4b380089eb7002c4b280089eb325840054f5792be002a7aac95d00153d4e4ac800a9ea324e40054f4f926e002a7a6c93500153d2e499800a9e9324c40054f4791b2002a7a2c8d700153d0e46a800a9e83203c0054f3f901a002a79ec80b00153cee35d80069e731ae40034f378d6e001a79ac6b5000d3cce35980069e631ac40034f2f8d5e001a796c6ad000d3cae33b80029e5319d40014f278ce6000a792c67100053c8e33780029e4319b40014f1f8cd2002a78ec66700153c6e332800a9e33156c0034f178ab2001a78ac557000d3c4e2aa80069e23154c0034f0f8aa2001a786c54f000d3c2e2a680069e13146c0014f078a32000a782c489000d3c0e24380069e0312140034eff8906001a77ec481000d3bee23f80069df311f40034ef788f6001a77ac479000d3bce22080029de310fc0014eef887a000a776c43b000d3bae21c80069dd310dc0034ee7886a001a772c433000d3b8e21880069dc310bc0034edf885a001a76ec3f900053b6e1fb80029db30fd40014ed787e6000a76ac3f100053b4e1f780029da3001c1f680049d9f001c1f580049d9b001c1f480049d97001c1f380049d93001c1f280049d8f001c1f180049d8b000c1f080009d87000c1ef80009d83000c1ee80009d7f000c1ed80009d7b000c1ec80009d77000c1eb80009d7300241ea800a9d6f00241e9800a9d6b0f3c0044eb3879a0022758c3cb00113abe1e480089d5b0ef40044eab87760022754c3b900113a9e1db80089d4b0da40044ea386ce0022750c36500113a7e1b180089d3b0d840044e9b85ca002274cc2e300113a5e0f980049d2b07c40024e9383de0012748c1ed00093a3e0f580049d1b07a40024e8b83ce0012744c1c500013a1e0e180009d0b06fc0044e83837a0022740c129000939fe09380049cfb04940024e7b8246001273cc121000939de08f80049ceb04240004e73820e0002738c105000139be04d80049cdb02640024e6b812e0012734c0950009399e04980049ccb02440024e63811e0012730c08d0009397e04580049cbb01cc0004e5b80e2000272cc06f0001395e03680009cab01ac0004e5380d20002728c0650009393e03180049c9b01840024e4b80be0012724c05d0009391e02d80049c8b01640024e4380ae0012720c029000138fe01380009c7b00940004e3b8046000271cc021000138de002801f000d38d6002801d000d38ce002801b000d38c60028019000d38be0028017000d38b60008015000538ae0008013000538a600080110005389e000800f00053896000800d0005) (ReplayFast.packedGroup 6 0x3e947d08af115de2ccc5988ac1158602bc25789709f432b2456e8fa115e22bbc5998b3115a22b4c06a84cb12e53e865758ad915d22bfc5898fa116513f5e7eb8af91fb63e9c5874fd99fb63e9c7ec8b1316563ea45a24f8ba2be2e2a8b6cb9d173645b47c58b8ca2db3f8c5af8feb1fe63e668af8b889fc73f8c7cc8f97165645b47ec8b149f332d047cb8b2516362c7459f8b33138e2cc27cbd16d16222c3c7d2916f9faa2bd28b6cfd51fae2bea7eacfd522da45bc7cb8f9922d63e8a8b7ced5158d45b68aa8ad6a2d745ac4b98a95083a2a5a8b5ca95220a2a5a8b4cc511eee314a8b3cc8d1eea323a8b2cc9b22ca326c1018c9ca2cb25f43638c9ca12b42544b98d5705be356284acd57212a35628b1cdb721de36e283ed07d1bc60ea46f0507da0fa26127e8ce031efe38128b0ce0b1f0238327eccfd715fe3f648aa8f9f15b53f5e7eb91611daa3f428b0d15515b13b56560897715863b5481f8970a2bf2e042bc897aa2bb260463f86ab1901456e0cb8978a2b325e429d86490bd1455e4ba816b008e40d28aacad1208a2b4a8a9cb311666144c2868f64a2a333346708ce319a6335466389eb197d453e7b2914d9ee23d8a8a5c6890e0945261d488dd0735451e2f985f12055451639b8990a2871c5438f8413226e3d943978990a283112c227845112e225fc1d382bf03a209ca89bc72d226d44fe22985c4a27b17044bb513b90ea217a89ccd9b0636367289bc7331ec944d688b912ea2673e3c82285df032d44c612c872b12f944be36a86db055144b6893860720c144ae3bd897ea25316e44bb51278c16183c815512584b6094c7b1512392fa00e412d8220a243301c604861312ed447e0cf8978a23b0e5c4c2511b930a246c41288e6a233207440f8f60a22f1b0c161897ca1fb25cc27990fd222b13f47b2511192fa089c7258315061a3a548885113a02600dc06651119cfa3d8a745ce8b1ec5443e31b863b12e200ec066510d8d521e8a885c4c512e1442636986d91ec1441e0508972a20b107c02a8974a2070bbc1768f5ea20342544b950ff92fe1e045158782a1fb25cc2798ef709dd43ee3be897ea09f26043d1904f0f3143e62878511132143de434886510c6219c7b285090a16264287acd9b10d63672879c7bd0f7e3d92878c3ad03be212c18750ef869a22a44be50ed980e06a460450eb8a2a145c4c850e9889a12fa823c75f208d439e48d8982a0fb37846f1907d11fe25fa872c97d20563d9433d8702a1c71eec3da8f64a1c327340b050df8c02264286ec86d10e2264286dd06711cd43663ce8980a1af20a44138f60a1ab2ee45e750d38ff61f22868c4630bcd433e50084f8a19b260448d875721971a9c864c7a314121e72863c0e712e543163c2897ea1871aa4467904aa1831e8c50587a0a0b726043518f230f41414e4b8905320b612f285fc6a71ec142f6190898ea1772164517885ca173372c7bd8dcca09f3be482750b785ce0e6a85acd9b1b3a21d443b8f64a1072604354891b210542ce4b981b501d142c60748972a15f3d943448784a15b25cc4db80e2a15723ac51388f09f070aac4f682a6a08b41147c18972a15333dc68650a79ac63de46b250999bda4262852c7ff1301428e4f78398a14317ac4bc509f85ce0e4a84ec9830d4a3c94847509b92f6126c4a8862ea0ef41dc6fb5099a0ee37d2840d08112fd425e4328863132142564028980a127245c4898990a1230e9c1cd508f90b6260a846c983104a422e48e853510a942264a389170caa258a843c98310ae290c42d50539dfe414c7b25085891a110a841d0670f31414e4be90531e6e1bea837c92520dd420613b89e104f1414e77f9052a0ff25d41ab9034a0fb37841d68de2a0f725f437e8a330df541e63db8990a0ef37c47be8df2a0eb14ec42a507393e20aba838c5ab0b523d82837c53b0bc1419e3ac9066a0db25144b1506b9e0a3d9282ed05d12e141a64c188251f7941563ea9054a0cf1d5c7b0506582ca25d2831cf011e263d92830c7250e4e264282fc6a510a9417625f8a0d0979416e4be8f0320563d9479986faa0b31a8c38a50578622278418950558fba1f9c4bf825f0551414e7998f64a0a326043d08a3b0f35413e79d8f64a09b301c0d08c08a0971c5c5198714a037406c4bf5049930640b47de50478eba3d82822c08912f211cc4c05043872a2612820c1fb03ea3d7a81fc07f08ba25fa81ec979123e178281dc9810d4e1e6281cc7a114621e7a81bc9810f5624543cd503582be25d2819c605205540c638c8a2f0e3940be47e890104e540b6416882f1ec140ae39487231ec940a636d88c10e29409e4be83ff0e521c02812c4c312e1408e3f687f7132140861d9892912f140663d49018a03f0b0c154901d84d209ac7af501ba0161e0480cc7ad1ec9405e2638970a02b021c0cb501381da03bc7b15011921623f41cc500f92362602806c73f0e863d82805c97f0efa3ccc3c05009a00a401e130825d1ebd40160ff8fb8a007099c1328f5ea00309141258f629fff3da44b9807500f23d8c7228e4f01d13ff67098e229f673ecc6354ffb9f6631a27fccfb318cd3fde7d98c649feb3ecc6314f879f0e2dfa7f9cf8716f93fc67c38b7a9fdf3e1c5bc4fed9f0e2dda7c9cf9316e13fae7c98b6e9fd33e4c5b64fe79f262daa7f2cf9316d13e167c28b529fc7)) (q (ReplayFast.packedGroup 6 0x45946564fdf98fa3f7a7f3cc7b1fcd3fa663c8fe8a2bb31dc7f4516798e63fc28b2cff522ca459c638915d1905459e8b38c90a2cb459464f4fb398823eca7fdcc3f1ff53fe661e8ff8a31330ec7fc5169986e3fda7fad2891fea45a461a9189188d45a68b48c54a513307c943cc0b250b2fd4941cbdf25032f3493fcbb71fbb2e8c7f2d15f171d3fb659b9154a2bf458c8af8fed1fca2d6459a8fdca2bf457c5c15163963e3f465798b089fa72a1c7e95161950a3f4a7fecffd22c23f447045161a2c238427fecffd22c63f447035163a2c2383a85cd0b91b92458c6df50b9a172374a8b5d16b1b8e458c6de516ba17237427e6cfcd1b8a458c6dd4fcda172373a7c6cf8d212a35827c6d0a71ad93f3e7e790951abd3f3e8538d6a9dab3b5484a8d5a9dab429c6b34fdf9fbe3b548ae8c8a9dab459c64c4fdfa2ca329a7f3cfe71fbe45746444fdfa2ce325a7f3d16519493fa67f48fe722ba321a7f3d16719293fa68b28ca29fe33fc47f4915d19093fa68b38c929fe345946504fb39f663fc48c48c4e9fe345a462e4ffb9ff63fc48c48c4c9fe345a462d4ff99ff23fc48c48c4a9fe345a462c4ff79fee3fc48c48c489fe345a462b4fef9fde3fc47f08b5d1fd13fbe8af8b86a2ab45547f78fe71fbe2d6a8aad15f17093f4e7e991551daa3f3c7c68fcd22d549f62928976a4f735341628d4aa28b20044c051438bde17cc2fa85f122861a7c7b284130e3244dc8a24e8b9eda25f41138e4b1d16071a93cc97d12e200ec06680cb043a26c4892510d876644344c152779ed604e408b810aa277260c34f913aa4eb3db436886a50cf1465e15f9196a4e73da42248442a203260c2e585c710a949c693882df220149c63e082aca28309a48a050f79ed202740438074a16f26141d390b6a1f3218c43290f921ed41b63fa88010ffe441c1574f819f0241b2874c971092a43a2937cf69210942267c09088a4db3e9432d4fb7894e16647db526b92e213045029016a4d325dc2e18a070b81499e4c2839913e20e52856d0ad218d49961cc8984a4c70e444c252618736261292fc5e912f149762f28978a4b716fc4bb52598b7a25da92bc5c312ed49562f38978a4a7178c4bc52519eee19aa927c27312fd49367b686789ef73dec46d524b90ae260a924c85f1305491e42c89829efb3df449d52459eea1af2921c8551305490642e89829eff3dfc1e3523f819e25c291ec4bf12e148ee25e8970a47313044b852378c5e25ea91acf71091548ce3c1897ea4631e844c0522f8f362602916c7a3130148ae3bf897e9f8f41147e352299f1e25bc2a052279eda071a912c78112fd3de67bc8810a4471c144be52218e0625f290fcf6b02154876138897ea43709d44bf521984ee25fa90bc27b12fd485613c897ea4273dcc2ae52119ed201d2907c0c912e148360698970a417032c4b85209819a25c2903c0d112e1481610f897ca4073d9c015520182c225d28ffc21d12f947f67b9812aa3f705744ba51f99ede019a8fbc19912f147d60cd8978a3e73ddc0e051f1833a25e28f7c22712f947b6112897ca3d708844be51e98df625f28f3c6fd12f947967bf895aa3c71c044be51e18f3e26028efc799130147764758984a3b723bc4c251d99f02258a8ebc8e7130947562dd8976a3a723c44c251d191da26128e7c8e9130947360708972a397037c4b951c9872626128e3c4f512e540e681c8980a38b3da422151c389de25ca8dfc4f712e547062788972a2df13cc4b94f9b9f020f428d2c1111e163c1c7e44fe19fc2469459d8b3d16662cc47d38f9b234a2cec7d38b3116662cf42818b1d16422c2c8b78aef1f2a2bc27cdc97101ea2c6c5908b0b22de3e5e57780a915e146968d28f97163a2c6c7cd8f97163647048d291bf22de2c345798fd322aa3b547e78f8d22d63f3454289a7150d47067cb8b1b234a25c45838b0b237e45ba7cdcb0516163e6c8b751bf95de028c57851bd9a4e438c69451bb92f6286c31751b98412083c7af51b7815a02ac7af51b592e218dc22c9024a36725d409c81171f6146c64ba811502ce41928d7c973036a013406f51ad976616345da51ab81ca25ca8d4ce4f1ec545ae8b58a989f2f3e5c592507da0fa379a8d3d07d1bc946967cb8b269dab3b545625155a2aa2b528d1c97d0072394411051a192fe1a3c3ef877ca33f25dc22b919aa33b1bfc4be519b92ee17cc2df51999176225c7a2871aa32f25fc16182c912fa1a3c3c251959b8223146e1519399a6093466a5191980e17dc604518f9a4e1ebc6944e8f92fa087c7478220a31b401c15f82aea3173dd47b15189988a3e946215187982a305c6038c0917f627645f9518599a61cac66a51838bc225e28c0c2a7137a0ac28bfc22312f945f64b880cb137603228bdc8d1130545e64be8227134a088a882d105083a25ca8a5d02b22963d928bbc16312e945d647b88f5132145ce15689e5054d45c63d587a713213e8e0ec83a706193f6e15a82d305613e861ab8131067d3e964bd8fa50376194c4ba4fa58cae25ca7c8c2d905b625cc7cfc46f09dd3e764be8ee71dda1bea7d4c2850f5e25fa7ebc5750aee3d827ecc5710ad23d827c2c9770b8628542df4f938a3a16ea7c3c9790a6a17c42f24f8b8e921d1c7b0516da2da3e2c7c38f931fc62d8c7c28fd91fae3ea47ce8f9f1f222d0c5988b4515de) (q (ReplayFast.packedGroup 6 0x2f92774cee91ef54fce41893eca7e3301c3018c08a1e7349c8798d28a7df495478791829f03231c7c053ed8d0249329f5c20d040e3d7a9f4ce571ebd4f9e38c8a2d0e354f962098718a7c73c3c78c9086a7c333f468253df98da077c6375399a73226029eecd4b264235329edcc6d262a31ba9ecd22d1df2477a9ebcc070c1a30229e8c5ef27a14f564bc85f126dd4f4e5998b3101fe040c7b153d18bea26429e7cd1f1a654f3603b9210a7970b644b953c99ed23d7a9e3c051267d4f164c0869d245a3cdc38f5399a73240648f053c39d3e263a9e0d02b1eca4efe34e871ea7332604505846727314ef615f82a8a777360c9dccd931b454ede16c9180a76b1aa4460871ea7673ea47b153b1a52e425483b92991fe642647f053af847609048c053ad8be63d929d5c2ad13ce0aa29d2d3a5145a4ea620a88c90e354e9e8ce8a2923c54e9620a88c90e314e8e22791c4a743106c861539f88ae1e1a9cecf0b24d14e6e2f9846724a94e664c090191eca1a749165397889647129cacf191e22497a9c9c68f2723479c7759222a15f25fc80d901908ae42ba9c7d0191eca1a24919538d92e613ec23291c6a7170d0c7d0538992fe1a3c48490faa70f11ac8e2538592e21f74200897108b218fc91e538392160eb44bf4efda3aa3bf489e53818e721cd44c8537f92e213ec2299024a6a34d444bc51a192fe24248d0537d814a029c7af537ba62a076c4bf517ba2f60d5c38a53799176226444b537785ee0c1c93053758d0e49d29b9c97d068a00ec902537182f605e498f536f8a6a497a9b6c8c723b14dae45d93699136225a9b3c167229d4d967a48990a68f0e9c9a35363828e27240a6531ba05617f498d53618ad6159c7b050bba176260a9afc82b13054d768f589df23d94c464bf844f121225fc3479310a6b73d94815869f0e3d4d663e587d3212d4d5e40b88191ec14d56341924ca297452c4be535392fe115c92d8f0524494d4623185f3269f428450b9254a68b205c9a2534d90ce21a47b2534b9f1225c29a4cfa5246d43864ba90e120694d1e1d691cea68b1a1493a5343836206dc4c752ed92fe25f40ed88ad1f964bb445a5341839a489a99fc02f014e04bc901533d82f605e47af533b92fa00cc995533983a2489a99bc6470c6248da99ac1af246d4cce0e78f5f021a0bac0bc9331822e487a997c143139e0512996c16702d63d8a995c97d03b20d2c902532980724c9e0b58148a64b00c409d9202a647127c8e2532185a21f7c4bf531f8422084c7af531d9042208c7b0531ba0c217e4815531990424c5e351924ca62b0774348897ca62733ec682531192fe1f3c87d51698abe25ea906c971241a26cc9044ff9a5024aa460993011f6630947fc9303255e2ffc8b48cb522ce4adc60a8fe919be4c1c8548c2919e6341c7fd8fe7196e332c6708cf51a124afc69092c51a664b1c6a192cb1f9e4a5c6bb90771b063fac6c98ffd1b46426484a9298a61f35f46c74ed59ae6353c76a530d9a5634f2947d28f1a394c2e6808d1ca613340468b530799b233ba982d1651985459e6578cc29fd332bc6645169a2d23fa27fbcff722cd4c0e8b49166a603303461052ff981a309a97ed27f17ed4a065f08bf6a5132f845fe4fdd9fba2f3a8afd15f17553fd65c88baa9fe3457c5d2529197222e9294ad293252a34b2949d28f25263462947d28f2522340a947d28d251e33c2946d28b251a336a945d165251633128b2d1651fee3fc47fa8c74a2cb45946584ff7a50e3fdc9448c38a50f4a149438c22a50b4a0c9428c0ea50749fc9418bf8a4ff49fc9408be2a4ff3f7493f8bd0a5f73db4352871f0dca19e27eecfe51fba2eea7f2d15f1fca2e9a7d6cf691c52400c7d6515f9fda457c5c951139c6638c44b880a122254be67138e251ece013c820802aa29f096c398873b04a6453a842c75908963da42cf846b21094bde331854aa5eb198c29752f38cc610aa978c80908ed4bbe404840ca5db202434b52eb901210a2974c8d30a8d4b9e497892ca5cb24bc48852e3925e1512970c92f0a554b7e4ab887ca5bb255c21252db92aa243a96cc95510f54b5e4aa8694a5ab255430b52d392aa14a283ec955115d3f464aa87eaa2c70b840f24fd5876a04727f1cfe31fa945567f18b2122aa458c59c4fed9fc63fb47e88b22a17342e483e529ba1724a6a94bd29725354b466cc8da8a59f365c6d452cd9b32369a965cd971b4d4b266bc8d88a58f35e46c352c59a8e3e32961cd251a714b066918d38a57f349469b52bd9a4634da95dccf71a1d4ae667c8d0ca56f333c67252b599a23392959cccf19cd4ac66688ce6a55f3f7c65d4fb3985a3eca956cc2f1f654aae6028c18a553300c60c52a7980a306a952cbd717d94a8e5ec8beea2db45b45e352a1a2da2f127eacb211fd93f8e7f18fd515ed3f8e5798b0c9ffb37ec7fe4fe19bf23ff27f5cdfb1bfd3fce6fc8dfea53f4a7c5d74f99a53e2eb28b6d29f22da2ec27f7cfef17294a7e94f8f991fe63fac7f08fe316c14a7e7f78b98a53b3fbc5cb4ffd9bfa3ff283bcdef20ed41f66ef907ca537377483e51a79bb6469a94ccdd9234d42e66da90b8a52f36cc85c516b9b6245aa84acdaf22d53f366d68fcc9f1b35547c64fcf9aa63f3a853cd51214e42546ae50a7a14e35a294acd15252733fc948cced251f335c946ccc12517) (ReplayFast.packedGroup 6 0x549e24b844b0b26542a91fd23f12e1549680693a2aa47287c894552184061b1c4be551f9d263d8aa8ec97917e24644a8dcbfb182152964b88b07294954666a192991f9e42549ddd4972775545e6d19094aa2b398499655138fea2602a1cd43912fd54467d586dd2499543e876904d131d41be8378978a07b25e423685a7207954363a787531ec1542e3a9846d2389461e60b918717e22fea9f8c1cd04515026a0493f11ec942f66cd8d9d227242f2a84cc0729163022a83c97d22fe27748f5506ba7de495483590d8a99340b4a645505813a027c7af54e18646260c7b1887529c1468e74791a31ec5540e6998da31a86364c7e79501a92e360aa7fc63911564792a7ec9dd243153ee22a8f64a9f312a42538f60a9ef25fc0eb94eca9eb472c4dd91cca9e741148ef54f18fea477aa77c5a5123e23caa76c97f242e26cc90d54eb8c96460aa74c04921594d2e31b8459247940fe81f934aa9cf166c47e88f2a9cb169448e88f2a9c7166c4bb54e19ede3d92a6fc6a724995376023947ea9b725d402381b320c9536647d88f2a9af513c7b254d592ea48044d59176a6f74dec342924ea9a7233c7de54d18d924932a67c6a121b153362528972a9972054a64c91b11e5531e40a94baa98b46ec91b8fa520c9530e4b8863b006a4822a60c111029152fe31a863b028d39867da8e61239552f61e19004a977246c83388f2a97332fc66e8cdf230a32ac8b35391a4464e4479b8f64a96f12849c354b5923a475aa59d20b1cce4822a58cbb3176a05d40bb8f62a22b13ec88a54af83b240baa56c1451cf6051aa55c97d03a647baa54c0f101e6263aa53ce971ec5427e4c283a7213d52967f18fed289a2c6aa51d007277952867b98f64a63b4c749aa549f8fb61f944c84ed5a6f625f2962d31528be4932915c97f218a48aaa08c97b093625448dd5195a32a50427f7cfd3174225d45c694011fde2ea45de53b1a32a4ec293dd27b25895016a02927b1da93f368ca8fcca14f49ec853529d9fa64a72981d3db260545967e993db27be4594664515da7b64572942cfd327be4a146134fe7a7b63f9a957d3db255d3e667e98f98a93b3f4c7f7515fa7be3f4c8af529f9fa64a7a945cfd327b64f7c9454ff7a7be4f6c7e98ff6a60b4f7c7e993db26094bf67e993df25f94a0e7e993df25054a4e9ef93db1fa64a4a946d3df1fa64f6c9468cee9fe34f7c7e98ff0a50f3f4c9ef9286a9374f7c7e9928518413f767e993df1fb93f967e993df1fc93fb67e993df1fd93f8e7e993df1fc53fe6a0293db232a49ec7fc527f9fa64f7c93f8bfca54b4a8495252a3a5424a8a947cfd327b64f7c9475297a32a4a5a85cd19521714a6e8ca929aa2d746548b55095a32a4252964d40525914b1ea0292c69f9f49ec7e74f8da4f635247c65499a80a35d2a4bd4051aed525624a84991ec1524e3f291e4a62b4c540ef897ea923125424c8faaa91f461c5ed8be4a91b226444e8990a91718443068f64a91325dc2c785f31f09521e4c18f65269a1a7c847523fa40e268c91f54858d4a4fb2912d22b14524892a41c74b0e9a3d82a0cc8f9283152064b980a123553a467488f62a8ff47ec4e89064a8fb334c8a78cd4a8731f44a1c547b8836233c38a503fa07e25daa3cc1fd04023d7aa3bc9850b4a247c8eb547588ce4362a39c97f057e4202a38cb330a062cc27cbcaef15e23e5c2498970a8df26047b28699209d51b61238249131d51ae3fa87c8a8d3464ca33ccc7195232caa32d1951b2a503c968929b212a516e83b92992132516aa31d253143e460aa30d14524e20ac4052931ea8bf1afc3628f60a7bb0f144c2894f12f5458644f8896a2db45143fa8f82a5433f4c950916d28022e7a8b6cf9922d950166b7935f1ae13f4e5aa811116ad46568ca8982a7bf4f7c7e9940512e2100c8b053df92fa458401f8fd2a7b74f6c9ef897ea4f735346a5945d24f64f744be545da85225c2a2dce011ff94e3e9c7897ea8b3128423491c4a8af23944719242a8ab01140169202a8a71ca49d45451923a2094479544f8cf61a6c926544d966603d4598541fa83e4902a25c04d0ff625caa24c5631ec1511e06080b7249d4e6e9cd8978a88b013ca214f2d9e6e3cb49165443805e480aa20d1c71dc2470a7c4cf8908b24852a1fca03247150f627f8501132150ee4bf93152873116487d50c5940a4312a1bcf371e6248aa87ec9731eca104c87e54359fb225d2a19c97309f6118c8e35431805a010c901526f88d249baa17c6a910c13d1e4c188b91e8e4922a16c8c908361c52a15d19d1e62479a789d1d51e26496aa14d4290fce0b344be54298fc625faa13c0332405509674b828b1ec5508e7768eeb247550863528f60a83f3cbc921541d873e0e72a0dc97d20563d943459222a82f505c4bc5419902a4772a0bc91d27a94f3604193cc9f0324647c04ef9a3be4f149168ef91ec950564c0891f282711bc8ef54119b2a4b449d8940f9b4a362c6c8540d8cfa4932a05c25b23fd502660385ff1811501e4bb85f308ae3e9a8aacd051a3634ba7d3c97724b2284c92d50d192f240ac8a390d09fc73f8c7d39154a80b458401e8fd2a80732cc6635401976605bc5da53ff9ec64cb401a9362a7fb3b9438a53a58e524e929fdc9812032432481c86a108ca3d92864d0c913014fe66bf8d90a7ef3fcc7f053f597ba)))) (q (q (ReplayFast.packedGroup 6 0x44492b563b99a6449466a563999c245446698cd52c1a32cc39895092c6f46246088c24ac6b334ca508cd4ac6725c44be82cb00760764a569278a3a7474c8eb5631847608dc8bf55bf9fd24a9aad9d10504721c528cdd19b2b653fee086830c9cd7493c7359216a3134a7c8c44fb3a53e4aac6008fb3182a4abc61492b71ff642a4a4c92bd199655a467092cb19ea56fc9d85303a53e4c0ab17d29f1ff54ab694f92acac5b4a7c7d9528ba53e4a2a982d29f26094a3694f928c9ff34a7c7fc51d39446474ab15c24d23d558a641296279182225ab12d25b23aa48ec7709062ac47362c4c18fdf1b2646549688d7f276235ec87a8da2a25f1b0c4be825f057644bab10c0ad009a480ab0fc98120423eeab0ec3a1074a5732b0dc3a51efd48364b8803524194eee4c288fd0e82477295cccb3199a45449588cf52572342495e8d1f2ad234cc965957b27764ec2b0cc98512a21d448eb53f5982a461c8c893f4ac2f25dc8a39268a7233bfc3b6876727215856810924aac27522c4bb56119302249423695c6ac1f4f5c4bb560d99a61cec66a560b98262f6c940560988321c52b03c983248628f49255605a53e362c4c19289182230948c48cb3198e33746798d051a3634bcaab8fdf1b264b4494093012606459c9839309261a36046c88da5212a42e483b93f72132469c7e6930f9b3e368487a8d7b261d580e6cd8d9d10ee579ab00c8f9299557fe088830cabfb3b2c767938ea9f753ec4bf55fb93024064acf8467207139f673e8314a38711ac8e155f9930225fc80d84552b3d53eea7d901aabef565c8ea55a192fe1ea4ad055f592a25392aadc0852ab549ce2309272abe7129c7eb55f18b2a5142af7c9852b46475aaf6d383074e476aaf5c5090a1e42d294fcc332b2e30c2964d2c9253e57a45d4529fa53e2f02af4cbb3176a2e844ea8b9eabcf366ca708d9cabcb23044c155e392ee166c47e8459022218dc8ea55e187864ef612f93bcabbf21a44bf934d08aa406aaeec5050a0e3d92aedc48f12e557662379440abaf25f41a081cf2409575609b9444a2fb25c4165803b22f9574ea828facaba316744bb55cf893e128c7b055cd82da05a44c755cb889a4712ae4c9910bea240c92d55c79302477c51c922eab8b45143fa82b0ab87286444b55c192fa0aec0ec8e4aab7f34246d18d1f1b2656f6699957b2a0156ee5c68ff5177a2efca008b9f252156e6162897cab6f0b649f58f82ab6b07dcacd55b39e263d92ad8c6811f1649327eccfd912e956be4c08757207556b6ad19004ab5734bc698918f1a264c2283cc7b120f156a63558980ab4f260c29d88c3248556963548980ab471d6c4c055a18d1a48aaacfc98120323d94350922cab3b0b044c7559b85760ac28aed4832a8d525e6cf916aa6cb3dcc88a52a799ba464ca5c52aba5564a9c6038c0917fe2fcc4ec8bf09dfb25dc47d8efc9df748e477d923c9eab3d549b24f9792e62c6c7cb8fe2a4fb148c93e852126ce052293dd27b292d3e367c69496a58f3e349635189a31245727cccf9917814b2694f8bc2a92f525c9644fdfa92e3612853d0a71a5635027f3cfe727b63f7c65e55999fce32e2a4ccfe7196d429e85394989f9f35147e7559792ee190c0d78970aa8f3b0caa355259d82549276acec5106244249628ed5249956564b880ef2a0a481a98ecec326394d4e9a98976a13b3c94352909d142e4922abfc7dd2afd55d676195749f773eec4c154c38c6e530aa22c09f2889521635f9484a7e71b2c9f9516f891e191c27f916ea6eb205c9ba5337a66e25ea98cc7572631564e2cc844f26454c961029324a12320944c2882b21213eb67128facab234e0c4865565809a5592a5bc753296d528639891250e765282a70c32529c14896912897ea8ff51fc4ba54378b26111c22f91c49f031ff47c050c59e6225fc79b90c5286d4e9e9d3897ca6bb4d744be53458e8e4d127e5d3151f953fd694e8ff4ab1f25cc04291aaaadb164cab65463a8c625e2ac6c6df0dba3d82ac5c91b23a550ae453942aab1323f48e85587923e4742ac2c59b239d55fe22c957eab070ff49105581a206489aabfc68f12121e1a860d0c1130155f6347897ca83326143a0891b283155ee6a18fceaaf34d7c41291c8aaef4ce47af55759d7e1cfc3539546aae751b48f7543592ea50d4a1655718fb23de2a1ac6a32869479648391e4a89351247b0556f85d20bac7af552392ee548c8ea556d889e542aab5c2d9056551267608ebd28913e560548f9512e1431e4b991ab1356431aab4d27b258d559e6558cb2aacb027c0979442aac743d44c15561aa8a55244c7555f9fca3f7486a9401173d5546aa88981231e25faaaec7d112fd556e4b991ab135a42c2aaccd2f2aaf526469f90a6aaab03dc2818972aaa7168c2d08f60aaa3349c1458d28aa9f38dc71a8b3316624f4c07b897128e225caaa6c64b12e5552e85a8982aa93334c8988cd4aa8f4464342924caa8b335466982572a8746144be554199a627ac66a530da61a5012a9fc755130154f6a9c897aaa77263c1a9816d206954e636e8fd6aa6f25ec91b91bb1f4a192c4ba897300a64732a9ac4a9094e435a9dfc7f5277d54ce4bd86450c6648daa98c7d10f9154be36190ef112d40a63549028aa5b0aec4bf552b81ea14344b85383a70625daa94c59308da4e5a7ddc8c11f75) (q (ReplayFast.packedGroup 6 0x2fba947d6a32d1a597c94f928ea0ef5a9483b5099ad4a4262b7cd6a319e55bdeb468bd4adeb5a345e956f3ad4633d2b3cd03312fa59e48f750338fba100c91e53898fba4e22b5fc6d52d7d589634f962526b54d4e22c86372da63b9c91e562594021c6ab69c97d0c6e46d4b69926aadc3134426a8714a19f433c8e356cfad9e260439f87431fad5b6e3ff8413278157e686b853924855bb63ff84170e2957fe7c295fead9f5b3cb7689812d9e26141988329066a0cdcaf288952bf21f74b6d833106520cd41998fa10ada25d2b6dd6bf12ee18dc22c96db2dc2097c13493892bfe58949a993831206241c186810d203a4df4a21910527ce44b43fe904b0d52260a9a9c97704be4e2478991d526a65b74088902b274a0c349f3897506ea44149989032ac4b0ca4198897708b218dc3ee825f27120cd419b95e52c4a123c9c38fd6ac4b25ccb129383061a043480e856d0fba25d4b10840321d23f5ab76c97913025bb44bb56f19ed64072b77d42320323d947989232addb15d47eb94952a515bae4c1892510265ba63549248adcf3e3c7dd5033a67e4072896d12d20664182b72c04124055896789900b26a65b7481583fd2c4a4f9ab70c98506620cd419995e52cae260c35496e327063c4c9a996e120565a548c056e19e26402c9a996dd20560ff4b7056e3930a49844eb91c8adc3589438d56db8b323f5ab66c9272b8d50b62479115099143164b982d9054d57e644a89812bf243143548982a18b26144be833506520cdcaf290c502f24074019920522fe0a3ca1395b30ffe25ccb10856d12e943164c2897d218a0cd41988329066e5794a1689732d9a15b44ba56dd9e26406ab66c269266240748db804d284d50b64be87ff285a1c544ba9105266240740199427051e4812862c33506620ca41998fa10ada25d29e5d00b2d2157e64bb8637130222544c186a912ee1164b5f8333130a595c19a937306620ca4af295f92d9e25dc2cc8fd6abf357e44be8241046e4f2c158967922fd57e6afc89d724c24e0c78990c512e65b7ca14900b2d9a406aafcc97708b247249c18f1323aa496c4c0964f124e1164354897d2bf23e54b6e897313825b6ab6fc2a913820ac2862c7ff2daa431438f5679a85259e2b6ec9810ffe4f14b6a56db856250a4b6cd00b20c54f2e7ca848f09364f2c8b95573930614cc4349648ab3b5674ab953ad8be24eb2b6bc08523995b5622c863712fa123c88a9017236a5b4e01f96d1a8524812b63c10d243d5b2e49295a6a5f300cc05692f8ad9f3db475f83350da622442b6897513061a94a429547249a50344be937306520cc44bb84590c6e0cd419b833313060d5caf289812d7e5b3c4c2897708b218dc4c196cb2ba205e40bd95ff1ebe5aec01996212d8d57fe92d9269270657fab67c9790b1e249492196cf27061dac18690d90222173c92b56cfa4b6466c2e790d90ec65b36a11871b1dbe5892b65c98112ee2614b4593312d964e0c3b590112392443480e87ff2d995b2e4c0897708b218dc4c18357130a3c2cb6391b72d9657e2b66c0332c4225cab65d01d2d9300ccb1055f99302593c1549173124e50a48a295f928461c7ab63c98112e61ffc8bd84132d7a406427090389e17260cb5d91291e2a3c2cb2456c5861a5b0e08891d4a85b1ffca1656c1a36e0a9a9d4c2370e764ea2b5fc7d112a6126ca3556bd92e6123c3ff938d21f95aee7878f19211d4f0e18893c31d530c347548310a6e725f416193729d4f26141cf92611d4e0c52945d68d2d46597c94593072d4e4a32a2dd6a52536516ab5ccc1317ba4a02b5bd68d2cbe3fc4a0090d4ad6b4bfc8c456b380765abab58c9e323fd5abe086834b02895ab674b8e811ec55aae7368e4f2a3d5aa64be834b23fd5a9eaa08cbead4b26044c18de9124e37aab51cce92d4633a44c0874519d55a8e4bf826319d54a8eb468bd52545461e6009186ad43114cb48969aad3f26144a7882523b55a761d3898527064d1c52191d0ad3740944ff9016ad333e5424793cb1f055a5e2fb81a712f13e764be8f9d1dda28d49105695a28a1c7a831c5b3236a48f47739062ad2715cc0998974ad234754831925aa6630434998568f92fe1a24b2c568d979257445e5548f92f22fcc5ff948ead1726141d3825f2391427e4c283c304be427ab44cebd0832598ab27c9852c9e498ab43c0f9239939367268f62ad0b0b0cb3455078072092ca83568383b255bc71c9204ad0354046c9567f8da21b5c7b0567da6024c0ab3dc1d9074e0c52b3cc03f247959de0ec91eeaceb1a7c38d5673980e06946045671855e27a4156566faa9e4f4cb36d32d021e0522b35c2d901420aaab34c2d901420abab33d65f12e62c74a268fe4accb3d84a86924cacc744249f34fc7a1923f1c86c552dab461d443a0952d055d59863ea942905613fb6b2f8fed2949597e5778f9515e1582e5f38bfb2c155746ae8897aacbb40fc812565ba932332ab2cc97f0fba11648955657874e0b9c84f89d724c153463a794d0aa3334cca8c5655857e028415656538786427ab28c6cb0d9e3d82b27c9f5223959362cb85991ec13fb67f68fe328e22c72b25c46f0f4959268478a312481591e09c813b2039591616982b90555590e09b81352039391e7238e4f22fd59067228e4322fd567615b959ca41b25c4077920cac7f25ec31b91baac7b) (ReplayFast.packedGroup 6 0x5d6c4c196cf12e20cc41948335066657944c086a912ee557c4c1897b130225dcbb4957306ae1aa49c891850d8632fc1aa83512eb65b3cb2f929d25925bdc9518b0712e20cc41948335066e0cccaf29771171a56ecb7a8c1d17d64aacb168bdb17ca461c614962f1fce4adcbbe88132eae4cc467d90a92eea412c882933f203a4604b718ea707465ddc4b98b1d289a02840da82d529525a344c795cd2162514c0d5977923e55df6ab98357272257941998337066a0cc4b6789712eb6260c4c086a92ee25df465f9185183a597c94e92c925465bdcadd96f517d64aacb168bdb17ca461c614962f1fce4adc5c6897b12ee5da4361835506a22c1c8d0948513021aa436196ed2b2615d47b051a192e62c74a2680a1036a5594b4695e119f642a48d0914505aa412c882901126624074a2996e307465d241cf94a92b9a593c858818920c940463948981205640648088457245a44340bc9225203a45228d0c9732aca4604998901caefb1b0c38f871b228a44148c0933f26624072aafc9790b1e557c492897328ea0284af0977d12e602844c189250d5257948a297750556468429a976d2c0e043418851a1858e0ae47b5897301421b0caf2902b23421c6c88293c2aefb412c9da95c7220a40ac82285352eda4f54b0383151f4a0e8c1cf94a921614f0e0868ea9278652a4bbdc1b31f695de60c19064aeef1aa4b76959321ad5dd68a287ff230225ccbb9d56520395d264c186a92c3e4084ba457718aca25ea998c1792661449e893912caedf4b74204576d930614d443b924aa7230cd4b67937312e157c647e95f0ad4b366c1928d9cac131f3c36687c8a187241c4818990a8a7260c4c086a90d86514c19a95e119f6375c69d8331066e0cccaf290c32c1244145f994432502582c80e901f184a0aa4b718ca923120b249c194992d4a42ba8cbc23d244d55ce4ba856d12f55a964c08d8b13063b34b0790b526024c0cb5295731af54686161889f121246848cb844f2ca24e42808d01920215dae7b0959388d6564aa1ac97312ea50d420d87ff238540469e0910d08ae40449125769904a253c48d94e6aecf459c983559f8d02537a9fec6d5130224943fa86a9276a4ff4acf57658e625c02bb1d04f24915d863d69224aebf25f41619204aebb1a34426575b930a260c4bd8825129e56144bb54f5a9ea25caac2c98511fa5612bacd1092dd95d5e4c2825f2cad5d56603969718115d4e3fe9170aea34514886574f8ca24762b52c9811a22463cb52574da2125c6aba5c56512f54a7e94f92931a26463c98654059b1636049878d9128095d267889248ae8f1a6ca065745a08a571aa02cda528095d0e18a831127065b0aba0d1290c265cfe3048990ae7b25ecb9dd64d2c7d44ae347912aa8eb26043d69474ae53168cb9457398aca25eab9bc875248943f650b90fcae6b3b9c812573385aa0adc155573188b23e4e4848f92ae5f1264a4a900d2e495c46b888982ae5b50a43e882a8ae571f4491e5317a2124c5ab94c46d2b954316247849b21895c9ea1487d105554c5e342881d262d5c963429316a92f4b2ca809496ae4745aca2d538988b24e22b52d2bd2d4a55a49655721889a11ac9915063ad2e3d8a973c97b129e58fa7a5c51d1e3618dc4c18f571e9649b432f865d25d24b9c914892b2c92219c87c87e120c558063a09600ae3f200c8ec56bf8e7a5afa87ececb1d9e5c4aa19d43321f95c7676590fcad4b32fc65a9151198e5bcca5c8d092d49525e6c98d7f1b463644a4b945aa4df1134937571b8d0a1a94926515d8b5216ac88490710d4a4572797cf2f2e015c2eb85969b12f95c66ac697178ff21f22b8ad1091dda3b847eb86a50e355c4e4c1934d249242ec34f85351ec95a9668f96f91a663414b525435a21250d2ab9c8132ae55c464928fbaabbf577c924514ba74e0ff48a5570f91fa25dab86c2b727855c2e935803f2da150d63ff9434ada35a6cb689024ac4b58947b253f38e821a9c9f9541d875e5072b72c02d2dc95c269829306ae0f3b8491d570590de21cc4c855f9930657e47b057038222052ab65d6cb13055c0638d8a010e3d5beeb7d8980a8731a14a1c56ff90ea3d92b7ec7311ec95b3eb67897aadf71aa4aaf560993062604b0889252b4e223cb0490d6a52b204c7dd4fd39662553c7238f62a7bf17cc2f893d10e5e3d929edc5d30b9e490aa02d16b25364a6483b909927ed557e4c087ff257311bc49295c6a61f260c6c58d91261d5a9668d957b1a5e5404aab8d931afe368c6c8929b1b3e41dc8b593f7294b4a6484c5265930a0e7c1d79264a9770e7c1d1898ead9f26044bb96cf0b3623f44a788910aee15d4a5d8982acbf597ca5256a3ad465a9495c5623ad4a588ab02d6a52d465812b46d68d2cbe557a94fd6a32cbe5a3494f940527b64f7c7e992951a793eceb5196a51f654656b529194a8cb5a94a3253b1ad4a4ec2983d6a3260d4596b46965f253e4592942d65f2d1a4a1295dd6a3257542a6b5190a8a2bf597c8af4ff7ad1a597c7fb5305acbe5a3498252fdacbe5a3497e5283acbe5a349415293ad465a34b2f929f25254a36b2f96a32d1a4a327f8d65f1fe14a1eb2f968d250d526eb2f968d29353f76b2f968d1fb93f96b2f8fe49fc7597c7f14ff9ad4a5a8c7fc50d5ad1a435293fd68d2cbe49fa952d68d25494a86b4692a117ae))) (q (ReplayFast.packedGroup 6 0x5d3e490974ea0e70b148399726b0e34074ab797e6b0df25ec2b68974b0db11b486b586b88c24e8ac34d6fd24893f664ba8979124a192429d8fd928c559e6b3c917eb0cf25c411b96792c61619660896b4b027097cc0958638696097cc1a986185d655bc8db817b2ea2593cba49018b037606cb055751a2e65d44b27585b9a42616ac2fcd111f6561763cb9248b0b734ccabd8f8d2c46555c69798599a22346a922d019269a49147b2543592ea25cc3279434aec75d24bb14fb984be3ee2c2bcd8b2f8e3384b798d091a3e34ccabd8f8d2c46555c6978d1b1a0a5be466e8cc71966462497f8c0718125a5caf392cb2762368c6c995011af6242442491d4b0ab19f49195853a50a46229a5d34b12e161461d390032dc547a69108a3523d1613e9a69248b09b1b0c9f3584b8a72610ac24c9790a72164492e5847aade4722bd0cd332f414a9e3fa93b4aeb31aa4bac57c9960a25c44be97c92ce64a9ab9fced91ec160ee15c82c3058e32a4c1d56098ff25822c1ecd0b1a0e60f2890cc0718124484b9f54cf924a4eb480c94ceb08b42f47d953b9a5964ee2c21d6512b3e3d82c1bc7dd114660dac20d56f2dc555fe80c957eb06b26141d396e3306a0c32c1fd0d5251160f668f97999a3634ccbcc583ba17a5a8ac1ccbdb293560de32091e4b06b04348015833a28a45cac18c25f2b693f662368fd8ae331f4424897189f9b42547e6582f922a5232ad3c983124a1a9c41395a6a48b1a843469244b05b25e4492846f0cb260ae29d9462b0530bec17f98278296268c0a458259fde5bd2c11d5bb2de9608666f96f8b03f123c32597baa7af212441a97aaa54f3374953947d26064f5c980581d97b625dc983928b19a63354b0687312a11606ebf68c10b0330b0c114581784a23d8ac0ac97517425004945581385760abac08c93d11461904a4951a7966603e459857af96662cc4bd793d29f9b42e47e69077234e3fac84c8ffcb01f4a349838b331662553c6698cd50a1a5282c06c31513920c3ac05c6472ff56026bd69280ab5356a4b804f7f86920e8c16381ad1efd601e175956f27d64cfac02c03b06960b0ca3c8228b00703bc0b591f8b003126cbfc57ff9662489607d9224affb4e0c1d393caaff7287491b541fa75a172c2e3941eaff32874bdd57f7ab963d82ac2c985129e5612bfac94f29c95fce9a897f1a7aa3d92ae4d5c912ed5fbea1e969aafdb46445f9514d9b36367485a832506464532aeecf752bb93cbe4c1869f1e5e4922bb2c69f2ec95fae6038c0920c7069483157e99306219c34f9248afcf04b499857e590265d32bf1c1b523955f86981950f26015f7e9eb9152a90f3b447658ecf290d5f761918314afb74c0c98097d9980e3024a8481a7034a462a8a4cd9328ca4b446bf8d7b21ea45229b3d57b2a02519284ec9770b1e260c24f95cf21ae1a94ba39701249a1cec84e93ad24d2530478a9366ad5f25f44b8834b2f7207f401d97b52d262874161864b266a5abca56947926fa49e47b497010d4a3f5aaafc1692abd5f5e7ef8d92a0bf366c6ce88731e862642be8d7d1130648dc2bb8fd70b96171c86b905eafab00fc91e57d3a20a3f12be8c4952b96172491b57cf99a61cd466a57cdaade5a2a906c97d00760d2c90682cb1f4659ecb5494b3021e3a547b157cb862227d418557c9971a56fcbe493031d9a3b3c98091532d1a4a02be4c97d171a56fc66e930319a6335498094a12502553cb4657c799a63354b0696fcaf8b1a94a3d55bf995656fc4be5735ae6a48f2be1c87729c152e64ba8ba128024a0ab85c97108b213fc31e970aaf5b2e344ba8ba128025eb2aa0d6f92a8252e2be0ccc72f655e1ebc394649e5f3ce479757bf9ee63d8abdecc292c5d5eee2c78637246d5ee64be803b2ebd3946728951eaf6f2ef4b7a54ab848a52aaa2cc44f28b15ed6a90975eaf673374b7c57b1818a03aabd7cf732bb949be11b823b22f1554ea4e92c92dee2faca4791872aa62f9c93797ada5224352937cfe32cbe49bc58e54598b2651628a5c7dd22955eae50e8896af53287488657758d865dd2bd3d7771b395e66abd8d2f2f31484e29a88690a4217c490957a599a651f410a821702ce0522bd1d2c31a6655a4bd0d57b2ef15e2e67092bd2de655a468492cb1a3e5e2a756cead23f95e7e86a8be6af3b22b483e8542af374cb48325161a2c2225c877830cae9b15d4ba68fd6af33555cb115797a1aa4a02bcace7923ed5e4e8b39635260d5e4665a8cc6ac0b55ecb02578fa50259f2bc6ccdd2df23412849d09311e55ae65f396b8af17540c9d857898ada25ea9e1d5011bae4f0ab5ccbf12a3a2fecb5c57879afe346caac5785984a4622bc1d0d517ce2feabc0c97d0072092c8bf577f960a25c44b98b1b28e24bf29e1cd932293368c84a945aa44b03f44c75011a02225f2886c81322c156764be81f72b3940468f789a923d946868778896a3e74a1c9815779a59654049dcd3b92761514e175956f28f25b22bbbc323064a3d8a8a5d02b22953a9e1fe919caeeb204c4608a1d22c15df680c93c11eca40ac516868924895dc639893beaae7254c25287fb2c115d6e4c1975b272255cc4bd895313021fd4b0484a71fad557e0d58146aeb75b3c4b8833526e54c96026809f26494e464139484ae07496c92c95972e0555ceab9835727221b0c1aa835112f6) (q (ReplayFast.packedGroup 6 0x54248c496f3260232cc95d93032b7e459cb7c8d0b257e55a4b20897112ee18dc22c8bdb160a260c3548cab12fa34146838cfb301e1ddc58e8f0b2da95906690985b1a660efcabd95011b264b4494b907727ee426494c90951b46366c6ce914d216a0c8472596411c8e095427d9343051a0a4c7da579dac9e4084b0f9749249248a47a1979c9e3f3c7c4bb570b9a16341cc2d4f1fabca25ecc3e97ab12fa62341a5988b19562e34a4e92c925465bdcc3b8fef2dea2fac9558b051fda5eb45f39187255a4abc4b8898113061aa45d0986f28025da422c86371e3e25044a483c52e1608040fe89e5217e61c4688928531025c42942cbf32c1630acb179499250a260c35496ed2b265b8492685751ec14a164b98b1d250a5aecba498752bfd4a165ed928112e218dc22c89832ed25eac65f96bf160a4a14bd58cbf30c63bb47a5586399964ac44c197691bae18dc22c8d7b2d7e34ec655897d1b16463c6d5986319f642a460e97fb257a309478e98572312142c82f96a2a50b2ccc9359285231258147758edf27cd58166bd8d3b231e332c9588cab19664544b7992bb257a55a45ed92811bae25f46c58dab30c633ecc2b96a31a1230747678d9b1b3a347ca8483251a66581285fc9710c6e11644be834b13061aa44bc89252e2214d429c8f51249242fc8da926b1e863b4c3ec803f115a4f9cae491ff11621cc48a78f5d25be0c9443c570b92e218dc22c89832ed225f41a596bf0d525b4cb3c8f5112f25c2c4b996c930e25b7c16293532ffa5b8c1749860b0eb61d4b275605a8fa5812b85c97108b25c04b85976509fa4e0448196909ea318dc22c897d0696260c35489252e2254a429a853924925c547a19019115a22cc97091a524ae4b769ed93d125df1fc43d258818bb25fe278fc97112f618dc22c95e530fa5eac4be988d0696622c4c089830d5261dcc3785752d2615dc78f820103fa279485f934925d23f5cba394df2dc262042bb857512e218dc22c97ab12fa0d2cb8a9691120e1dc49a5803f1f82102497792dd116a22b4be99198b10346d49358771007e3c2c8ea91ff022253047e481670a5a453c977988127cd3c7e4bd95e530fa15dcb4989830aea25c431b84592f5625f4c46834b3116260435498772da63c7c9a48f5112e225ec31b845912fa62341a596791d4226044c1976931165afc354986f2bca3da4ac99729306a25cca708eaf13e20dbcb64945302f20d6cc068f5f06be3a5491391631f7d3d467eb97152e8e537cb488771120e4d2c01f8fc108124bbc96e88b5115a46647a291052e023f12b70c9710c6e260cb7097faa5d318dc22c8f692e523d7c0bc94e0a17f25c431b845912fa0d2c4c186a912f23c7cb8890bf30f646d47a194df0fc21dc445691d511664b848d256e192e21aa43ff97012dc2191c32a90291e8a46d427087d90fc21d8c4c889150f493c7e31b845913061aa44bc89252e2254a485f987b0a6a5c547a197471eca5a44284850b2736241c32695c8b0fb25ec36c86d330fa59344bb587d930225ecc46986f30fa253c1e289772bca260c35489710da61b64c3d89792a425afcc1a8575221161f64bb95e5130225ec4b8952112fa62341a5988b30ee61bc22c86372da659e444289830d521b4c36c987b0c6e11641a5987d2d2615d47eb8f692b2661ac4b994532e8657fcb5d8f1f25d23c7c354886f10ea3d441928f65229e14447709868a5d35924924922912424ba4ba69236b06b25f41a589712da618dc22c8f692b2625ccb6498712ade5b7cc1a96e3058a4e0c9a993cab12b3da4b908f5f2d9225caa70c9790696260c3548f692b264e8cc358973208a43fca29911f2e8657fcb4b860d29c15d3632f926cb0d326443fe8716b11b62344bb50ff930659249248927226561ee4c1892530f562364bd898112e2260cc37897d2bca623487f97ab30d2624c2cc974cb0d357944c0897b13061aa44b8988b21fe5eac87789090c6e1164b69967930d21664ba658699e16496c78098690e763d2a946d1532a124a32c2dcdd730b5624e4c186a90c6e1164aba8fd730bb25e47b4985d02f251e2c2ec97912123da4ac993a328f225cc8228117036a456c2dd9021107649227a5cee127cd43fe44295212bca26044bd897d0db21b4cb26987712e26234484863708b2260cbb486a921fe25044a4834b2da643e492489272ff63c2c92d91d50a3a3d2cac99108a1ff1b644bd86d32c9a5484af2898112e2622c484863708b2260c354897d30fa3f5c9d1986b21fe40441a596d31e1661a439d8ee10e2e1ff487c985cb12304bcc47c12d1ebd577ea4d9302a23f47d488f8f8f2c3d43fe484897108b2260c16282bb269646d487f8ee70f1e577ac46c9832a525d32c45c97b12ee25f44b8823b08b218dc1a59866b11307dc161968513e259aac43d5751fad5b2609796c8acf359e44b8588593062494b2492490a721a9ca4a5883863e0c747b158819dbe3f02bd3d7a71b3561fe4378d9cb0fb1f848f250bf93062494a9490bf24915b5e4b995552dad61eeb9495f8b0bb1e54c2e587992fa00ecaf29631047608dc8779011222e5eaac3bc56d12f561d60bd956eae1b25cc7da91cb054e03ec0438eaf2ade5c32b00cc1d2f0945764a7915d2c014fde9fb8e0127ba3ff2b86c2c12e1960ae4bc89250c9260aac38c26b30e161ce8ad8e6323e1) (ReplayFast.packedGroup 6 0x5be4c0e8d0b1a0e4afc6908d33258e4a1c7bf964f30b63acc1d78d3b29521fd414d95b32159622ec458f64ae172f6c655949b260656fc8b396f9303a5c2ab4bc973014225f410098712bca5a4c4c189772ed2375c65f8dab2d7e116469d96972ea2593c8b9876f0ec61dacba491452036622e39d93b4ae2b25ec50e898112f625f4c46803b2bca61bcc3b98792e2a2fccc4597ab21de5d7c16191ff19562e34a4e92c925465bdc7f796f517d64aac5ed8be5230e4ab49578c1d185258bca4c8cbf19964ac44bb8bfb2c725bcc95d89832ed2375c5d094011b16463c6d59693312635ecb11986f2e2a25e44c0897b12fa623401d95e530ee61e45f9988b2f5643bcbaf8201058647fcb49989330e235ec75081fd19562e34a4e92c925465bdc7f796f517d64aac5ed8be5230e4ab49578c1d185258bca4c8cbf19964ac44bb8bfb2c725bcc95d89832ed2375c6d596bf08b218dc69d93491d6a3da4c4792e89d6b3f5cba394df1d6a48dc4bb89830d521ffcb808655266e56cc8d8914f1e16240c48393809d6b25cc58e80a11fc65eb4b059281184a462465996971efe45cc6888eb51d325f84c2e5623960e597cbd6960b250230948c48cb3262625cc58e944d29364c0cadf91672df260746858d07257e348469992c7250e344468d8d2f1f9e5404b118d932aae4b4469d93b10fea368c81493b51dca096c8a64f5182f205eca3c52879b560a8469d957b2a0251946bf95571a5e344468d5817af4e368a989d69312fa5eac877898312ee5da46eb8cbf0d5232ac6c5918f1b561ffcb8095932eca1cec12d8fd72a124534a6f9301260656fc8b396f91a164afcb198d111a3e34cc96392cb2762368c6c995012af63f3c69d8d2f0f92346c3b99312ac67260c354897d1b16463c6d582a1053e34ecab492cb252e41dc9fb9099253242546d18d932a0255ec6998d211a0a341c67d93070ef21ddcb1997a52b2e3c2ab4bc97708b23a8460e897d1d5e0efc688985d26064c046038c092a12543c0d296971ede605ac2ec9830d5232ac4be918f2b7e459cb7c8d0b257e55a468f8d332af65404a328d7f2aae34bc68d8d051a0e33ec98387771e165e92c49d5e52f5643bc4bc89770586260c3549893310e564c22793a330d661744b990452b2e52fc05081b52966055ca5091cb2d5f45149da588b92fa00ec1a597b4ae2b32ac5c6949d25924a8cb7b98771fde5bd45f592ab17b62f948c392ad255e26044bd898312ee5da46eb897d311a0b0cc3c8cbf00761aa45d0986f2802463caf28dab124a5c448c8853524925c54bd590ef1e8647fcc458d7b2d5e254c4a08949078a4a1cb8890ef13061aa449292491e8622b445992e1234a25dc22c86371ea2495c2f785f527a245c49c09570a50f2c1cb2f97ad25123044615962f2932332c95897c90bbe176486c92872ff55abeaf2898112f662344be803b30f225dcc458d7b2e2a5eac877975f13061aa449292491e865c4429a919119562e34a4e92c925465bdcc3b8fef2dea2fac9558bdb17ca461c95692af2ed2375c65f8ba130de50048c78dab2d2615dc78f94df183a5abc4bb863708b2260c49286a92f765f44a99864d0baa496c48189070ed64bbc4c856af98522c1cb2f96af2c5e5eb44b98b1d29324a24a269283199658e460892ff26024ac4b79918926064aec65995bf22ce5be468592bf2f4a4c1c6838d211a665e74963928f17e2177c2ec97fb2076436431886392ea54a3e8c7928f1a5e3f3cb119557214e34ec94987f519f61dcc3e452878c6245c2be4cd3b232232fc655898317e24a0497f918919664544b7992bb2f9225cc58e944d250e3444a3a9303257a5f1cadf91672ad24c1cb7c983caf935c0432597650e765fcaab8c7f12ae15e766d582a11a7655a4abd950128ca35fcaab8d2f1a22346abd2d47d021e5e92c45c97d05865c54bd590ef23fe260c49286a92aea3c7ca3a97130e7610449f3571593061aa436c86d31e3f260c49295f930fb11b49d1588d9302260c354987730de25f44bd95e5311a0d2cc3e97ab1e3e57444bb97690b2e163c4bc9715040261c4c458941078a5e72c45d71519562e34a4e92c925465bdcc3b8fef2dea2fac9558b051fda5eb45f39187255a4abc78f897b12ee163c4bc8bf32c1630acb179499311632fc66592b117b64a044c089832ed2375c944859930fa62346bd89712d7e34ec3548ba130de50046c5918f2bca36ac7eb8c1d2e8e537c612963923125bcc65992bb198e5f244be89e5069632fc4b896bf1a761aa4655918f1b561ffcb8090290826542498093032b7e459cb7c8d0b257e55a4bc38b0512e234146838cfb301e1dcc58d84d323695e1e6908d332af654046c992d1252e41dc9fb9099253242546d1940b22995f2658e97c92df2342c95f95692f0e25c44bb863708b22f6c5828d051a0e33ec3b98777269646d47858ee725195e1e6908d332af654046889786a81700e4a05571599562e34a4e92c925465bdcc3b8fef2dea2fac9558b051fda5eb45f39187255a4abc78f897b12ee163c5f9960b185658bca4c988b197e332c9588bdb25024a242cb859912e218dc22c898113065794c3e897d311a0d2c6bd8ba130de5004b6996792e2a3a8466589770b1e2fcc4bc89832ed2375c2cc89712d7e34ec655897d1b16463c6d58fd7183a5d1ca6f8c252c72))))) (q (q (q (ReplayFast.packedGroup 6 0x5f965f98973163a5134bf2970aa0434084ae357e59a224af2a4dd1a524d162166558b8d293a4b2495196f730ee3fbcb7a8beb25565a5cb2f97ad17ce461c95692af160e25ec97a9879197e25f401d988d174261bca0089831302463caf28dab05865a4c2ba85770c4e186c3108c1d185258bca4c8ccb256225dc5ed97692512375cb1c96f325766214bd590ef2ebe47fca4d897d25ea00ecaf28981130625ecc469879058661bc313861b12ee6214bd590ef23fe5d7cb4986a92fca24249bc889d1ed2113c92d91d528f220ec93e94c12dd649249da815302a225e44938921122a1fc40bc89910c1247c2a4dcd7b293625f410095e52f5643bc4c189772ed2375c5ed8cbf00763e5435494011956463c5c689252e2214d48c8909d2f4a30444b98b1d184a51349419189260232cc98195bf22ce5be49838d0b1a0e4afc6908d332f3a4b1c75085df30e251d4ae393fd30653a866d5939b1d421fd4bb8988aa93725e45f9960b184a4624659949b1f2a1aa43fa84a505364ed4ad9897304a642b40da9574a93734eca4d97ab21de260c4bb97691bae2f6c5838cbf12fa00ec35494011956463c5c68dab2b9e1ffcb80976529be1c54129873b04b61374b379509229a2c6c7fb9305251656fcb7c8d0b1a0e4afcb19985aa93725cc58e944d2936344498192bd2b7e459cab4970b2df260746858d071a3e34cc9435575a362404ac42c97d00760d2cbda569792f662347ca898113061aa4c3b986f12fa5794b5f848f093225ccb649697128225241e2862b310a25e4aba97ab1f263f14c389172ad2f32ac5c6949d25924a8cb7b98771fde5bd45f592ab311a25ec2478b1d1fc65eb45f39187255a4abc4be92f50586283c24a9879197e00ecc37898313025f946bd85751fae0d2cb549109183a5d1ca6f897717b65d7c61492892c5e526466592b12c725bcc95d969712f6623424a898325ea15d48848bdb12ee26047eb94df183a189cc3b848f163a3f8cbd684b7141e1aa4492971123226174981930125022fc42ef85d124b61dac86c585d930232ac5c6949d25924a8cb7b98771fde5bd45f592ab311a25ec2478b1d1fc65eb45f39187255a4abc4c1897d25ea00ec60e8c292c5e5264c3c8cbf19964ac4c3795e5092a5f944bb8bdb251258e4b7992bb06965d7cb499191182230948c48cb32ed2375c2ba91091fae537c6bd96bf1a7612dc5078dab1a226172b4bc97917e6582c9408c25231232cc7a89696a5eb25ecc468f951302260c354987730de25f4af289712d7e123c24c897325ea25044a483c50c5662144bc95752f563e4c7e292f322e54bd64c0897b130625dcbb48dd730ee2c147f697ad1fde5bd45f38bdb251225c422c8cab171a527496492a32dee2fac9559187255a4abcc46848f163a5afc69d8a0f092a3e545d0986f2802463caf28dab25ea25e45f9960b250230acb1794992e5e25ecc468971092a1b4c7eb572faf56621c87796930c4e3f5c6bd8c1d1eda5d1ca6f8c25231232cc8a88ccd2de64ac495d8d11257a55a4b9793012fbe526ab97d3032b7e5be46858d1f1a6655eca8094651afe555c6978d1b1a0a341c67d825f0eee5cbc4b981b512e225f44d7823b04824be4b1882af20e6472c01f808724763d7c086970cae5f3c4c65f915322ce6072979d8712d930804b644fc5a1de25cc8a282d9276a1c547a291051dca22b47e292f3116d3e4e4bb8459141e3e4cb975575892a15d4884588592ee11645078499092a260c35489252e226214b8a95f9221255d4a6f97ab21de3d0c45688b325c24694a9192690ed64b727c9cf9312ed4bd64c189772ed2375c22c8bdb091e2c74b5f8d3b141e126424a86a91956463c5c68dab124a5c442c798850a6a5c548c895f922123044aba97472f5630ac6bd915321de3d0cb179283183a526497f930123124c0c65995bf22a23334b7c96f32562342c95d92bf2ad23a842e8925b24d2241c0888fc9115a4bd445b4ea19a762fc49458d071a4234ccabd950128ca35fcaab8d2f1a22346ab8ac9830a725c42c46d86f12fa25ec4c189812bca623401d9879058625dcbb497152ba216642cb858f221225e4bd590ef2ebe47fc1008ea112a60f14ba8858f12f216642cb91092ba2260cbb486a90ffe5c0439d98712c9e4084ba493faaea325cc05098712ea245ccb2787ad0f524514ba4988a9d4332ac5c6949d25924a8cb7b98771fde5bd45f592ab17b62f948c392ad255e61bcc46898112f625dcb8a858f12f23074614962f293261e465f8ccb25622fcc5fd96392de64aec4be803b058657942cc859722125eac87791ff1d425d7c1008a212ba2260cbb48dd70d522e84a00918f1b565f947eb8d7b2e8e537cc388eb32bca5a4c6558b8d293a4b2495196f71fde5bd45f592ab17b62f948c392ad255e3074614962f293232fc66592b112ee2fecb1c96f32576260c35487ff2e0240a4ad9873b2a12304461291891966602460e898312ee5da46eb95e51b565afc22c8d3b19563fbcb7a8bdb17ca2fec6088c25231232cc3ff8b8d293a4b2495196f717d64aac8c392ad255e30a4b17949919964ac44bb96392de64aec4c186a912fa3444c2e930326024a04bd68f97036a138c8d89231229e1dac7855809acbe60249894eb392e62c74a2680a11fc65eb4b059281184a46246599697160e526c98195bf22ce) (q (ReplayFast.packedGroup 6 0x4aec937935f2fce519c8a2829905aa1c54ab291051ebe42c491380f120263a34c069383073e0dbc1b594bb2b9a47d474e948b2e0562562bb8b8d293a4b2495196f70d86260c35493910aea5bb458e8fe32b765bd45f592ab2ed225cc0509895183a58b40da944d2e6e32fc8c2918f1ec25934c3595251e3e41145f9948f30ce30a4394962f216a3f9c95b97c923123094b0597ad2d1a5cec58357c992e606d40508d3b197e375c4c289832eea35ec8c28d8b1b5656646658ce12de64aec68892bd2ad24b2c9d88da31b265404abd8d331a3e342467d825f074e49bc9af96e2b12b15b44ba5467a08a25cc0508d3b197e36ac8d78f5f1a224af4ab492cb252e41dc9fb9099253242546d18d932a0255ec6998d1f1a12342c67d96f9231a33740fe9466a4df260c361904530ce32fcbba8d7b230a362c6d597ab0dde32a46598cc719ba5be468592bf2ad24b2c94b907727ee426494c90951b46364ca80957b1a66344468f56edadda5daab0ac98130de260caf2897b27221aa44bc858f1e3e3aec7eb56bb848626044bd898330de5aecc3d57378f9e51aab5dd3911fae15b4b5d8974ae4303c407994a92e42404abbdc97329525dec4c756bb8b32564c88396baae4352ec18e980cad773aecb5d506f92f2168c236864920dd53a64b980ef29d13fbe29c94eaa32f26bcc0397e727d64cfcc388f5f232e4602aeecb33166257749e956bbaa4a564c822846d12e65aec4bc53f3930a253c9f98fef22355aee16c97e29d2b097c15f93aaaa9b0284aa697faa90315d42bb9842b0f761bc4bd8983130225c4c3d84950932435c2ba9842b0f725ecc378983272261eca408976b0f757944c0897b30de61ec4c197750d5225c43ee8e952d764d7c412898512ee11649a591b507fa0fecbfe90d7301a572cb90986b2e6e25cc822897708b226144c186a90d8657947898877273a240c483924b2c2a24843cb926702f25fec7d28f1d20c21c849da9105047608fc120926f244e6252b9bd01920563d943449736b12b46dc8e5539d9e1e4e72b5dc98112f6260cb5d891b129e5c3c47956bbb0de5794361897b2f5643bc74a898113065dd44b893910d521f744c2897726961bd43768fd712e21f744bb934b07fa11644c195cb2e4261ac82289732d760ba41759895236e619c7d297faad77260cba195ff2d764064b9b8f649d2b25ec4b8863712ed61ee4c193910d5225c43ee897930f60fec9a58976a4df25cc16c826924de4072b82d7051b3952064b887dd26960fecb265279809203e47da54eb92f211bca75589592e23da4ae590453129481e8b393071a0d43564c188690a625922c4ac97305b20ba4175956f24df46dc02791cb1f4a5fea7f7c5ab1fad61de0f09226b0df25ec4c18981231e2e34a4e92c92dee4a8caf28dab12fa32acc37940130ee4d7c40988251052209c6bd89851bae0d2c4bb8bdb17d24aac3548fef007649bcbda8cbf312a3e54a4a95352b9e2c1cb2f96672b760b0c86a96f52d522f9c8c392ad255e481c4be89732d920d2c01d975f058620944c2935f2fce3d44c3881b528f23da487b808721ae619c76b92790e2a02dc8a29480a40f25e4a8e9207124a163c61583c50c4a1874b17939b27aa5264be392b71d2a5f2486b8ba12d124ea4b7e520799562e34a4e92c925465bdcc3b897d130620944c28bdb17d24aac413897b10526254a4a965f2b765bd4c3794011fde2c1cae7966721aa2f9c8c392ad255e204c01d953505865aa44b98d3b1f2a0d2c9378cbf2f6a25dc6eb935f1b1626048c795e51b5625e45f8951d0b1e4644615962f2932332c95892072cbe56ecb7a8be7251225f41618f9500762e34a4e92c92dee2fa46bd8cab2546565ca59920d222649e460e8cfb2f4e33547fc52079d2a435c76b93e70e761cc49d695ff207e115c90380ed29413a564bb89790b1e260c492897d00760b0cb549401171a599c86a834b2ebe25cc7ca926f0d522f6c6bd918f1ed2113c77894792e8660ac7c3812d021a3a545d081492f92059c0a981570532404c7da5895930225ecc3798771fde25f44c1834b00765d7c412898512ee209c9af95e5312a5f9ca3c8f691fad62564c186a912f2163c2bb8f1eb0cf4f9c9da9105228a472a93cd6a912fa094c1a594b324f24cb408781429fdf260cc3b897712f6209c7f785991fad3fbe4c19877104a26149af986f130225ec414882712fa25c47f789792fce619ca3c8f691fad619e4c0897b30ee260c414882712e23fbc4bc8fd730ee25f44c18825130a4d7c409897712f625c431b834b08b25d0c4138829292a59e474a8e9f30de5f9cc3395e513025afc3549895306a09a4757922706b60d7c8b18fbeb0cf08ecc334fef92ee5254a948fd6ab0b5b5c7b15877b0ee25ecac28976b0ef61bca008cab12fa25ec4c18981231e2e34a4e92c92dee4a8caf28dab30ee2e847f796f517d64aac354988d25ea00ecc3c8cbf2d2e2c1cb2f97ad17ce461c95692af310a253c4a98941078a18ac30e8dd71a7630741618c292c5e526466592b112ee2f6c94496392de64aecbf2897d00760d2cbda57e5af5643bcbaf91ff04025f94bd590ef17b625dc4c186a9231e2e346d589252e2214d48c8924918223d0c41e8d7b115a5f2445985d125c2526abf2c97917e63d44b058c25231232ccbf287ff0e2a1364c3890212c9d) (ReplayFast.packedGroup 6 0x4db6491936ca62f15d498b8fd6abc7578c1865729892a5ca2b5dc2d9257740748b956d992fe16bcb6c4fe79d763f5a839c7d120e5574e7148e2b2ba556c63648ec52b61544675f8ec32a214ab69568fe6ac5b58b47f352afa55a4aba7f5d62d255d41de83b8fea9fe741dc7f956f3ade64aeaa25d6f31a155bdeb798d089f333e64b7b52c9a5925bdab17cc2b2c5d5bd65df96f4ad075a0c4be56efadde25fabe6d7cd13096146c288984a297452c4be5801b00225ea862cf952189594e3a0826d2ca55eeebdd897aaf6b1b0cbda57f9aff225ea71fc59b12f55c6e40b971aae4b1cfcb925507aa0e25f2b4cc49b2d3140ce8198970acaf595c4c255fd9da257f2aa3cebf2a8d549675d95249dab3b0c76a52c59d863b14962531d9d7e4c72c0fd81f12f551663a49458afcf0bacbf34f7f877e3dfabfdd7fb12f54e269c4897ead375a6c4b85649ac92260a7cecee71f3938f671e91451c7e512c7c1516fa2de25ca7e4c1111f915ab673796aca54700d4077816b008e47e28cbc97b0aee25ec50e9196a6075ddcbe55839b0724c0a8cbc977232e32fc4c0897b13065da46eb8b8d293a4b2495196f72d7661bca4084952cbe56ecb7a8beb2556127c58e987b12e65134583968d17ce461c9568ef12eea35ec8c294eb2dda34ec7ca93f31b16463c6d5856d12ea2e8460e9401036a49fc614981b2c5e30947f39189256e56646658ce12de64aec91893f712f615b44ba986f13065dd4b4994eb13024fcc779935f26625aecb7689f1077e3abc8cb8cbf230a2e34a4e92c925465bdca4084952cbe56ecb7a8beb2556127c58e987b12e65134583968d17ce461c9568c1d185258bc7f392b728022e8493f981b184a4624acc8ccb19c25bcc95d81b52ed2375c7b48d7b0d5234ec7ca8d8b231e344495e9569253232a416193069de725ec2b689752d76186c8cb95e51302260cc379481093e25cc7788ef31dde3da435486c327e661eca9797ab11465be48a28299276a40dc8ef9565124255bc89695feadf361bc4c0898312f64fccb5d96ed13e20efc7579197197e46145c6949d25924a8cb7b9481092a597cadd96f517d64aac24f8b1d30f625cca268b072d1a2f9c8c392ad183a30a4b178fe7256e53ac2b6897528022e8493f981b184a4624acc8ccb19c25bcc95d81b52d265da46eb8f692eea35ec3548d3b1f2a362c8c78d11257a55a494c8ca90586514c157933128f14fdeb0a8cfb1a124afcab48d111a3e34ccabd95011b264b449d88da31b36367419183252026563c85680472f4d48c665f86a90d8646148c78dab228a4ed4b0892311a221ca45f987ad257a60e485a956926064b2c65a9297198e41dc66e93f72df242646858d1f2a314c1ea3c82aea53334444b9944d163a463c6d58cb3198e3374b7c8d0b1a3e34ccabd95011b2651949688d7f252e555c83b8d2f27ee346c84c8d0725324c1c84a91671b464c0c6cd8d9d227260e4190887717e652a449294752b1e579a8cbc98112f6260cb5d986f2902127cc3d8f692eea53acb768f95232e4fcab90c31d063e404a8cbc97305b215b4b498975036a0d4c4d78359232e46c47da9807077e5c82a75d4eb12ed520686b9480a9d7260c4c08979124a2fc4af2897b30de5aecb768f9527e661ec6c5918f171a527496496f7254636acbb491910b1e375c95494eb12e62c74a268fe32b765bd45f58bff182a4ab436186a92eea4e446bd95f9092a3bc48378fd9160e3e1c5d097ad28024bf4b5c92ff18564624b1795991fce4c044a0894927ba18947bf939b28c649548158eb9276a4f9c3f893d111365eac428983b2ef94c065f88b8d293a4b24951897923224aa4b7b8b1d1fc656ecb7a8beb17fe30549568981130625ec83797ad2d7230acb178fe730de46145d0987b12e65134b5d93911fb2500424a8b0725fa4bfc8c49599256a5dd4bb48dd72dda463c6d5930117e22e34a4e92c9254625e48c892a92dee2c747f195bb2dea2fac5ff8c15255a26044c1897b20de5eb4b5c8c2b2c5e3f9cc378ba130f625cca2695e52d764e447ec9401092a2c1c97e92ff23125664bba8d7b2ed2375cb768d3b1f2a4fcc6c5918f1b5608ec11f824104860d641a996452dda4fcc4b9988927223f6499f8f692eea601c4bc89250b1e3bc47c38eef0d521b0c7ca83bf13e259a491387df057e0ae47af95fd2ef604341cf8ea9301a43bc30d8621064251d4b08906b23ca495481587f10ffa4e9c77493d0ac8b3a547bf9644a60332fc6658ce12de64aec5ed8c1d289a4bf46bd8d3b26024c0c65a8cc719ba5be468592bf2ad24c149838d071a4234ccabd950128ca35fcaab8d2f1a22346ac1dcee31ef53ae669d823b0482090c1ac83531d2a5916b2282ab19f63444bbd8eb93075610e86b9842a9d725e4492849f29d6435cc2556edaa6a12a4253857530855aee4bb897b143a5aeac4ad56f30a1585612f9654ad775aec4c0897b30de61ecaf29615312a5aec65f986f230a26044bd89832ed2261460e8b8d293a4b2495196f72bca1b0c35493910aea5bb458e8fe32b765bd45f592ab2c5a61ec4b980a10ada5eb45f39187185258bc7f392b72c2a25d40da89f1077e3abcb9b8d3b1bae5dd46bd8d8b231e5a4c2bb8fd72c9a3da4227986b2a4a3c7c8228bf330ce582c39487232056309485a8f73231256646658ce12de6))) (q (ReplayFast.packedGroup 6 0x48e481283fd08a64d32c58c2bf2cd162be44f803b12f939467358e51242d561e4c289510ea2561c51f9476a3bb166c47d91dcab0356047af58ad80f643dab3bc97d068259dac55d79d12f562a64bc93d10b1e4d3ac53cd21258655a4965929720ee529484a98a59b46364ca80957b3147616469a52dda5ba2602c50d26b202e48e481f945d249d627ebdb91ad304562762b7897ab1371ecc3dc8990b1331a0ca6f5897b0365e12ba6c9810fea4302c34d4f3216153866989556a9b3166ca6c5861836a556a9a9d03f249d59e68bc9678a4eb12a42539047a05a3d848239274a5bf25c40b3932d2026575603e923ea37346e4aea4f5d82ce04548bb560586863feab51c07b247d5f564be924f240a40fcbea51119cd6444282fc1110a46052ac2bcfa52669618e47d98629e9745d447958638ea2532ac3ac97b0c62191491b4fcd9b1636046c8930f1b4a3f32a7ec97f29fa486ab70d29d12ea2e845d4925cb1032f94a478c0127e94bfe4c188cf25fd4a164b884590fa2409285fc7f50daa1aa438a4e479f2a0a9ab6ac4590fba1e1ab20d1450ff20ab2946c1d904f956e63ef95b8b01f43bc453814ab0373fb494e8ba92f6e2f9c93f981b12ed5e1e6d1983da12a516a949c2bf2ad55d4e2cc91c4a51f3daca4a55838e52560ab5ad2832d694bbe5f995deae0b5c146cd57e392e6021cbf1553385ba0b54ae657d19ebe4c7cb105571a08a4732bf0c1d726594e064b98b1d289a3fc2974c9710fba43a2c47c5fb26353ad68a29045099e25cc05080f5218d4ea665493a8a8b74a6ca2d94a52f3a3fcab11c46123894c464bf874926215176164945ca6ab1a949aa4e7ba08a13948e554b5930a1694a5a4e779cee39eca6a4e4d8b4a475aa56d363295a3932c49c985129a1d4488d53138d8623047595619930a246cb0c4f97a28a1c52c04c16b00964382b66c9810d525b32759c6a90ffe1c529fdc34b12fa1b0c87783432c513df68ba8f7cae93082cb4c57518da253e296ed14505b24e32b9bc6c12e6d5c36a1496dea76f0f0c9db5843a01a610ab8bc73d2e2d58c618c831d29515f7e73c8e772f9539f673e830cae5f0a0c13e566f9f4a59bac2ed01d2d813f16161901d2ad54e56490971eabab57547af4f199e3242849ca4f93a6fa0aa28d9c1b523654c0640b9300a50f23f48575393a72625f295cd2b9130147064c0892528e947464c2859b11fa4742c3cc9732dae61e28dfd1bf14224702ac3c9850b4a561a80ac1b5202960768db82aeab1326142cd9588ac6705c44c7556d894e55b27becf7d13215dae806976aa7fb04ec9fe4ff79cf239fca6a566f9f1e161c7d8525da8025eda929d25324ba28944bc53b784164edabb2c10123f155d65f2951b2f09622e1a28fa09f3f192c7cf5771a05a537aaadc97301da556ac3fd87f1b355b0616c96c0a7fb04e47af4ea1903653ba75ccbdb17ca3ae44bb579d878a253c4c255bf905a52128e8d1d11486473abd2c97301da563aa04c2c328f241b2795cf2b1e525eaac1dd83b12ed4ace65f92b72566334c66a960d19961cc4a4c9409213b3044b17527d92e23674427885124ba460c30c969b247a3c041fe954ab1072ccc59880f931055c2e7f18fed163a607c5835883aa9e620cbff5021a492285c8474fef92f224947f74eafa9323abaa4dd76f2fa53f8676485211fc15f9644f86c32f5558e64bd975b13021d0c39f8fd6b10b46dc2ea98332b8d5a5e4b883fd09fa48e2a8cc97109325462c3cc0f91ec54bd624797f8a69f4d3c4bc588d8e9a1d2c7eb4fbf87fa48e2b33c971160e599a8b1ce3122c5596651c9658a2c738bc71993feb06b3384b794ff9acfa46444bb575baeb6465a906c97725fa4832889d185195548368c8967cadfb1be444b55f7a6c65304afb557daafa479a9d4ccbf230a5d9ab44c5f32f854f7e39693deae770b0cb6f57c9a92a5fe2b81c2b905aa0ab2879cec721e53a765f2951ca463401c91851f5a92a58fabc7cbf12f1e25e27fed03f2a4541de83b8ffca3c3478451690d8ac13254c2529608a2f744148bd546788b225c28f2d1e512ed49be9c188fd2dc5470e992901eb0a71ca49f397ed9dbe4882bffd7ff16654e863ff93a0aec32424bb0547b8d521ffca3d56b5ad6a5fb4c2953618c9e159c9b095cf2385606601d9818ac171aa44c04f1fa0565892bb0c4572ec1434e25290d2b0d740ac9ad84132061612e6978fceaad70284ab55305ab32332a774cd311f9d43de0bd90f6a3cb116431b8f129d5306b4b0d539f8f5a4e7a850ca0b2141591659990eb16615df62c793ad24d160ee22c86372a453ae6944981aa6031a14a6f537392fa07fc9b94fe18b1e4eb42e256e99306246cb744ff39fe63f8297fc9830a7661eab5dd1b725f25aeaa43d4c123a943f64c190fd290d50464bd859b0c6e5042b5cc53324953f66a8e9784aa3325c43ee83fb2695426622b8467246944b69af968aa06f07dcab5573192ee165c31b97309d373a6c4c756f9a67e407a777c81d2e494c1e07a910ea5333f8c9484eaf99964cc667096f69de7344498453f784be48c615d96dea313021c908577381425dcc15453f3af666084b0691672a1259f2bc7c97717b64644bc756ed8666465aa75cca9290161ee4c189250d52581aaddcd211a65597e9f38edf274d52067f491852f6561be6c98d212b79) (q (ReplayFast.packedGroup 6 0x5c72cc1c45909915c76764971cb3034454cae597fa69a4082b4bd49f2d2d65f646086d52f5565eea2c85752b194436366910cb2f34cb4c975977822a059cc97597582224cbaa19c86710d250ca818c4132061471e4b98465238e65ce781922ea6c325cc3fc897528f6106c3689360b2e300e40b58146ab17562c4c2595d8c6e6572cb7d4811a0951064b9846f0c965102cb6cee50e3d3a864a78ea0a91318dca4454419d361fe47809440a7df25e4325846f27dd61de0e49876b2d72494cb4d7292bf147b612291ecb15f43bcc5792049cc72f6cb5a515ba2b647c4731932cb2cf059c7284e5d807e6282b8fc9210caa22fcb8f5925b24a2612b41c97f12fa07644fa96831cba39549275965b13634a2cb1c4fd07fa6282cb0c10f06155776b3995dca31759cc8c59508b2bf20b435292c4b2bb114cb4d568792e6011cb43595b82e6263acacc44b2479655e3ac9386a39f4e0c1d391ceb2ab25f4165803b2655654e1a08357067d48764bf83ab050e4872b68d8ed2da139fe73f8e79325d654622594b6b29f0d04b67833eb29b072cc3b594b8e56094c4be5949874e5ddcbee9057021e3d8abeec1d72fb9651e2b2897aa41725c4acb803b24156516b5397b2b28764d4b3e5619ac32260aca0ccc732135eccc848cd4a5132f6c4bb8bfb25122fccc9fd70b2f5964d6baa9934b27b364c9669786a3db074c8f6593ba28a1fecb38546792e61ffc7cf5179a2f2519cb3c5939826e0814a135937b1c6246cb275935a32254244bc8f6f2ce63d8ab5cc8772d7142669d6901921323d92acfc8272b3d64ce23387ad0f495896b708561304543469a893d521a25892c98c983124a1aa4925592f92ea45dc4d79064b25b209c36e88969d3725cc23787f90c9612948e352b98556451495c5021a042260a8d4d4b323524d72b90d72129513a764bb8bdb1d393a967528e9ab2573d843519664b24b206cc9257e993062304bf451e1a3c22602c94d1bd1ede4ecaa77d06729dd649e9cd902aaaff4034abf592591f6473ac91c2bf2ba9648603c80812421647e45d88c727a164761099564b2370d441aa898ea91325dc2299488a0631ca481859198fea1c7ac8bc2ef203964564be834500763a3a8edd38306e2476ac89cb3330f22cc29f2c72927c955f64be87cf2af964464ba812f036a01348d84fa983ae3ea490e590f84be25fa9d8c98311825ba29f6d45f27d962966828d21258655a496598a5276164360fb9028b2173afc75d8fd6ab17246cac58a2323ad6426bd993f30e62334ac83c46720f21e92c82d02b269a14d44305903af66640668298a6b1ff555c779cef31a6163f68228f86b1f762ec229902a9ddf1b4c77758f9816202d492758f78806086c91058f5abd65c12c79c59b0c6e4d22c78c25f252563464bf897109361f4431b845931a246d2844c8cb211157564b890132baa3d8a71ed1051c7a1c52c77c44b2d3542264039088a447112c7b058bb92fa62ec91158eda02e5a6cc75c03f12f9490678a9240b1d326141e19656b1cf043c0b39826a86350c47af58e5930a419c88d58e39306249c4c04e77a05640c27fbcff71cee0c2ac70c63712f53e667cc8bb3259252745c689d31769637e4be897f05761fa2c6ed0ef1159636e7ca84aa9f8325f401f8fc09f8725c401e8fc29d233a444b854cfa99e2602aa9cebb2aa55b662da96d8ada75b4c4b856b5ad6a25da7e2c1f71f8961e62819878ae331cf4b8c581b8ada25eab68d6d112e1569616c91452b4a412a7eecfdd30355f469fe97d0b12f3f74c4b58d99fae25eabe4d7c912f53f867688fe0aee33b0cbb85361a6c225cabbed77d12ed47d68fa897ab0a7614c4be554d9f2a55327f3cebf1fcd441e3fa9106aeb33aecbac588f9d763f5a7adcf5b311d422e8458982b01360244ba5861b0c225ca7aecf5d12e94d5640b9354b133205cc4c5583ab0625f278ccf111e3146ce8d98974ae6f1cf4b9b4f9f9f3e25cac45c1f931153aa61678ea8b0fb1d0cc3e5761aec225faba7c8cd2e9d497e2b6897aab3f1cfcacf57698e825da2931d5e506b5428e4c290a324c5473e4c291db1476473a855d0ab130962b613398aca14325e4850925e9cf73e9473d51bfa37e25ca9e3c20d278d56fe3a595beb02323dcc0857298e865ca2ac9c7432b2556c675f95b0aa231d74a885271a8ba49c29d9d3b31a4d627ec4f96e0b1af25f415d933aab17562c4c258d5878607fc9fb50db9d7e3b144c2891b21b552c67198e2f2961634e65586ef195139d67a292eca6d322e49b44f8b9f1655ca720d32d304d53360da94cd2691424e8ba90929d133a247208e74ac471114b1158d1ae6a4f2aa75d4eb12f939367268984a82726044929412b19f3dcc8de5441a8823d92c66d00f24594b9e4bd859b25cd632e98f95e0b1930f0cb91c2e727154c3e6c58d81261e36446d29722ae7f3c24b9f58c7857a0ad4ae65107a28a1ffc88396709df71bb481586e91df54ece69495512765631634e904b0e2e1cc48f758c38b3623ec8ed58c18602043c17f94ed1cd6529ac5fc97305b2014c7304e9192fe0afc03d98bd247e48647368e90b17b25fc15f807b249d62ee4ff91e2aeb32304bac56098e7a582297ad2f512f5607616c981cac7325d47d28f8f2c7262e6b3798b7939e47eac5ac981124a119cae353a7a7ce3b4c9d358b38c6e) (ReplayFast.packedGroup 6 0x26044bf98bd03b225f43618edd317a4c547b497711fad520ea4194e6b37b136c26c8714afc304340968ffb2fc2609aa0ac3bf057a0ab2bfac94f104a16949c195ed2fea1d2c4bf4f27a5a23f32807c20d27d655bc7fd4f2b821a609ac46c94f311a539c4bb4ee7a07e48ea805d45d0f8a0ab2750d8e720253a1e1d397dd20415396926884329c95a164609242b3730c94af29020a1e35c848785167894e12a48169167130654d4b8a51678fea1d4497d94f8a6df0d547cd55aba61656aa997c0472165578e48d8980aa8f3f5cb1495471daa43bcaf157959c62043cbe596ad2f294826904810f265d3d6e8158f5b26dd57765d08f99254260945f592ab160e3fb4bd68be7230e5ef495692b72de6338466595991d725e12895c9092255432e4c0873f2195583e98a868f26e55dc676290672ee14d1e7928f2327da1a0c4bf93472c09577eb3e95df2c1e5772779ccfd26163bcab51c97126fa5a8a794c8172e4a3ca4a42521fa43e3e3cc3d596db2da1c5291ac4570be61eb491a4f9d92fa0ff47ce923aa6a325e42c7864b26a1393ea008974aa835504bd9565f92fa1ca4b2f4e459c8a393c856555d92ea573409894d4aa7f1b54a9f825f2aba1f22c10d7b330425a9c8b3556b858655aacddc3890daa66ec361897d337225ec1c7838d06ee5744a90897713025a149fb82bb1f7225cc7ca9085270e564c4b8903f1cd23a1ca578ea0ad0b25dccdc897f2b26113c47e89732dbe0b64b42945d1c8e25c48da934b201618dc7739690b3731d644c04e87aba2127c1c783891302655c81f838d06ee05e44bb959312fe0afc95a924f13063a1ccdc59bbb37622544bd888d111222147eb8f2b12f6253c4bd897f12ee539c8078982b37766ec44a897b0daa0e24a908889110a3f5c79586cb1e4e25f49fb9831057625cc8a2941512f24cec99e59bb92f63db47eb4ea19d4225e2cdcd769267225facdbc56512f5592e492964aab071f74ac14f7b90c63deaa30d45d0fba51844b854f3815653cc90851dd92364772cdace431ede5092855d383074e42aaa56d2192436517498a92209c87438c4c04e499c92390ca3f510b850609fcae6517783fe0f0c19f517b92ea41948bd9176a87f50fc88559adaa42082ca3d50a3b1c6246c851521596662cc4aa7952b2c69584e76896129cd30d2c4bf81d91ff60aecc6b9007222156264c287412b1162dec5b8fb0a72b232c32a894b272964f6a80993caf0f364cbc3504f9e22413ab13c6d52c4d39be7378e69242966a616181f72cd566c64ba8b9f235a666a8c5d8812f795cae4b8849b2e5555963659898af630c14183975eb2ff65fc4c15445a8ba4eaaa8ec1b52a3966ae75f8ebb1fad663e9e8998f26d963de98a98f6b2ef65dc4ba56658d4e5992c67d8cf27656596cb28d26a9e3260435494f0b32b2054a6c52b5857e3e4a958d2b1256a5a9c66559b3b3662c6c7f1982333265eb42b6897aa14b2f6cc40596b8d86260c354959f32d5546eb949842b36766cc58e8fe3304625eccc9856d2f5955d60c3818b239566cecd98b071fda608ccc997ad0ada25eacd9d9b312f6192c24795d112ee18dcbfd59b392f666cc4bb957512f6123c4bb86372ba2193cbfd5575b04a55d4baa8979183a5e144bb8bdb130625d4c1297ad036a55d45f28fed2a362c1409990a52ba205e44bb89751fda2c140998c1d2f0a2f6c5f29995036a25eccd58053288a3a747b697b11fae65444c057b1a03a028416c97b12cd142968529565009a548483295e502d6462c2098eb3130142964c1897902f225dc4ba982512f6123c31b90a5130666c48828981118242facd8c97912ee25d40998c1d2f0a2f6cc128be52a3655d40da906502d6462c20999b0a14b407485299a912fa2304cd650a5a14a0284ae8898312f225dc4ba8133183a5e145ed982517ca546caba90ed036a25ec247863711825feccd684e912fa52b416183bf055e54cc06e9064b367664c2b69824b36357944c190bf130152b605088c12c1652b2948cfed252166be12f90bab35b25ecae897fb0d86193c27684e9304a4f9438c95750e465422cd5c17902f64faa7f0c63708b224247f0531baba20f1491b50df877e0f044c75059ab26442482c4f5b8e4e1c947ad90df263566a6b6481fd1d393a9e753897cb34f08441098e9ca5775b2495d59a58d864f02cd1c05305b253d2cd0c49b2f75506ea908e7712f93a9e8158ea728355e2ea4c92b7199642a4bc5599f9fde5432abacbf317b63074aba599d9cd6493c99680c7028d58069fb897c9d3b3a74b0055318e7a54c2a8ac1552a295efeaa791a72f7e454a74ed33d1d39666e5d497b6aa3725e45f9817d2a356666a3c82c31f25665e60e97bcb32b062c0bf8bf32a37301ca8d551daa3a5802cc9ceb9183a5e12cc8cdd7071a3752cc7c64d27a142ee9f598b09e2f01ec90851a99306618c4c05209a4123a3c8d44f0d9e1a3c5c85d598d92361d04479572bae5625c2aebc97d0586575aa56d1350e2952ce90494b3295941663ff90592ed5662e4be995506963feca3c4e4d930a253c7265989874e26144bb8595104a473a923c983248e2904925542b92fa1004a15598792f6192cbfd59459fd26512cc2d25131354fce34c867f2cc94a065ff8c14af8332fc8c297c0af1f32cc5f8897717b65e3c9408fe9328b65149f9571d9d8e)))) (q (q (ReplayFast.packedGroup 6 0x4abca4c8cb3301a35ec4bb8bdb12f22fc4bc793d519fa4ac48a899b9232234148a990a92dee64a49458d1b257a347c9848ef31a6a55a498690a71f9e36047ef8f26a01f189caf1951112e2125424c902d0c5a23cc9c18c1d0c42126c247897305b22c147f6929d25924a8458e8d3b1a2226047ca856d0aca3f5cb12897517425eb45c686a717d650045f392ab230e5ef4956897717b63ae447e88fb2f0a25fc67e8d7b2b323e0cba4983104be4ac4a908dab12fa32a4854944f29be32cc98a91512dee347c9619569201e66fcc90897917e25e3c9cd93d52c06464468291532516628c9848ef32af6555ca808d7f259a36547e6930d3252043ccdc93fb2f95403e9fd900e9c4b230438f4ef1a3be3bc477c575193021aa441694850d7e25fc8b68ef89de33bc4a2f4ed7858607fc15555118aea54441e189811dae54441e189812ea238948a287ff12e658544bf976912ed3b5ead187510eae1d0483395cf12fe3b5c460897331aa5954ad2897c9c4b15d44c086a92bc6477c778910913021aa4af191df2a220b9c4608575078638944a78edd25de4334cde820b271566f677899bd0e2a25cc76b991d1ec23db476a96051ebd43362b68974abdb49247888fbca4eb3afc3699770aea354442ba82e713023894af18951094a129c25487f529f25d4493a8973205a3db498a95ed0b3625daaf6d5ed2992212c866834311824c544c086a92706212c7fd968523725362866d60512ea64747af54d98a663be2b1ed03f2c793be6cb68ef89dbb20544c095e31dba15d483394d912ed5446a88856d12e954462b2894f13025444a9086c332aa25fcbb48976aa2315d4b14990b20ce189ca889693219a253c9fd98e72bc6260497788c10d522094712988d130215d4c85906731b625cc41295e333160e0c1c6837d1f7625dcbb4897f22ce06d489994f129e6420a8b3c9812ed225fc4a790cd2c522094af188c10c4e15d4c85906711e63d4c3108f810d52636c4b989792736459c7ad96952c29662e41295e3129e43344608627130215d4c85906711e64fecc7386a931b625cc7ca998b036a66644a793fb104a03bc07694a32e1e25facccd869220a011c82591452f4a528cb87897eb317253c866882526d658a4af188c10c4e26042ba990b20ce23cc7a986211f024fec35498db1f2a25e4cc5894f104a578c31389810aea642c833970f11e5662e4bf998b228a4ed49ec8f5ab31725e44c086a912e63a1c80990c7208a420c3f898a912ed62364be988d007625fc0ec82cb2d52662c4bf82cb03b20e0c1c582eb05d239acccc9125323140f64be897f03b2097c888598d929e20944c095e30aea642c83394d912ed544642294caa9e74514b0a54a3b2924ec2c34cfb5228a61a2866d8db12e6253c4128e251302578c7ca90cd00a615d42b286271dba1884b49906711e64e0ca5194f331120b647bf980712fa5444cd78e95331a5f9c086838907820d1c36196c71f1e40f48c18f61208a5dc487890c6aa2326044bf976912ed53cea5189810aea3b7483385652d26188431390cd31b63894af18f95094e54e4a7c94f313021a9ca889315104a253c47993830eee25dc804897300a6601a804d80d201225cc029882513023a5ccd68825228a63349ec828b2f86579492459adabca5eac8778ea1215a431c9cd92491cca5f0a804c25f29d953ce4bf976912ed528e41295e3129e26042ba8edd20ce53644bb52ef929e2094a7195ecb31b25cc0299807335e3a54096810d2fc20e24b639827029e62faaf6d3832bda66344bf4ff99ff24bba866c56d12e9636e251849f0aea3d84c6d90cd130225f40fb82c300764cac4bf976912ed636e4c086a70da61ffc84188c133794336251849f0aea3d848668f6d1302419c252894f2e3e209471295e31f2a610cb28856d2aca25fc2b293692ee225d412f82bf262a0e9ca768e6b05021ecc14489770b3623cc8ba8f7731b63a549e3838321be3d7c1a397e0b1b7260498987ff09b2420aa57cd2f261255ecaab930d2a0235fc793cd951e4d3896712897f13025da44bb59bf92e6014cbf14e2580f638947149003337e2604af18f95295e636ca51898129e666fc8a287f52c29528e4b984a3094a528c74a9009057e66b419e833512fa64ec4ba88c10d524c4ccde95c720a24414ad7908320e23fbc0bd93cd21c20e9c7d4932ca9e762b47128e2900f6400c7b494f3208a574c1bb897729ca25e441289810ea257d435482bf205e3b547eb54e593025da4a578e251c52400ccdf8f691f2a528c74a98bd20524c5476b977129c953ce7b495e32b5e3f5aa72c5751ec152be4a7882500f638947149003337e3da44c095e31f2a54849de87510d9a56344be85a9059623cca578976b1b738947149003337e3da44c095e31f2a636c7128e29337e2604a7294f32ed225daa79cf69130253cc2548f2d1c4a38a480183a7262a62f2796d7711fad636e4b984a51d2a0afcb2088c11fae1a94cde95aea9cb3e5425284df09ba528c74a9028a9e762b44bc894f29e62094cdf8f691302578c7ca8e952c2a45147eb96290d4a642c9da97710eae5394c6d8f2d0dca3f2c96b84aca9e701ec7128e29200666fc7b489812bc63e5424d848f0932528c4b995212c2a3f5c35291452ee21d5cc6694f3262a1dbc1bb98bca3d347a44be59bf930225dcbb48371070e) (q (ReplayFast.packedGroup 6 0x52aea55897ca9ff2414a7f56b9ad72260aa5ad4b5130949ce3a19272a19f433c4b957719d7e5dc28e9d1d3130948d62339234a87f50fc4b8532388d2168c991571f92925c7aacfc6cb2b3d5d6675e9758b11f3afcc4753558d7e4d52980c73f260161f62c9987cac273b24b0956e9add25c2ca578cab2c5a5b842af9822add32c747f196e10abe608ab16c6291302260c7f68b07091e18dc7f18b1b2ff613a498951699ed2435a712c7f92a1a1f22b85d70b160e3fb471296e122d2608a712d70b160e3fb494e92c917d63074712962d2f7a2f6cc40589f983a3fb494e92c912e62c74a2f944d313e3894b1697bd2dd25adcb469169171950b6229942cb1331b243a79898a8d71b04a35570bae16123c58e8fe3253a4b2460e93f50ac25b847128beb29ce58b28e1c1ff0786470aa73d0a52f794fd692f94d2ae17307431b970b27ea2c747f1929d2592539c2c791bb328e534a9facc1d303e539c9648f99293a2e842af8b8ca9cf3894a73570bb28e15b4c1256b7974225d44b98b1d289a5ada97bcc1d17423e644bc8bf125ee5c2cb1696e127e953564bd856529aa25ec4a794d2b27f62f47af54d397423e64c128e25183a58b4bde94d3327e5ba2a94c7592a5153562b6897a9de34aac77854e7ac5a534cbde518bac5a2f6c8c55347af7a58b2778d18b2c594fd69fa97bca9a72faca4754afa95e2e34a4e92c929a630747f554afa95e3e645d095ed8abe25eabc7cfe325395ba65f58be7230d52be60e94d31fd54a064bc8bf123224a02a69d2a125562f6c5f44e25a5422fac95554b5929e2094a5a53f597d62ffc9fa545f92e62c74a26915ea90b25ec75cc64b25e94bde5f8897925424aa4955919117ba2fa298ec74113013fe62b38974a5074a0c7fc53a9a75225f27c0ccbf198e5502b35c20b2cd566fe4b982d9337d66363d68ef723c1403e89296a8aa231d5c4c055e39f2a578c4c0951112e2126c24784950932283c4b9902d201e1aa4313862d0c4215d48338f6111e666341c18f8111f225fcb00931d2ee225f442198d52c513e061c583831ec2260483386a9205a0b9c7dd93b1118215b47c091092f5a3e3c79a8f4d1e2225d4b148ef902663d4c7a191450fe226448b982ad1eee25f4adf86e512fe598ca0a82b5220a414c43c887f11024bac97b89772fa648a4771850f1d71663631395e32a2225c424a8499205a18b44c0857520ce23cc9c18f610c42403c354849b141e123c7ca998d2bc654444b88495093240b44c0857520ce3d8480786a90936283c7ca83c3290a25fc12f94bd12fa517cbb88e2529a6578ca8889711302126424a902d295e23042c196e92bc654444b884950932403c4c0857520ce189c816862d11e63e5424d8f61078652144bf825f297a25f4a2f995f0d524c7424793832ee204f4bc794af1f1e57b44b988531de245143fe87f1282a0ab415a9347301a4c7ca73831b06460c844bb91751eee646c4c794d503724dbc996837f324157b64c086a9111657b4ba854d392ea233ca6985810a6646749f3598d918215b42b28f8122125eb44ba998d2a8e58a409990ef1ea63c3c1e083bf278a45143f898131f1e3eeac09c97f04be26043548ed512ee23cc88496291ea643bc9c1980d2f5a3e04460981326d2513c37290932cc63ddc882906b056a414c9d8506b92ea25cc90b8e6b1d2e4cb483581b520c9604e7fd897f04be60344ba897312fa604c15d9479242e493c7358eab1d2e394ca51932d218e00e4a6d8ea52d513c3e4c086a91daa23cc9c191092c5243bc18681111ff625fc12f89771ea660344ba88c112e65a147c78f0f04be4424b1497ad11824da497d86e5228a1fc4b319415055a424c88282b51eee414c9d84f0f92fa0aec95d924f228a40fc77c8f0f24ad5806a90945f2c014f164c086a90e3e4bec9e28e74a0a725d44b9831b06460c844c781b91cc25e6a8cec6e50dce25f48ce87292056414c86c8ef71dea48eaa57c9810d5240b4b42578f8d525a1478888c12dd15216354948512fa15b40ff8975027a3b54ca74e2593021aa493886e31c49454629b94d29d734f4492854e7917a21bcb745565ac8e653abd6c6d329bd5c1e76f9706ac4b5ddc9d858b992ea3e947c798b8a01f403cbce951112e2126c2478495093240b45828fed1302578c7ca86270c4215b4b4985651fae15d4b1297ad171a1d5cab294e712ed55964b9897513021d5c3538f6d183a0f0c1b88383070e0b64688897f19fa664c4be96512aca513ca6f9315301a3ae414892171cd641accdf8f189d7360347f6929d25922fac5f3918725424aacbde92ad12e60b64cc98ca929324ac48548d7b12ea50045d08dab163a34ec4bb8bdb1d725e1465991512dee347c96195692f1e25cc4ba8053337e06d4bf38e611ebe2304a2a977724915e3e4bc8bf12f1e4f548c899b91a0a454cc94928b1a36628ca574f19afce4faa835ce97130225e4cdc8f631ede41ac2338f6512f23c6429a9246b32707dcc09500faa2225c424a8981201e1d5c7eb500f8c4e578ca888971092a1264816862d11e64e0c60e86210936123c4b982d9160a3fb494e92c925422c7469d8d1113023e542b685651fae15d4b12900f12ea2e84bd68b8d1eda1a9c5f5838d071e66eccc9940117ce4aac153917329be461c105820d12fa32a498a86830cf65ef46d5933d3086) (ReplayFast.packedGroup 6 0xaeca359110afeb62749c5527592e20b0c4bd898112364bbc18a927510ee4ec293ac9811cea3a0477c54e38a6a21dc4304ec392e63b741738f6d1d7e3b0c76291b712f6538c48e92752fea581498a9047290549d676e897d2b7e25fc1d389731eda46dc1739605262a49d44c04f3d9e7a4362a71c973219a3db48db97e712f151ae3ea946a9dbb3b74a71897322f60f0c7618ec52c0263544be931913013b764bf86d31db943eea2e82bb21f5538ea71917b0d4a0f0c98a8f210d061a144be897f03fe097c15d94bd05624514be2834511824814b808e392e361a0c4be8373220639549bd571b92f65c6c4bc8f6d22f61a144bf825f0d0625f4a5e81ff05764c541a292051c724cf4808913107860ac48a28f230d4a44f486681310d0625f41a2917706aa0f0c0ff917b0d0a25fc12f82bb05624c548088e9926e625c446091450cfe3c84acd971b12f21a941d283a12c3a25dc9a1859b0c6e421c82f8efca27b0e7473598e327b25282a71c6d32ee22602a19ccb51fd1566e46086d322f61a941e1996d228a566c98c8980ab3725f40ff8edd12fe097cacd571bae363b1475f906713014d5632697baa3c73b7c8f1571b92f65c6c9aa897d03fe45ec35283c331aa097c15d82b1228a50cc4b88ed526e55c6e4bf86d32e3550ce4b9864b2bc620b43529433118240828bdd17b29c625ea8bdc981129a618c4bb5087ab2e25f4cb68efd107e421c1a08f8f240a04fc8bd4efd92ee23ec77e913d27c63d92a41c97731aa25fc4168ebf1d8a253ca414f2783fe0b0c7934e759cea26029c5d8d503fe653c4bf519d92fa1b8c8ce59bd92e225ecaf192e712ed41d648e9074a7db3b0cb0a80a112fe3b5c9f6897ca19b25ec2b689749dbb4c74b8d55abab563bca793c3c31f2547b68f6897c9f9f25cc3fc84a52bb3192caec53198d064c62c4ec13d313a25d2853d01d2832260273cc1ff2e75550e60e97bcac7758ecaa14ef592fa07fccaa5477930a1d5ca3b5303b06a5a9cb79580b891e18ccc0559b19fda66c45c64f0f85863c3a8f8d3312dee5a9eb538cc6a9d325cc16c94e8abd333ec3ba8cfca2ff25f412281d522fd5bfe92a966f24a55ae688495c2b1d7100cc75524b9306492cb5c96feadeb4d7cb8a4fed9fda5edcb7a95e925213a068a2906d13e20aaaa3dc56d12f548d67528982aecb4cb4bb28f62a60f3a944c158b7b16e25d2bc2cbdb2f0a25da8cfc9770b1e467c9839234af0b58dcbc2919117e65e5aa5fd4bf290d57de1a595f69c8b3a944c1510ba2164cb2903d2071a3565d6acb9974a94725dc777964d1ec214749344ea592f63a94a3c8201203a3aac7b489812b3e3f5a752c981069600ec1618ea523fe528c7bf94790402407475581f711823d440fe937d279a3da4a9086a90aee435c72286a906965c04a3d912504b6095c8988975021e0454be597771d020c7c8359021268647c2722ce45228a0a644bb871f2ed2449412d964f021e4c0c8354e458d520d2c46089731c8a021c77a9125021e5f2cbbb8e811cf241ac81091f69deb25cc4609867036a15b44ba4e758fea3be2752d479040240747558f691d4a209c7eb4ea59ed25484a6dd3150aea15dc7eb86a5249a40344c054a3a8f2080480e8eab1ed23f5c77789809d5725fc0ec83a7317941aec719248b0270ebc1d8946caebb3d949a6975c9e1f00dc9ae5425a84a486aaa3cd1f258655a4c518d1b314e55ec6cd8d9d229221dcaab99291a5d4dbe4b98b1b28e23fc28ddd4012f6d45267ef9148a9cf419cac557efafde25c29fac7ef0f961f22b5bd4012f2d3cde7998f3723c5608ea56948eadc326043ff95c6a54b4a44bcb53dfa7be4eb2b74d61112f1529eb3d8e7d294d5356bd392cd252e41dca5290951b46362c6c94e4f97f642728c5d521222e1b54b6f570bae16254c8c54fe39fc65edcb7a95e92531462e8c58e4f2bd253544c296e931122c6c9528e4f1742157c5c652a59fc65eda727d4d5130a5ba4c448b1b2f1e2ea4727918b28025eda8c5cc1d23162f6c9524e4fa3163074a6a89852dd2622458d8e4f17b64a92727d78f17525bd4cd88b8d2531462ea6a89852dd2622458d978f17b64b229c4d38912fd5ba6b74918aa35b5a34bcf8b8d235a393a9c4c68f121259649c44ef1af1e4a74af6cb1d1d722c1a8c5cc1d231657b47318bdb254b4a9477855eda93a2e34af68ba0a3173fd4a5692ab23154f1676b98d5228a571c4bf53479fea52b4955948f268d3c9679293c4a2bf5e3c8af56f799c65bdaa25cce328955bce67196f2a5633384a255599ab324ac2b16d59919995266a4c92b0a95f5264666562f982658babc2cc132f093e667cc8be89cc73e645f552a19f324a82964d2c917d152b69648bea9feb4b24950568dad1a2f9a7f6cfed1fe94a767f6929c9fc73f8c7fa58b3b16625c2a30c7c128c153f6a7e94aca7e74fcc7b04fdd9fba398ac7dd8fb12f9533e2f894ceaaa73b0caa956d98b665b62b00d67f2c015a8e71596a29f3b3e744b84e699cd225f2a8ac1592a29471e8e38980b2a707e4ca958d1b1a225da71ec0511c7964aeb3f992aa7db3b149f656b59fba5ad2cc6d98d130145464179150af5b209cbd6512ba25625faab5c1f72ad5560eac1897cabaf0844aeb59a3b34625cacd0d9a112f562be44f98aea41718dc90558c3b1862612caed95d12e1))) (q (ReplayFast.packedGroup 6 0x43e4a4f94feab931f64ae453ed8aea5ca4aaed00d262d41d6ac99842a9c75ecc5ed9164a2d34cc48f89305196632fccc98ca8a72318849c8989cb27b347cc9e54dbafce25f475297b9267e536c8b49332a9b74cfc9998f692212536ab69d7b92da5490667e978524815a1667e8c1d2512490665991f132826292970cf5124093f067e08fc925c2102ac1bc941306d507ea0f9257234a49047e455f1929e4c74af857f58dca5eaaa4dced3293547c6b1691f0ad2f1f74cc1587f9b363674c3f954b10e65a5aba8d1a71fe148967339080ae875b44ba19879063a4892b61cbdb2f2d629667e98a49fbb3d5c7ee55b9a60a540aaf4c5db0baa581a931d50d28d53f567708edf33055cae01d803f2e553d566d591852eea1c446bd8cbf2ad2596ca81d2cb2662540aa95d52b32b9526e76f949aa11f260c9b488972486423c4518f549f7f3b847df4faf85d63fea74fc34b2fbe0e9cb3d8ffb1d3e3ebc7ea835d24c547ce76f9016b187261440a98c2a983530492b4fdd8cc249b290bc97f03b20e9c90b52e592fe5bf47e0932b0816548497288971ea65642b7ec6e12df9526ea4d8fc0afd73b84b48507f826241fa7e9c8132a723f5c44b883929bd5d6e2258f849d1b25fc0ec83a7249d58f64bf834b03b20e9c7d1963d249d4e0e31b98e11f124e0c92d517992e639ecbfc52279bae578c6ea56e98ffa1fc4c54589d9fae187cae552b3aade49ba845c64d0c8a430aaa9cd3b102625f41a58cab21ae3da4414900d104e463c5c6949d1fea20946eb89851af64d7c2b6889112ea2e84c128dab280252b4aa992ab255e422c0fb9479197e5f9c086897917e23e8cb948cfb160e4a444bb8bdb183a4a24bcf976b232260fcbcb97bd19664c144b98b1d25664c0c8f899412a226272845c829104e422c2b68975280260945c68ba1104e20a44098825130a435cb4996e9160a4a44bcf89712e522fcc5fd89792fce1134a4a949d1fea52b49558cab201a554c95788911b5634ec4be834b1ed2463c6eb8d7b26be5b240da93331ebe61c44bb8bdb2da6489cbb585990c6e5e5c58e95ff2e8645e4b178e8d045e5264bad8cbf1eba455cb2d8fd32fd63d8c7ee91f301ee32cc7f493032a82512c95f95692bd256e415d96d923aa49bc149828d2b1d57a64b889770c6e2f6c5828d3b12fa0d2c6558b8d240a00fc9a58c1d302a341c690936719f657a4b618fa2a11725ccbb58976b13b4afc68295691a424d9ab74c97d06963da435482c32f7225dcbb5897301425b2474093332dd149664b9808501da42c2cbad56f06293e9e4bb89091f0a3e9ccba9258b193082cc64532f9c6638c44b9901301424cba93ac34505764fc2cdec75128d554fe6829546aa27544ca9f503784be0aec81b579992fe33ec8c78d052f315bde1e19756abd757acaa585112e0951a699894692ded540e68f9503307942265fd97849d87347c95f993d9a6655a4abd993ca82f076411453679af656ac98595571a6a35fc9b35619a6be586282ec6a532d94a2660e897528026094bcf92892f09405680a8978b1c3485ca76921b12e240fca148637247964fe654897d1fd25204b7b98a4a50f4a1c4bf56058686639acafc8c1217d63be31b98eea49b05ac02591f89c7b0ad415e98c7131e0d4c81a52efa5022f74c4054af996652bacc1c63733053b561d396e2a91352244bb595385ce654a8ecc8bf12424762813c8df11c223ec962980ca80f25dc4be88a7280e409c7b293ad0a3e49a431a897aafdb3b744c1539993020afc88390c127321c743b497ecab7f39b48635511a5225e5cb3e8cbf2ece48549454edd8d4a3b7417395112b7e25f40ff83410da6230481e931d1302246c3ff8ef912f61a94416931d12363b54460834105ce4bbc18a8877249140f64be897f074e0aec81e50cd8d4a26043ab90cc9c4f389c99e9276b30366044b850cd93021ffca0955bfab7e25fc12f86bf2a223b7417390cd0d4a0f0c75f8ec511825c0471e924d2b7e25fc1d3825f05ce3db4caf8ebf1d8a419c4c0595fb2be5814c9f524da49a419c4c0524d92e21c8c39495bf12fe0e9c35f882d0d4a3db4926995f0dc61b9cc06897731c241742298f6510ee505c1ce98e32491505eae8933d12f625e432594169c7b1c9c39288c12b7e25fc35f882d0d4a0f0c1098e3d267e25ec761924d0dc61b9c8444ec39d7e3b148338980a113253c84495e312e220b44bb859b302250fc27f9092aa2354444be8ec3337a49d4352882d123a0f0cc4e82131182422cba8589db13a5fd44b88343078643344b98ec312f654444be8edd337a49d4caf86bf0d4a20b4926891d2b7e25fc1d3825f05ce0c54460968529c6492483a8f8f2aba3be473a91452ce250549f682b5233a1c6c8829053036605a4a3f57f59eda54444be927532be56fc4bf83a704be62f47af8edd2a2225f493a995f2b7e25fc1d382e72c0949d675f8ec520ce2602aaec63712ed66f64c0875712f22304a88897d32be1afc352882d1dba56fc4bf83a704be3b0c4b982e70786260448d99bd05ce4ec443b980cb37b39d477c9751228a0cd49b893ed2ce25054a0e839d20d20ad41d88f8f337a5572a88cec31dba0b9c41686a503fe0d0436988c12a223b5493a897b0d4a433476e83c312e6544476a82e72fea253caf183c302620d040ff82e7329e25fc4c0825f074e) (q (ReplayFast.packedGroup 6 0x65b479052e1ae962604970935f13061fd4b7a971133561aa4a869318a5c3254c4be834b09365d2c325948312fe0e9c0ec8fa5220a3feca898e6905760a8c14d94791e4b3a3472991caae97520c4bf83a712fa076467e8d7b327232ac2c58ba1208e5e3c5d491bb12f22fccc11974b1e4a520c4bf825f12f204cc4be834b09365d2c4c1948312fe0e9c0ec89810c6e1b543fa82bb1cd63a3481f922b09a266a4c7692e1326d3c9615d825f242e39ac1a58f25197e28744c188c117b6500469d8d8b26be162c5d092a1208e5e3c5d491bb1cc64aac9578dab1a2226047d291051db215942ba8133183a2e348d897bd253252649449797215232cc8f899411a0a551c6eb999106fa246c8338fbd1f1e44cc83291e1050a4cb2792c97f04be25f415d93ab03ee5a0ab73d89b245d48ae2c58fa5220a46c44c182eb05d225f44b9922b28a646dc9da97e3224a0a6c808588592fe0b2c03d8e8cae9725e4a41897f074e64e44be89810c6e0d2cbf38fa302225d2c4c1948312fe097c882858b1302520c4bf897d069604cc7d2849b2e720e9cb71891b104a66a44b9988502d65b9c832574b9cd20aec12f952103ee3d44a3c8e8d2dc60e747b48e55207e253cc7189831fae0ab48ea974b2c5223043ab97ad228a23dc79259a98aea260476c950d09ce1384ca8903b1fad62164bf83a712fa0764274949b31c2529c15d8e6aa8d34c14a3454838266520a722ccb323e13c9eb86923ca907520c325897313021164c9c8dab12fa162c5d090472f1e2ea48dd8e630c6e4414b5f96c91e4e2fc494089832ed2249446086a91bae3914136825f310a32fc38882d93352571c98c85c91cf664c49348f951e2a47ccafd588599f6162c5d092a1208e5e3c5d491bb1cc64aac65592af1a7646444c0918f1af634445ed97cf17ca4adc5fd90a9213a4af4ab48c1d2f3139164c089830d52520c49296bf0c9625cc4be8e4526be0ba417598852e2139164c089830d52520c49297690b162e84823978f175246ec731863708b25afc325897312fa5b24793928117e25ca4c9c8dab1c8a32fc38881f733524314ae396df0baa50a4b88908b247939166eb89810b162e8495090472f1e2ea48dd8e63255632ac9578d3b0c9625cc8c8897d0696463c6bd8d1117b65f3c5f292b717f64274b2d9835257a55a472281d9074e4fdcaff92611ff607f42e496cd236e60ca722ccab1a7626048c78c1d2f31422e76990d69e4f17642e698712e224d7c937925aa84f49bc92d547d8aea5daabcccd8b19f635ec68889812cb64cc468f8d332f3255ecbd99501198e4ee46598d9b1b3a58dc19188753269520e4c1856512f225f41a589810c6e4414b5f948328fa61c4b6482010066509c4b9828f2b263c9c902547d93021aa44bc897d069651f4174935f13021aa4460976912f25f9c4be858b220a13a4b64945321165aec8db949b267a3da4bf195211c8a593cc9b91450aea188476c8fd724d6587c835996d201a66349ce946ea8fb25cc50884d109c2564cb7099371ea23c9cb695483a20a18dc4c0897d08b2260c35488c112f2520c88286371f4a162c4c0897d08b2260cb5f8d3b2ed2375c5f99401208e2e84bc78ba9237615945c692992f3e2fec9508e63255632acc1192af12f25f9c8d8834b231e35ecc9c8dab1a2213a4b64949b30e261449378cfb17b647548f29797022251f4b179329293242a495e9569233632fc0fb99a9218a4994b6f548392e6284426884e709c2105c209959321ae520c13698712072080499f9019236a1d948f25483930249bc78590190aea520a915c2e92fce13a4a2991b7337d5b7693796e3074e5b72793cfd7262a5f128cdccfb1b1635ec68889812cb64cc468f8d332f3255ecbd99501198e4ee465997a72eaa6192845c2e926be25e4bf3858b1f4a441427496c928a646dcc38933d2fc6021c154964f223e0b041d781852a664192b5cc8c12d715f3e6698cd52f9e583439887392116466a89bd137276938e626889729c4f105cbb550fba28a0b649da8982b2730f0cc9c5483a01a40e2b78d66f248564e650e813d12fa2604c9c96f112fe520cc6a825f12e6192c4bc8ed90aea260c8299656a9075bc44bf898104be64e4af2898330c63b642ba950d2906595c4bc56f185ce25f4c9c96f113020d140ff890908b20cfc4c196cf262a3b642ba93ed201a46744bc90fb12e65b7cb648269214e043471356f1ad7e2602c9cd4bd12fa0b9c4c0910503fe653c4c193152f8a64e413696f11c725b244b984e1313938e6c3889792e523f5ac9cc98112fa651cb5f81ff13060b9cca793152f8a073c0ec858b220a64e471c845905ce18dcbf3926f1e4e3c4c8f9901924561d0c7eb4e3992f2192c4b9949b2dbe39e493254bd85ce25f41a094bca4cb50a49a55939ad7e07fc4c182e7329e4c54be29769039e11647ca848f09321254723949532720aa44b990d71ed65c5416082191ebe25e40bd926f24ca54ccafb56f19f2a5254c9c96f0af8b1cfcbd654bd83fe40f2cadcd271a52633c144828132b5442e4bf81d9074e485c735910aa1135e7c8444f059e0a44fa790ce43245d4c662ea85d723bd45ee3b091b4a907260c4c086a9124a57a4a78584f93064f64c2751f39dc247ca823cb1d09d22c6aa43d8ed290d414e47d94c6b1db00ecc76519d9dde5daa87cc86310ca) (ReplayFast.packedGroup 6 0x524a935d8a72d4b5a94aa34e599cb2472a7c4c6e924e21c7acdec49b33794a1e4bf8741250d66f64a899bca1f33c7487c4f57a6fa3a528efc7d5290d6406af399009e3366fc78c59a9a3623d8cca691b6b16743e4c5956d392e602ac05689852ade0e9c05082d9026646c4c9c97e731de46dcb6b987730f24cb48e69065031206449334fbf8c6e0abcc5894292a563efc7b2582f960a60e2ae5d843201a572aa43c6cd1c49554e4c283a7308164e67eb8f6d2fce46daa4dc6a1245d3cf64c086a71e7a56baab8d8792ae1520e7369080b1db2604c768983130a253c88d882521b61d647eb58edb1da260aad0c2d9332563b6c7689812b423b649f6897f220a520cc7695a11db2162c4c093ed026625f41e083bf13e23e9415d949b221641929a0c1fd2681526e4608f8f30f55686a4198ed0aca5e744c0858b1f4a4414ad0949b220a3e942c58981290663b42b295a112fa0f041df89f105760764c9c83a712fa07642b2834b13e25e747c797df2e224d7c4138ffb1db23f5caa98f6928f248aac9cd8b71db215d4099906522164034b76549b92fe5ca4a4d8981124a3e3c76c95531f75526ec5b8ed90aea3f5c80697ad262a5bb2ad0c97d06960f041df89f12d7e0a8414a813312fe442c91581d92fbe4192c76c98331da260431b95a1290663b42b289810c6e25f415d949b3272116477786211fae3da44bc897d2fce51e4a435939930264e4a4198ed0b160f041df89f11f4a4414c1755a192fe11644848eef0c423b642ba81331fae5dac8068f6912e656844be96c9121225e4882834b2fce4ccca6d94792da647ccb48582f92fa0aec40988c112f20d2c8858133236241949158f8f2a42592441e97aaa937520c4c099392f3a63b44f888130aca1aa44bc897d0b163e9431b910509361b543fa82a1054a0a74b1399ab026615d41a59379113a46c4a8687c90f9a526c4c086550c8e60bccd4549b92e6526c7da8e7b272e477c7eb8f57122a4dd487597b92022405cb558f88a45725f415d81d925c2485ca8fd5c12a3e4042c76c9830aca1884c768cfb1a2226044bf918f12f2162c8238ba12f1e2ea48dd9939290648ac69d8d7b2f3a4a8473192ab1956608c9578c1d2f7a526485492bd2ad236acbb48dd7171a4a645f99401251232cc8f88d1f1a6655eca8094651afe555c6978d1b1a0a11644be834b0d5218dc8828ed90aea04ccaa9900d29b62c1493584e928e2564cbb5977f30724424a069944a4d747cc4c0858b29365f4c935934b25d63c74330926d1eb23d5c91687a90eca5a42c76c97929065f9c4be910531da3d3c14f82991d4a51e4bf18a1109a2139c270917a9e9f25e4a41922b130263b42b284590c6e1884a43517ba2f646d43b49038a90f25f415d932b007e65540ec979d0b16441472e91f326963b6478e84d12fa61d84aa992eb2dda1984c5c926d1eae3eeac76c9793272520c4be82bb074e07641e083bf13e25f9c1a588c12f3a18dc8828e8d221640fc2b28e4b053e0a6475294790aea3da4bf18a1109a2139c2708413082e04ccc5098ed290e420c86b94c11e9e4b92725c97d057627c490b8e8d25c207641a5903d31ae4044725838106f255bc7498e532f2a3d8a915c97d0696520cbce89810c6e126c09996bf0daa1fd4a89897f03b20a8414a8e5d207a4b84268922aa9072604a4193292e9625fcb948eef1fad3c9eb9d8f26a18b431479357eba5fa6192ba5c98312fa5d2c994864b12e64fdca90825f0576520cc9c89810c6e204c49288c10d525eacbf58459121260ec7c2883b0b8e2182bf5ce8d27ae21147fe5329943a2604994897f290625e4777890908b225f431b86211db215d40998fd7201a5dac7b495a112e65b241a597e7266651e4bf596d2a653260c2c58ba12542411cbc78ba92376398c9558cab30464abc7d289813272520c4bc94010aca2e3494c979f2c5e5264ba59105102623043548ed90aea04cc9449053236232ccb1693032652097c4be82bb0b163e9488281f730623f6c1a5823504820b5c80891eb317240d40e680332c3e587499e911ca65332fc66381330aea18844bc8d3b1b5625f44c08fa50c6e4ca422c8909233a3bbc8068973313a4fdcc2dd5211ea25eac87f883b0b754ca66558cb31a22260467e91f11a3e4b0c67e825f12fa0aec1d3834b25c25b8cb1d82f92f664ca468293b330b558be5f98bfb2d8658ba72ec25f12fa0aec0ec83a732aa3974995574ba90664e44be89810b16126c4a9974b0c96191432695271fc25afc36a87f52a263b642b285751fae4464a86992b29361a8c9bc82bb0f925d3498a87d70f9a626ccc793829fc3126c4bf89090e7a1f447f095a11faa53eaba5d483327225e4ba591a91cae162cba591a926be64e44a989812d7e126ca8986d51f4a25e48828133236225f438997ab21de0aec0fb94ab2a0e4b847b14e5792a6126ca8989810fea1b549af897d2fce0ba44c188c10d52589ccd5857532da211ca86984f32560aecc9b8f6928f24cec99e52e183b20e9c735574b93025afc4bf51a992f2520c4a9849b2a260e9c8d496e2a90725f47d2948312fe07641d3974b0c9625cc97093f70576097ca9081f703fa485c7358e8d2dea0d2cc068ffb1cfa529c74b9479236e00e472b8e531ffe47fab7ac25f13024d7c1759711236e260c29a85d5142e0ab446086a9228a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcd421196df25a650a415f98c7064262cc18a931531f6507aabfd73123ca55fa8e7d2d905ce15d44bc898325b204cc76c862131da260431b91cf08b21f747ea900d25aa610c7b497e72dba4c7c71c9870a39f25fc12f898131da188476c86230aea498c96c888b110e2244361897913061aa42c5863731d2473cc6493b120d24144788922912e6152478292eb2fa54b662ba8ed913024b6480698ed0fba116493e90ab26be1b0c09986211f4a18dc88289832e8a2304c219075272225e4bd58f6912e64114bf382e92ade46dc8598e391e32619c376938326954b66882858b31da188c3108ed9026615d493e90ab25b2375c4bf825f19fa1b0c9af936b2802411c5d0978f175246ec2b28b8d25325e7c4c092631a7636ac60e91851a22398c9508fa51306362cbba86a9118235ecbd582e905d6228c8d791910c9619143269711220217644b999651e923e3c8db966120ca32fcb1c816b19524fa28d7d8ed0d8649f4855935f13062304bd597751af626043548d8b220a162c31186211db204cc2ba92d91bae25fc12f8cfd183a2e84823978f175246ec73194010aca2e3494c979f230e5ef49318d3b29a636ac8c28d1125423e944bc8bf323622fecbc29599215246bc0b593b32d1205ec5ed979728a6195432384d109ce104c7a493af276a5f648a68cbf31a63ecaa29ccfd29a63074a0097852b3242a417582e912fe097c69d89732dea46dca298cbf1c5632a4b425689a20a3e942c589811a2250043118133183a36acc7686211db215d49318ba1208e15945c692992f1e2ea48dd8e632f3e461cbde927d21564d7c4bf8cfd04be4b644c197751af625e45f991b117f65e14a699599215246bc36188c12f56228c17582e90d52362c6eb964f326e0ec41d7961f20d6631cc5c8f112452152497590fb0caa191c26884e709c2104c9d793b5278248bc3db9060a7d338ac7d950fb92e65f4c8db8ee521f60ab28d7cd8b1306375c69d903520ca3e3c7dd993702fa2f6c60397972cfa32d48f895471a0a53ac7c0824130614b669af898120ce0e341be9873b0221b0c9b589811f4a260c9d897751182246c83488f31f1e23d483298730c8a1934a9498d90baa3cf44c8587382d63c447c7987324524cb4b1285431eea4b6443c527d93023b64311857531ca260a855c981215663b44bf92d50aea3b6480687dd08b204cc310863713065d1493e9075272225e44b9904530e238e40568297235d42ae4c098ed0c423b642ba825f2156403496a927ca15763b42c585650c46534c60e8ba1208e5e3c5d491bb1cc650045c692992f3e461cbde90ab27d149f63ee8fd508b2260431b97452dba25e296ac9812ed2260a9f4cdd719fa097c4c086211db2188c2ba92631a76411c2b28b8d253236ac60e8d111306362cbba8d7b2d160e9ccd996e32b3225e45f890a92322192c322864d12e64fa412f83a72dc625e48c88bf12d1666cc6bd8dd719fa34ec6d594290fca1f6cb6f970517b65e5cb3e8cb52c5a47c4c9f98a503ee3e029f4d3e904be260cbba83a72dc625e48c88cfd21522fc493098e30aca5a2ccd98d7b1182362c4c08ed90aea498c69d8b8d253254bc86b844b08da4b546cd8d9d24fa0bf442882bf1cd65a2492953e9a7d22f6cbcb967d196a58b48f88ffb2d494fa68c899b31af6260c6c58d3b27ee32a4659962d23e22f6cbcb967d2d493fee1d3825f03b20aec746820103fa3fec9f456a5a9d664fc68296a4a5ab375c67e8dab069632a4659962d327e59f45ed9796a15726042ba8ed920ce63b436186210c46260cbba88c11236209483490ab26d654bc47993b11e225f7496a86450c9a54a4c6c85d51e7a45d296ad8ed0b163e9488281331f1e41949968f7102d6059c4c0891b0aea3b648338623104a23cc47a90ab0d52097c2b286372452150c2a492d525a64bc47e4924124ae40fc225973f1f8e409c9629424a48325e478d90630c2950ee4c0996b09325d12b2cc97f0fba4c54b2c943aa70703d4b4b537f8df24d2aba2c983118226043548fa5220a192c492996b12e63b4ca8c80a12d2e03d47da90b1228a5d1271cd105267e40cc81296211c713e861058fa0acc308ecb6053afa8e234ec6bd8637048208ec9d795b52cc22c149bf987f236a32a4c1c8cfd1966520485491f131495bd64b991b71e325b02b1cc9790c9625cc45382e904be076415d86f92c725bd49c156af8d8625cc8db98ad010e472ccdf8efb2d5d3d262c58ba1208e5e3c5d491bb1cc65004c7688a7171a4a64bcf918725424aacbde92ad1a7626144c188c11b16228c44d82eb05d24d7c6bd86c31b56097c6eb89811f4a18dc88298b731725924b888fbb1e9225e45f9993703122fec99e817b02fa66cc5ed812f180e5664bcb90352cfa05ac65a962d2606490432384d109ce104c8308991293e45349da8f79300e1e9c91c8cfd0df264fa920cd3b11821aa4451889b1af61b0c6d5940112e646dcb6495b71c56619c8588ca9197e1bb4875969724813c167708ee507fa65b47a791452caa628272cc97305b24fac0558e58a0934d7c19898b91f7541464c089830d5218dc32a864709ce13842098417210a5c04828908320921c943938f070a6245d4782935a9c574534bd3996d228a3982716ce2d1c5651e49184f4fa62a0764c5d522da27e3d92936d7b32895524e31b893f11ee) (ReplayFast.packedGroup 6 0x3b64c728982a08f4c548f458eda39e0f0cc76522592fe0aec8854e6d9cda4892c76d1cf130263b4bce8c1d07820efc4f886c31b564614688858b1742411cbc78ba92376398c7d28637220a260c6c597750d5215d42b288c11af650045c694d325325e7c8c397bd0c423b6409992631a7661cc6eb993926be0db41c082e905d64dacbd588a32dfa0bac174898131da473c7d28637220a11643ee90753086572c4b98f69208a46dcab791cb053238e2b7ec97f19fa5bf432586450c9a2494b88902112e665947c798b90baa14d42ec91b720ca3f640b5959921524af4ab495b912e6441438882d9047648bc7da8f3b1f7d56e665f8e2b2b715bf62c58ba1208e5e3c5d491bb1cc650045c692992f3e461cbde8bf32dfa2fecbc29598adfb25e4a00858b1742411c5c692992f1e2ea48dd979f17e62fecbc28fa5220a46c49af8d3b1cc6461cbde8d7b130623043548d8b0d8636ac8c2897f19fa42a4b7e8cfd12fe25e4a00858b1742411c5c692992f1e2ea48dd979f17e62fecbc28fa5220a46c4460935f2a5e0bac1748d3b1cc6461cbde8d7b1b56465c6548cb323e2347caa392c31a0a55a4a7595bd28e260e4582937d300e4f34c5e81d705ea3902adec2eb05d234ec6bd8973236e3c64c5f99bf2ade5b949d995bcadfb32fc98293312a8e3414bd98cc7196632a4c6982bb1d1a442cb7e86f7276a40fc83284c90fe23e3c78e908eb27344142c598ed239e2604bce89830aea230476c98731bae18849318d3b026630745d090472f1e2ea48dd8e63280215945c692992f3e461cbde94d32eea35ec6c583c1077e27c46d591851a223e94c9c864b287625cc67e94d531da260cbba8981239e5e744609939287625fc1d38cfd0c9625cc882858b0aea3b64c398dd70c42498c69d8133183a2e84823978f175246ec73194010c6e15945c692992f3e461cbde94d31af6362c1e083bf13e236ac8c28d111f4a46c42e6963d195252648549043130663b48e789812f3a1b0c2ba88c11db264e42ec971121ae3da444199310bba5dd4bf3943b12fe0e9c3258973124a44142c598730c42498c35489f11f4a1c2c38893eb335e3d3c91796d331de603478198bf2f85410e65f965b2662551c68297b3198e32cccd99043075e064c0ca906502da54ccbff94f5160a625aa6acfd92b3242a4a6a9401208e162c5d0978f175246ec94c979f1fb22fc44bf83a719fa26044c18925232234ec0998ed91cc6461cbde8d7b0d52362c3618dab1a223e94882870b0e223f546548cb323e2538c44190d71e9e62ec236980d1f0e48bc73f8f33336a551c8a994ed1a0a2c14afe54e39a7650046bd898311821aa46c58dab230a2e847d297112a5e3a1c7c798b920ca08ec0b3932d3162551caa78b0529c63412a6accbf260a4cc4a6a897f03b20aec88590351d3e4192a6acca91966331cbd98d0524d556f6ade94d4a32f25fc0ec82bb1d1a4b840fb96fd0dee40fc8009819247957f690694ea9fab25fc1d3834b03b20aec90b92e103ee39f480094a7007208a2b1ec97f057658f2c9cd1050b1663b48e789812f3a260c2ba8ed930e6375c31092631a7630745d090472f1e2ea48dd8e63280215945c692992f3e461cbde94d32eea35ec6c589f11b5646146888fa512f22fccbf38bfb2f0a5664c9c84590fba463c7ea9075201a610cae596231ed2411485a95fd12e6375c09994011af6362c6d5919712e60b649f596d32395465e65f9305306a4af4ab492cb307a368c6c995012af634cc68f92b12f66331c6598cb5195207648cb8bdb22ae5f6aafeccfb2bfa42a4a8492bd2ad24b2cc1e8da31b265404abd8d331a3e47c465a96c32cf964e68e7898131da5e7460e858b1742411cbc78ba92376398c4c194010c6e1b0c2ba8565171a4a64bcf91872f7a534c4bc8bf317f65e14acc97752fce3e94099910523623b64c398dd70c42498c69d8d7b0d52362c1e083bf13e236ac8c28d1112fe33f41d390a9327225fc1d389830b163e94882834b03b20aecb3d8e8d2c7a485c970910b207e3c6ca5390651ede65c47c780c72d36134478097d32f864bac7ee9246b27332a465991f12a8e3414bd994eb198e32fc385871132721c2cc76977512fe0e9c8e7979d130225e4bf3858b1f4a1b0c2ba88c1026644148d88bf30c423b649318565171a500460e83c1077e27c48238ba121de54bc1a38f4f21ae60347b496e7310666bcc1756e792e61344c7782bf29da493c7358e97018e4ffac9cd9390caa191ca3884e130722c1415f93c72dce3da49f58f5f03a261dc1868e6b27fe0504cce56e792fe0e9c46089810d521b0c7eb90d71eda4dacbd58f5f267a228c03d90432102638cb73593992fe5f9c09991b10c6e25cc16c99391ed2112c9f599af2d365b4c1578fb530f203ec0eb8e3d1d6e5d0ac9cc97305b225fc1d397e702663f5cc9c8f6d1e320abcc5f99bf1ebe50a4b1096e531d663dc7b1974531c15f6ebcb97daae8b3a5cc065873af3a26044c18575026618841c4837b104a419cc3951cf9302473c3118ed9130663962ba98e4a39f1884c7691cf2e8a26044c191cf124a4b642c59105209225fcc7692d906861b0c7d083a71306230412f91cf0c9625cc4c089250c9a19143548ed90c42188c2c58fa50c6e44142b285751122221cb88926324923c147c798b91e226354be9947f06aa)) (q (ReplayFast.packedGroup 6 0x4f1cc3859538262654a83ed78f30465004b1756bbafce6244b5d578bb0464d1cbde978a9fa718dc7e98599092a63b4bfd4fd39fa641f47e9858f12fa0aecc958d3b1956260cc76863704be522cbce83c324be36ac60e97bb303e3bc42ba8ed90aca3f5c5d08f95244e25cc58e90d7171a6094a6995a128025b2494c94ad197e5e7c4609109230e5eacbde94992cb63d0a83ec9851306253c2c78ed931ca26027a1c98311821a948108f4313025c4429a907d21fa227441d8837245a3b84771996d0fe21ff49e898dca0fb260c29a8981124a1a944608ba1163a2e3494c982528025e7c65f8f6d195625f46c591051af641f4763960d32da60d48a297e31fb232cc66397b32562640422c97c50e7e1dbc3bb91e10b9e496ac6ed251212d640667e92e132015f8ebf397e31ebd41f629a8f4312fa5f4c211907d25a663748d28f53245a3cd4be28ffd1d1948b69d6922ca917097c7e9858f12fa0aecc95898331da522c7ca84991f724eac8b990d7130254848a286a9124a4ed4b8888c120423b9429a8f391eca4e6c7a88f20a9173f4cc7697f89e43260c4c089250d5223041d3957920425c447888f391eca62d42338f21242d3f4e7e9849929163f4c24789731306126486b992b12fa6354897979d0aea5ae4884848f12e625f4c958f95195644bcbce98d50ada260c46097ab0c6e15d4a4a92271a2226047b6897912e65b2499e89832b422304c6a81331b5606d48828e6d2fce3b94835548b9302260c4c2894f0b366392835cf5f2c3f021cc33512fb256123c4b9897d13063e54ad088c1225e25e415d825f05523d4431b84992bc608044c086a922e645149da996d04be25e44b981b52c9e554cb0f906b010e48442c48f391e22447c81f97d32916109c97192290b2e3c1c92b4fd393063f4c4c2859b129e3b64c7289809c975744bfd4fd3930625e47e98ed90aea3f5c86b91091c963b8476f825f12fa18dc1d381d92fce397498398a09c9718dcc7685652f3a1614a698cab183a2e34a4e9825295a523cbde9499026650044c188c107865eacbfd859b1bae2e846d5931b13021aa46888979325634ec4be91052fce39b44b98b1b14025c7c94c938d251232ccb1693031c96211c41e9379113a40f4bd64e4b930642d44b98c1d078636ac4c0825f17e625e4655897d1b1635ec72581f7053e51e47528cbf2efe331cca0944b314e3f44c9c96349c9728044c08e5d1c96133439f97c50ede40e27e9c9791fa6166cb7b8fbe9cdb25e4bf394d3183a2e34a4e9825295a523cbde949928023db45d089830d52097c5f98d3b1b1606d4b6491b723623d7cad098ad010e64849088cbf17b62c14b1d903f2cb64a44c1a9797251232cc66399412896347c9618fd13146346caa3957b1af63e348a488452aae3c2c7364fd19a0a341c67e97670e7e59f4ba395089f7f26047e985972212166cae889791f7e260c35488c104be64ac4be98ed0c6e0e9cc9b968b2af23eec92482e905d63c44b5e93f7236e4c1ca3c8087242240fc8f9898313021aa4460825f1fa657441d39579326e49242cb910912f23efcc95897d0b365a2c17582e931da3eec78896bd236e45cc8a2871f1e724fdca3c8087242240fc0da911f260e162491485431fa24b4c83e97ab1e8620f431b948b26ea15fc452857d202e48f48948f410eea637a9bad8dd234a3d4c89456bd92e63cbcb5e4fd3b1da18dcbfd4fbf930623044be82bb325663b431b870f03ee60c49fb97fb046a25cc2cd841721ae3efcb7b97aa9f7f25f487781d923dd40f6924909b922a1e4ca1e90cead875b0cb3e592bb256126cc7697f8b25764ac2c2909b130a126cc7685751db225e431b9105207a0a847df97fb0b3259344c089830786204ccbe889d268a1a9436a895326f20f041df82a112fa0aec09988c10696126ca8987f52a1a47647e987c926ea49243e690112f72481448a98eb13223ddc798823728da43841d099669e634ed412b913121be0e8473598a10a12528281ec49b31da18dc81e85992ff564ae4bf96bf130140f681e96bf130140f64c18ed90aea435c4be85850aca04cc36a834b213626144a9849b2a2618dc81e81ff03ee65f44c087f52a1a64ac9da87c91e623d143eb884725d940f64c18f610d4a3db44be82bb0daa23041a58979220a40f4891897d0696435c15d89851ca24c54c9589809ca325f48089205046e08d4123824921c2059c0b4813f1ca2586c1d0961d30263e6a891c98113063d843528f6d21ae1b54460897d0fea54349da996d26ea448c80892053296095c8988033223a638c71c511d92f2261499e911d07420e949a191b122b63d8c0418e6f223d3e6e9a18f9aa07b25f415d8985207a0e9c0ec9955267648acb4197d520224cf47b982b30f821f0cb27823531c63be27dfc97d057618dc725932b1e771164b95509bb1da166c31b909aab7348ac4bf58b98b362544c314e399302260ca869357309d5bf6b179191213964e603c808324215e1ea8092cb1bae5e1ab17d79f2c5d5c8e10583c32e453c9e22c85970c6e59347138ed31e4e25cac76c61f31d94d4e4bf86f7057607649a9923cb0e725cc0509258b207362c4c187d50fb61ba469d970519aa640a8adc9791ebe624408b915b20c9473e4b991b7337e3d7a736d1bd1a5d39864b980851cc242c41468e6cb1db2604c7691cf2f3a) (q (ReplayFast.packedGroup 6 0x24949cd93d532565b6cbd0882710525f22bd0cb1d2f1e3fd44c18979124a4f549cd902b0d864ed48a28973197e46444bf825f11821aa48c28dab1af634ec67e8d8b2f565b2c453889b11462e84c128b8d2dd24a6473190450f1a5e7c69497a11f2a489ca0a82ad30ce45cc60e82b5036606e46549844af4318dcbfd592b92f2260cc76992b104e20a4be4592bb1da260c7e9897f0d8664ac0fb8ca90476279c4c08979124a4f549cd919117e2097c46086a9230a50046d58d7b1a76344467e8d8b0c6e4414bd596cb2e22229c5d098251f1e2e349508e63316e4aa494092af2ff63e5424792271d2a4eaca0a8973163a307458282b5036606e494c97bd217a5e7ca4c8fd9215245a46598d1f2c5a64fc961920d2ad22ccc77097a0b2e726144a7882521b63f5a91dc98313021aa4b9290e508a648ec77b9972af43362c4c191bd216a5e82c95c6372d325feabddc98113065eec4bf8ef12fce097cc7686373256081cb7a848f2ff564ae4bf98ed0c6e5a64bfd57bb930a253c41290db1fad3bc67788fd30b2e126c4c089533356498a908d5e506ae1c7ab2ec087315a134cb2e92109de3126cc7686372ff5536e24d89530aea3b6493159538b3626127e9cfd312fe260cca989852ed22602ca9c63732a61664c7684952ff5654e7e98cfb32a65e74a6d925f31da1594a698cab183a3bc4c0f8b1d17422ea48dd94ad28022e3494c979f230e5ef4a4c90a90266260c2ba97c9104e25ccbdd849912fe57c46eb83c31b560f041df992b1a7625f46c5910513023444492918f201a1a9ca3a92bd11825c449f697c52e4a40841a58f8f1af64c54be395692dda4804c5b816d02d254746598e451a3e34ccabd91492a02555c6c98d2f25a2346cc1e8d051b465ecc6cd8cc70642567465f54db92f218dcca9857513e23f4c4bf845919f664ac69d897d130644144c08d1111824424a6d8d11130225e431b99530aea3f4c4bf845919f664ac69d897d220a3af47ca848f292a25cc7b682d92b4d3af64be81f713065da46eb918f183a0f0c6d5979d1956362c2c285651fae2e845c6982529a63bbcbe2940106965274c118d7b262a5ee4bde9781160a47cca4c914d252242a48448ebca9b7536c7ca848f292a25cc7b697c5036a15b498a97e702665b248d8933d1ebe5f8c043921105320a3485898671cce449480854db8aea260cbb48dd7231e25e460e83c31b565e74655897d1b16441476c85850aca3f5c8068ba1171a6094a698eef2f8a5004099834b293a608c6bd93152f7a536cb769499160a47cc87090a9252205ac95e9089229a64f2ad3d6c92fc53af695e993d9c8a64f2844cbf32111654e4c1992b1fa6654c460897f2be2375c22c8cfb1a7632ac4be863713023444b7d8925231e1aa44b98b1d2f1e3fd475e95a7104e1b4c777873f2f8a2e84b92940d1af6470498a8ba92f8e3d948dd94ad255644d47ca9727197e3be48a291732aca36ac60e8feb256e42a495e956925e62fc494097bd2f322fec5ed8be4a26b63b4bfc4ebd9306654c4c086a9124a2304c7695f91d7a5f22b93c1f731120b64b939706a99f260449290d9299e406429a85ecaacb07fc1739564b2a725f4ca9848f12f225cc979898312fa654c4c086a91182126486b848f12e6578c7ca89791fa625fc22c992b0c6e45cc8a282d9226a5cb47b6873f2ec65b2499e572db2a615d4a4a57639306260435488c12c9e64dcbb15135b2da548489a972d2e0d47663fe91d8b2a7260431b98ed1c963f4c4bf8cfb325634ec655897d1b16260cbb4918f1bae654c60e97fb0b2e44249fe93b912f264ac4be92f313065cecbf38ea4a77318dcc7689831fa625fcbfd85972212654c22c93b909d6138c26997591c4e409486b900d29be1d8c81c53b992f225f49798fd312fe4ee47778fd6a773260c7e9897f0c6e63b44bc8e4b277202b405592b3326e5fec2cb9109183a654cae388271fad571e6bd8cab160a4a747fa8bdb25924aac7f586371fa625fc22c91f31a22165c65f89830d522304bb48dd7231e2fcc67d992b1a7625f47dd95c71e1616243839229174233542a48ba9256e4bac8dd90a92fa6608c5f292bd1d7e5ef45fd95691e4e5e640ff8daaa773260c7e9897f0c6e63b4725993708b25fec2cb910932a664ac4be9173228a571c4138fd6a7fb25cc58d97591402106c2098e272f1e435c806919d271a2e847b694df2e8e2ea46bd90b51eca4c54a8491bb1a225c94c9b826b27fa4d1cc1197bd293242a495e956917e636ac9dc95012af634cc68f8e452c6e2fec5ed8be4ae4b260c35488c124923c447dd53fd83fe4ff4b92571da8025e7a93bc10d24ed413e8a6978aab8f260c35495c711821c7c8f992491f763ce47888f651df23bdc8068ed3202d5c96173994eb2a7260c7e9897f0e1e654c40997251fad654e4be87110e1e260c7e9897f2ed2375c8c7863731da2fcc67d992b1a7632ac6c58d7b32a634446d5904f12e62c6c9c6971d082e106cbc790b521ae2e847fa8ba9237652b4c1192ab255e3074bfd97bd0b2e5934a4c900d2e8e42a4a8492bd2ad24ee4a80957b1a66347c722963717f62f6c5f2504f92fa3f4c4bf863731da25e472581f70e221164c959889036a47ccbfd904f04d609a4b5d504f93061aa446099371e4e571c413873f21fe413c7dd4f0f92fa07dc1258f0ea917) (ReplayFast.packedGroup 6 0x5a6ca4c92910b5a42a48448bdb181245a4659979732de551ab2ed7010e561bb4374965d247213247af82bf005e40fc99f924f30060a640eb8f631d425a7a9c6c973163628042099299271a4224aa5959921525b6c4b9947116361b0cbd588a32fce5004a978b8d1b5633f44bf9197195232cc7228d1f314e4b0c682956929d64b2cc1c983d160a368c9e3937d1b263d7ca808fad2af6411469990cf09fe6592b6dd2fb2db6426cb92519792fe0e9c12f935331ce465ab4fc08501d565beb3e996ea9b763b44c192db2f3a26041e191d91fa61b0c46086a9230a35ec31b8575183a36ac6888cfd1b1648dc2b294db1f2a123c24c8495244e52542c2940102662e34c1294d31a7625cc58e90d71742527494c94ad26d254bcbd5979f1146461cbde8e6112f22fc4bdd8fd9124a56649cd90a920565a7c8158981130624944518ba1253234eca0091d90d862304354918512fe0e9c6bd825f1a2233f438882d92b4245a46548cb3335e260c49291910d5235ec67e897f1b160bac086905717b644eccdc9797328a551acd7d9af207e12cc25784b529fa47a48728f231dc640ec86093db330966be8158983118226043549021124a228c69d91d90d8625fc1d3825f335e591425c84bb208e62f2b22cca919fa2c14b228ecb1dc23b8cb8391530fb648349e88fe924a2640ab22ccfd1b16260caa58f65314e21c468296452bf966be3888f6d04be4fac7af99af303a5884a1498eb2e0e48eab4fccbf0e3e4c14b7493312d3e25d42478cbf280260945d08b1d171a4a64bcf8fd917e246148c891552f66331c65a967d17b65e5a8aac9812b3e1e3467e8d111a524552b4fc78d1a3e555c69492c31a6655a4abd9148ab7f25cc4bf808100f256fc8405945acfa65146824e61983a2e34a4e9825295a50045d08b1d25325e7c8c397bd1eda25cc69d83c3130623044c0897f1af636ac12f8d1119fa362c88297e7036a39848d8969f12e606d4bf38f6d12fe0e9c12f8981220a1c2c3888f1905b256848e790bb303a42b48e5962128aa50a482298eb1ec647a4791905b20760a1448a8ee729f95a7e65f92b721525a7c4b981b51952634cb64906aad3f596c99895471a0a5ecc663928919653b9e8758ee69de3608468250bbb15a42ea82ac213323a588405698eb20aa48f296dd2db092a1664c7686372ff54b6e4c0898325b63bc44c2859b11f6246cb4f57bb92f224949ea4ef192fe260c7e992db2eea3bc4ae8859b213d3bc696d897f1de23f4c36189831182204c44f825f13021aa4bba98ed0c6e5eec17383a72fda4984b7198e327aa4e6c92496bd20562104c6a98baac9f5dd476e8fd6afe34e6cbf85925929e649296dd2db0c4e4b6c2cd89850b1e25e4ae8897f04be593c1d783b10b2e3f4c84f96511302260cc9b968b05d60ba49af8dab1bae2fcc6bd8ef131da18dc35488c11f765c9460e97ab1f1e162491488a7174260942a48b8d1cc6523c975949d2f7a4d1c7c494011302260c4bf825f326e34ec67e8fd31b1663b431b96f51eae51c42099445160a4b74cc0954b163660e46549897196a3fa4a4c962d2de664fa7c4d6bd236e06d47c496af2e025b6c79786ed28595abe17582e904be4414b57956f31223d9c83298c721f54d4e37c9352b3033b3ccc052dd92fe097c4c098310576485c746914525ba40fc8f9969b1c863d94266949aa88b46dcadb825f236e5114b2e547fa20a3e3c2c4947ea5b726044c192db1fa618dcc76898312fe2604778992b2f761b0c46086a9230a32fc6bd8d3b1a2233f46c5910504be0e9c17397ed1bae5b8c84f90b712f22fc4c71919127364f54b6d902b12e62c749da98d52f1e45146548ff5255245b47ca84991c8e59c4a0a90d7067a0cac19a82b51f765b2c5ed8f8f1742307496492011f622ea47f592811d0606e48dd92b7332e42f4cd390a922d232cc68f8cc725865eccab48d052596628c68d957b2a02364c6d1945b22d6367c6c88d7f2aae34bc693992904de3fda96dc985129e209486d8fd6a2db18dcbfd57edafda3f5abddd7492ff564ae7788d1113023f4c4c198ed28022304361997332565eec4c18ef131da18dcbfd849921ae15d431b98ed1fa625fc4c097fb091e2c744c188c10d865eac4538b8d1fc630747ca86a904be3e24877978f12e606d41d395e32dc6489c65f91851b5635ec69d8cfd1b164414a4a8f6d22da4b6c492993730464d1c0bd933d3366665c7a892b7312238ec9828ca921524cc46598cc72f6662946cd8e2b05e24c9a96dc63731da3f4c4c097fb292a3db42478b1d2f1e260c46086c32f56229c5c68fe3295a3074451889b1fea25cc0da92271f2a5f9c65f86a9230a50046d58d7b1a76344467e8d8b220a490cb9292490b122e8494c979f230e5ef496d8f6f20ba38ac8a287f10ffa4aecbf1912119526444c948fb2a5b733f47e99185197e18dcc7689812ff6123c58e978f171a3f8ca5694010b122e8494c979f230e3fd495592ad256e42a44b989832bc6489c24c8f952fce34446c591bd2fa64af4211842725b64b4c9718fc924521744cd2913f1e9a5642cd2c981237a230469d8d11334a42d48a28f55257632a28b6cf6d197e1b0c4c188c113021aa48c28d7b1a76344467e897f1b1645b47dc93bd276a65b497d8ca90dda48ec49299370f1205ec99e8d2931225b94827592b92f2)))) (q (q (ReplayFast.packedGroup 6 0x15d44929917299e3b84771841124a240347b0846d2c2247843f8870d0ffa1eac90f54cfaf36260c4c08eef1fae163c4c086a930fa1d0c2368621299d487ea4697aab22f5b244c080a11cf2470c0989917021a487a8e0c981124a1aa43a1846d2c2247047c3870724893dee45c88991ef55166a2c997b26022602af4d5e9082625c4af489832f363edcaf489832f3615d420893451ec255b44c04fb792e625e40da8ee508221b549a285751ec226047db92a7208a668a87fc9812ada621aaf4d79b2bd2260c87f8983241e5e6a87fc973102623044c086a9310e25e40da85991f6e129c939934d21fd483e9a289812ada3f5aaf4d5e9130145f67b4813326655166a2c8fd6b10f54e4c4355e9af361cf4ac99316abb357644b955df960e4a444b897972bbd5e6e4c089832f36253c48d99950eae1d647eb579b9f8625f4bcd897112fe097c10095e8af3725c44be897f059600ec99556a992fa00ec16581d932aa278cb54591592f224942c7881312fa25fc165813111825c44b898f8f1ee25bfc9cd83351f4a6454bcd4f7592f224942c7897100764d442b293ef1eca3dd41a5917caad7097cab5517d894a254c4b882cb0b1e192c0999335028e4cb403e917d241e03fc74d5653881e41d2be6d7cd014a3a527e1c9831f865dd2aa6c58f2a9957a64bf968b074e5f3417b98bc9f8726044c189711f8657a4b2997230d5244148f382e730e23dfcc9b941d11821b0cb038f8f0b1251fc4c18f290d52105c50095931c4e4d5c86a986b08ca5b82a3fc973036a0284a3f98b72e0605a4c8d565393023f0c4c193452ca6260cc5c95e904be63a2b29d3111fad57a64c08fc3130625c48828f292bd225ccb298ee51dbe5b1c3fa96551db55b1eb6393c723d2645c9db56c792f225c4050858f0262479c17389830d521a3c46086c330f61c7c7c791452d8e3b5c853946130a5594e583897112f24bfc5d089831f863ca4af49381163a25ccb29858f215e41fc173918f19f6461465f8b07253a25e497f8ba1175246eca568971289a5c748c38ff517e246449549543255a4adc8548c1d1fb24c1499892bf0262500469d80a113062494347890921ea362c98e8dd711821b0cc3d8f8f2d8e470c6548bdb19665e5cb3e994127523414ad5930b1a42555c69a957b1f1a3f7c9658d93280a4a7c40997e9280e2e32af8d16b28b657c46eb531d93061aa498e88152ec22304cbf55e992f2163c7f78e26a15f260c4bc89250d52163c48487cf0e7a1fd485797bb1f0e57a438987091db5594e4c18979124a1aa4347825f057e441cb298ec91dca3b7c209897325263b6cc6a96df2a424e643b09220aca70b9c15f825f220e260c4bc89250d525a2cb2988c1102a64ccb894edb8d824ed283fc13112f224942c7910506ae1c2c83f96ff248947a676f8ee50d1e622c44f91e323d215d4acf8edb26425dacb358972acab0b9cb2a507f92f25eec9098fa502de41fab2ad88b0daa227cabe56ff92f2163c23385f32dfd3f0e4c0897112fe097c7e19655256a0d54af2938d057e260c35490a32c0e3eecb2a897f12e2097c7e192b50826105c4bf82bf04be441c4c186a92bca428cb038f93102a613c78490669f27427c4bf4fbb92e602840da96df2e0651fc19381692c3a3aa4c8d83af07394ad617682ef065e4ad2b2ac981220a25c48f3938d1f8625fc12f89830d5259549c691051f86106c209897112fe0afc12f8fbb05da0bbc19d8f929f7704c44b8897f057e097c88389830d52428c40997251f765fa47c7966f1eca62dc0da91c72bc6427ab2ac97301425954c5692953196230485191b30b12581ab27c94f2c9e3b04829538d930225e42c78fc312e225fc15f825f13061aa48838925271a25cc9db96df2a424724af2921130f665b43918727228e14d47b2939b08ce1934322922f20f23bfc31c8f84a39325fc12f8fc312e24e344b993b712f20afcb6f82132caa0b7405097031306249494a91c925b63aecb2752db84be25ccb2a82dd01425c0c4c18979124a4b6c8e4529592e2028415f82ef22065a8c06c8faca5b7163c4a7857520a54726098825f13064724b0e92db25294e364c1841326a24d349c65359a6b253fc84b5437aa1a50da7e1c97f1302260cc5c909ea4a318c432285ef24a15c265ed9708a3c73b948f1576f92a653e4b9b529384164a4abe9ceef1c4d479e109933ea7274e4c8f397d32ede3f0aa6dc9532e31560eac1868129293f4e0fb9698a777261448d93ba9db3260c76c89811fa6536c24a959f1fad3986881931f267d3b667e994db130663b431b85752ff63b642cc984313014b6e8828f8f0b1248029c6c97913062304b758980a86f50dc7b05785b07e5e12a6dc9811306536c9c692dab2e7261488d875932e54e36bce89850b36446c3ac87571fad536e96d8fd313060f0cbba94db0c4e536c2cd8dd70b1e2fcc4bc85992ba263b44c192db2f3a26041e191d91fa61b0c4608d7b0c6e15d460e8d1119fa362c76c85850aca3f5c86b926317422e34c1294d31eda4da4bd58d3b280204cca4e94ad291e228cbde938d0786228c4bc97e72802260c460952f0d864da47b694d3304a2e345d095d113021aa48c2897f074e35ec60e8dab04be34446c59105236e06d473091b109a65974a4e94ad291e5ef469d8bf312f225fc12f8cfd05b2568485d8ca9160a) (q (ReplayFast.packedGroup 6 0x4342b18c1d72c620c52a81cd7b2c765e9ca815341a2b22e82b36d66d1ec549d676c97b89f334a849558bdb1f315316917914cb28735eca808d8b1b264b444c19557261e525c9868d9b1b3a4c2443a832332853abe654897d197e461475754c3a98653129c0d3812d6d398665997c0ac9f163c3259334ac7f3f8cb46979f160e4a64b1f8ba0a6ab251c9aa4ee5a42a60e2b7cd6371fe2469c9a297d8b30325c42478ecd3301648e12797649c830bd41798e409fcb3f94b5b56a7a5625a9ca2556b392e225f401d834b2d6607dc1618e8e9c6f38dc71a8e2f12e20284c9153459666144c598558392fa1f74ac197349d875664ab590a91d853c7e6038c092c26184478f5943b2864ea2b3ad02b2cea3d92a32d465078a46528f3d21524195dce0fe8f10aad732fc982956aa49b40049268f629e2300ec1a581cf2ebd492638d924924863c4477d540ba81625f2ae7d5210d866552baec97d0596403ab29d69b28b3140c07550c5889643127c0c513287d50c69f59430ad872c1c7f692912f3e3f644b8897923222fc44b98b1d289a5b0c9068f80aa8332d46639540a3434684c7354b39ebe4c54c5e4ea5afce3a92904c97112fa0b0c01d923524115ace4b882c300760d2cb59937d2965584e6049613180d48be7638ec92f8d3b467678ed12f8d3dd67178e312c754686af291a09f9f02cc9b155d992f22fc48c89244a3bb261440a91dcaad74cc48898e44af73478c4c09925930a166cc925377930a2474c6156c3ad8632d287fd79f183a3f6290ccd111a353fa665494eb1fd2512a7e1d7bb1cf63e1a8f1d1e32e463f0ab0ec97f2b9a5874996807d050e48627e1c9832eea478c4b88fc32d5225fa7e1d1e312fa25c44c18fc321fe05e40bd9041278e40744c089d72ed225f41a593772f7143fe8f1972321fe25f4bba8982a48b4bf460e967ca1ff25c416191e312f243fc32589831f865744922897f04be55acaec897123c63f0c4c190ff248a25fcab5897913023f3c7ba55d99d2a60c44c08f95228a249423795d92fe61a8491787b5242d49164bc864b26a215d440995d112124914a2c8978a48b2604922965308de5eec44f959f269e5d74ae785af330d43fe4bc91e3130625c44b998892ad643fc4bf51e393063f0cae88971220a478c0bd81792ee6105c8f39773082e4d147e191e302f205ec4c188c112e2441401d96f91d4a3b949be964f068a398493a89810aea467293ac97f039a49d49a095a92ebd593e7e191e312e205e44c18ea52eea593c7e191e32ee6260c4b8934502f24414b7c937d1dca3a9420b898122ba5dd44b8803b05d25ec4b71564fb2aa25fa8f3c97d2eea479c730964f130215d48ce564f92fe2604b279850ab535ed439595a8aee74d147e191e302f205ec4c1897112e6533c050897d2eea632c98f897f2ee651744be889f0d1e41ec76986c327254d169a28fc323c6260cabe897d12fe254c460910d02f657444b8910504be479c4c098632aa555f69a2897f0daa3f0c8f1817902f6260c460881312e2441401d834b059655f47528ee5267e4cf40e693f1315e5d7ccbe872b2b525602abec971268a25fc16589830daa0d2c01d8fc323c605e44b98ea52d92260499e92a7039a4fc4395975ea68b260c9a2957d13064d147e191e302f225c4882960b082e3a9499f933d22fa3e2c7608fd6a2fb45f401d95d6ac17260c46086d5069625c401d85651f86478c0bc817b2ba244144b981b51d4a3b9416180a12d9261cc159960b1302451416a82dd0e3e5da4ab9813122060cfc1a8955f29765b8aab9d3452eea3f5c8f595f324e65282abec97d2afa3f5c3a49572a2fb441499f834b268a5dd47eb917d2f71478e4c188c1102625c488289790aea478c4bf96eb320a25c48f1897f2dd60afc12f898312f23f0cae88ea90826280432589810d52249423797bb25fe485a754c97112fe097c75488c1102657444b996c931aa58548c58e2d2f560b74450803b12fe0afc12f8e8d1d56442c422903f312257dac82c97d2eea04c4c8289730826105c87e59058d865dd415f825f12f2230440996152dbe26048a283350d5224949da996d2dfe641297fd0e3245d5bae8f189831f8644144b888c10daa25e44a98575102657444c087f50d52249495396eb25fe65b4cbf8f47273619343229907322a1c949ac5907924a1aa43fa8813335665f4a86889d320d50dea7c9436a01f00ecc7381d9201d478e4c185751f8657448f1897913065bec4b8897905863dec4c189090aea230440989730142260435489251dde467cb75971310ca3b84771841124a23d842369611278a1fc438687fd243d478e4be889f0d861a3c8f189791182204c4c091c10d522494c2193a7320a1c1cc5a53938aca15b49c94f7b930625e49a28fd72ada2602852d4ad214a665a754c34f1d515be60bc8f512df13b96135901d28f24cfabbcd57b1bae5de2abec97d0d9a227cabe8ed30d1e1f3c2b28585272549164c0892508de192c2ba858f2e3e25f40fb803b05864d449a785ef248a3b94771840f1ef65dac35390cb257245c431c954ca48b5eec4be9245069658aa87ed0fd275a192c2c79351269e65fc23494209f873f0cbcd89810aea5f4a7e1c9711f8625f4af489731306645c4bc97e7299f0b0c7529772b22f57a47e1897d12e225cc4c089830d522304409979b1dde) (ReplayFast.packedGroup 6 0x44344c1881311825eac450977512fa00ec161834b13021aa49f8930112126494ad18575026615dc7eb919d2c9a113c4b994bf014206d40b38ea51d0247ac8d195b324b14fc6ad1898312fe4fc4c5493c721ee6264b544eb1971a2f6caef589993026494c4c85771fae5934a5b8fcf9ed25f9c8a08f5ea1ef260c88690f712fa5794bd458f9814a4f1c4bf825f057e5f9c1d3956f26fa4facc3b81d131f239ac927932d1f9d43de4c099252b46260c87b85651d6262a40fb897f278e15d4099857720a64f441df83c120014f46052825f2aa543de75880a531522604c9295a312fe4f1c12f93dd129e554a758c981324a25fcc548e9533263ac41df856503ee04cc800c03b200162a64c1910d13024fc4c9288132eea230475997ab23c622841df83c131094fc64bf910d2b46260c9f898a92eea25f29f8c98113064434c92897f12e64a4c2b29775077e0f04c4258a992e615b40da80a100a60b647da82bf007607dcbba91ed202604cccbb50538b36414aad1c9810aea568cc549593221226044c1959326023f5ac54d5a3130625e42ba8981324a25cc05096e92b46260c4bc898131524fc44b9910d13062604c9298892eea25f2c54d5a3221a260c4c098a927ba260488689832eea25f44b9881311825eacc92889d00760b0c1a586a921ee02844bc858f23c61c543fe87f127a23e9c81f920b109249a2b74d5210d52445c8848e812c2162a640988c12f56227487b930112f224942c78fd730fa11b43108f8723b24e6cc5496e9226d568e4bf95cf1302260cad1910d12fe25e42c7846f0c964d3c8a196a913064434bba50f79026226445c97aaa2875c7c40988c10ffe5eac44e9142ab4725fcad195210d866552ad1c97f2b4643dcb5455a392fe25cc886898310262604c92977511825eac4509293077e0f04c4250f7a21a5dd44c152939302260c35488c1324a478c9e08714a8bb254ca2e5377a1524afa7e2c12f2c413caea00979f183a3f62912d9511fad40061a598e72abe4002a0bc34b282d62164be897f04be65541a59885244a07f4a3c98911e554bd65c698251fc63fb432492f5163957b694c95ed25214bd697a8b069ef315dc83357cd9d2a029cbe653c1a28a1fd4b0a4e6192fa32a4730510d930244341e19924a7cb4f949e0510da21a26041739924b137626c7bc510da21a260c7e2937712e6260435488c124ea478cc925393928e195491b52758ffe412a7e2d37712e626044be8fc52b26622c3ff927527253f1677a897ea6ef2604c9282e713024ddc4c18fc523c64a4c87b991d2b463ca493b88c1203a56948c093111fad43de9bb991d036a02844c0820b1306478c93b931f203a021c87b9029228a1ffc88380b923553f160509377130225f416181ff1f8a260c93a86a911823a0438a82e724ee1b54a674e818fea3a02ad1c98112fe260c93a95a325266492ad1c97d2b4625f4050903732be6352ad1c98523ba568cc5c8e78a5270afc12f92931f22441c35488c10e294dde4c09377078664929bbd10d26ed3f169e3988b05de3f129bbc98112f2224c9bb960f2b524c944c1560f930a247cac455a981424ddc4bc898113061aa4ad486c32c1e1eb422b97372ec244ac3a292713169583e4bc898126ee260c8f195a91126583c9cf94192cbe25e44c19377113e56a2b2fc8c130f6597c29a9674ae6f1aa415f825f220e62d29cfc9090e7a1f3c9cf89252ada5cdc73b84a924264d5c78655a9a3c62604354892512fa0b0c0ff881300760d14a0c91eb11821cf43fa95a90e76613a9bbc979130225fc9bb966b12e6192c75c87f9094a3e7cbfc97b8acd7082c15f966b31e2561a9bbc97f057e224c4bc858f1302260c492937723c6097c883901f12e63e7ca33935127de3e54b20941b2bc1407e4c0897f057e224c4bc898326ee097c8f1901f130625e44c0897f11264ddc12f91e332be39e280fd01f12f93e46a9086c12dbd407e35491071182412a992d6fb12e550664c086a90b1e50648f180a1058607fc992901f1d023dacb0888c122121c52c93c979124a5eecc934eb99302649415f864b0416260412f93bd05623e5475c97b91f21478e76c91e2a8db32ccbe08d04a00325fc16581d904524004a36807d24395c265838cbf2e1139de3fa86c11ced480690090351f1e3e94a3158af92e6513458e8c1d24194936042901324994fc6ab69886a4ef05e493b4f9f92e612947cf586392a651ac2ba950cb1875e741e198c2a21b2604b919924a727222c44a9392a84f2614b7b897f07860b9c1099871284d5bc64c08983124a600476995271122222c7eb835700a61a9cb78557d93061aa44608979124a5c44b928e8720423e3c8158f7127364cb4ca48fa5008e41929c9c7150d463f5a769c98113063b64caf566d92fa0d2c8bf966cae33564c4a985752e31393e4bc8bf12322393ab20c2bb04be3ee4b20990caa4b1254a9250618aee15d43619811129e193432295291f563f5c9b594ef0d4623d48ba90610fe21c72be3c207041a473ac0acba1302a60e46038c092c265d9c30897c6a0f7564c7778fd6a8bb564c2ba9718a2bb123c4c0857723bd57ae4c089831db24c4ac7ad8f50a1657aa90ccd7b1bae26146838d211a6655eca8094651afe555c90c8d2e9dab261412f8ed49f0325c41fe8f80aca740fcb2955a98e2e28dc38d50d18c96))) (q (ReplayFast.packedGroup 6 0x53bc2d89986b1634bf44bf825f12e60284c588f1912fe097c97e897305b239940508e95183a2c74bc78ff5311232a49db8dab3162287467e8d3b12f22fc48c892a91fd6260c2b28b8d25ea5004a5692812f7a5264854925f17424a64bcf8fd91c8a32cc099940112f246445f88cfd12fe5bfc68294eb2cfa2f6cbcb5745ae8a53dab7fcd8b130225e4492805327e235ec11d822b2dfe4a8cb0193b1314d3f964bc919117e23074b3e8bdb1fc939964b980a112fe03b403e90c71cca51ca97eca1d19fa4fc46bd8981197e1b0c8c2898311821aa46c592fd2e3e5d6498993a12bd61ffc818970121a244145d08b071e3e1cac39287270aca4a745c698252802502494894ad19523074bcf95dd230e5ef475792a1143a534c9f897e713021ffcbac897f19fa34ec6bd80a109c662b495198cb229a633c94485751b5634448419060a5432c6c09985752542166caf1891b104a3d2a950d3a1304a50045d08b8d25225e7c60e929d295a3dfc35497010e561c8c3ff9031197e25fc12f8cfd1a76375cb7b8dab25420f04a978e2f1c6238cc01a91632f5e5d940d59897217a51b2a97ccfd229a4a24a3652a19b56375c5d092a1230a25fc1d396e326be54bcc2f816b006a458c8fc982705ea511ac2fccfd229a633cc2f52fd9b16260c46091850d8632fc50e897f19fa4fc44c08973163a0284bc78ff525fa06d4c568565171a5004a0497e719523074c658dab24ba3f8c76c8fe7295a56949f392ab2f4a1cac7f592a3256e42a42b68ba125325e7c8c397bd1d5e4a2465997c11a0a4ec4b1f525d92e602844bf92fd315a4fc450e89830aca5f9cc658dab183a2604a048ca928022e3458e978f289a362c8c28cbf19fa34ec6bd8b0728be4974a5696672d1a627c8c392b72f7a42a47578bdb2f0a32ccbe08d051a42628cb1f92c32af64b1c6eb9501123620949fd81331b2615b4b9298e725a22e84c94928327523bccaab8fcd261a344498450619bae3b0a9d8cdd7104a4fec9d88383329158fe69d8d7b314e366c6ce83252a8f3444aa352fd963a5e3c4b9944d1b16260c46091850d8632fc50e8cfd12fe34ec9f88d7b130225e42c79401281232a497e8ed91fce4f9c1e1981b0e561ca4c938dab0aca3074a6992a3171a609495b914d0c4258fca5690a920c2461c7278fd91bae4b7a97ec973014226044c18979124a1aa446086c3143a25fc15f8e37026615942ba857725fa578c41293fb276241a484690671f1e3a1c1c193c11df14bf64c093f1130625cca048cfd163a5e3c583945f24ba52b4940944d0aca2e34b468e4f1d5e461465f897923223fd45f892a919524abc95b90a9280215b45d092fd17f6619465997c11a0a34849618d7b31464b1c50e8dd72bb234ec1e18dab183a5c249b355d99bae26049f8898312e6502467e8b1d2f1e2c1ca2f925d295a4a04a268565171a5a347278eaf230a32fc4bc91911fea2fc49548ca9255e4adc85494010ada2e8497e8bfb30ca32ccbe08d051a424b0c6bd897f31464b1c69d957b0d5223043618a1d27824ed4cb695d91a221cac9d492a31de6633c60e9942a5bf3abca364e87a7e2163c743994925be3a8402394c2a7bb25cc85990c7220a56927f3c25f057e26049e08ed920525b7a7a5d067266e3d2a868c7ff206225e42c7892521a164963248ba0a8db51b4c53529386860afc71b90132fc25a8c98f58059f5e51e2a04c6c312fe0e9c12f834b1d5607647d79409300a1cac9da53f193024fc494996bf2526260c4c09769324a3f9c9ee907b0ada25f40fb919d26b941ee9ee897d130264947f392931dde41ec4b996c9221a54847eb8f691e2325f4bf38f111ebd44367f38981221a260c460992527e24a4c83d8973036a4f744be80a11dde1aa41618459121218dc2ba94950aee3f5cb2695252ff663b438a8e8113061aa4460881330b54f76886977513053f9e9f8929312f22604b9485751dde3f9c7b05293a7e218dc4c0897f057e4a4c9ee97a92a4246fc36686dd0dbe25f4b26803b026647b487c89790ada533491299a332ee49344b950f98aea549cac651bfa7e246fc9ee97a92a422604c92897f04be4a4cc588973303e25e42b2813331f146fe4bf92932d524a4c4c0992512fe097cbd49521057e0abc16991451d2a0f041df93dd27e262c44b9981f12f2260c2b6848f2e3e18dc40986cf0d9659347eb813311124d2491b8f6908d663b48df90f9278e25fc12f82bf2fce55bc7af964930ee3e3cb0e992eaf534a4c886898312fe5aa446097a8a7bb4a4c9e38981324a25fc12f82bf27e218dc9ee894f12a64eac052954d2aa625e2949c97f2b9e44344c185652eea2604460992525263acc8f183bf07826212949d10d13065dd44c0992512e615944bf929307820efcc42535d92fa00ec16193c729165f9c7878f1126ba5ec41a582af267a3d7c1229205046608c49e68f63265a0c0c18482f7022a47f4933818123f5457e8af97b6a7e34fc4a908981221a6494ad189832eea46749f886d3130252fc88b95931fad445ea5f910d13065dd44be89732d92568c0da89812ed2204c2b2803b27e21b6488b86d30d522304a9099252fce0d2c78897b124125ed4747933d1ebe565c17b92671ed2021ca5198e32bf24cbc831911ea97f44344c1977512fa25fc9f895210076445c995519d92fa5f9c788937ca7e3) (q (ReplayFast.packedGroup 6 0x34ccabd950128ca35fcaab8d2f1a22346ab08d2fd130225e44c1959f2c225ca47eb56119b162fc458e978f1fea25e48c892a92c2232a42b28b8d1fc652b494092af1d563074bde9499143a5004c538fd9196658b498193f12e4636ac97e898113065da46eb918f1a7635ecaa194eb1fd24afcab4914927e235ec69d8bf1163a5e3c7fa897923224aa4b088ca90aca2e347f194ad25024abc4b98eab183a5ef4a4c9401314e3f64659962d2606260497e918f1306550c7f492bf2ad2362c74a83c12e4636ac16c8f7f2ed2375c0508e3722724b2cc1e8da31b265404abd8d331a22347a8a4ccfb1a0a3484699957b2292555c6978d111a3544e64b980531b36367489c97a70642443cbbd4e95a7e235ec69d897301423aac74a8cfb17e22c74bc78ff512f246449549611195215945c68fe3295a4a049578c1d2f7a5264854898125fa463ca0098a71fb2391495f95691966260cbb4954312e6028474a8cfb2e4636ac6eb8d3b1af653ac6828d211a6655eca8094651afe555c6978d111a35550e60e897923222fc4b3e8bdb31613aae97e897913063aac1e185752a864fc46bd8d3b230a2fc458e978f1fea46449549611195215945c68fe3295a4a049578cbf256e3074bde965b306a26048c78973289a5004c538fd919665f04b5392bf2ad236acbb48dd731464ea45838fe4b147341c69098a32af65404a328d7f2aae34bc6888d1aaa872604c47951a9d572fc458e978f1fea25e48c892a92c2232a42b28b8d1fc652b494092af230a32fc95b898113061aa446086c328024bf4bb48dd7124a28744b9918f1a764fc46bd8eab1a22362caa1898513025c8c36189790b1e0b9c1a1813113063b6449288c1311e65ac9f3897f228e4564448957caa872c1cb3395431e56596c65998352f824af4b5395691a3e34ccabd95011b264b44bf08cfb1a0a346c6979557292e4c3c6cd930d26124ea4c578ba1305614ec9d2846724953aae5f88b1d2f1e3fd44bc9191255258446548565171a3f8ca569281255e461465f92b728024bf44c089832ed2463c69d93f11af636ac2ba8eab160e599caa18f2b2cb632ccc1a97c12d4e4afcab48dd71a7635ec90c93a925261b0c4bc858f23222fc44b9944d163a4f049da9245324a649a949ccfb1a0a3484699957b2a0251946bf95571a5e344468d57e1826258141a182e71efe028415f83a7277a585471b97e125260b7498f96312d45443e12792a2b14f629cbcf5611943a25e48c88bf1163a5e3c4b9898125fa463c69d93f11af65c2cc448cbf230a4adc2b28b8d28023f8c5ed8c1d295a62045f297bd1fb24c14c1a98b12cfa32d4aa096a7257e55a44c197691bae58441e183c11a2262243618dab25fa2604bb48dd71182567cb6493f106963dfc16180a1231e34ec6bd8d1f1a6655eca8094651afe555c6978d1b1a0a33ec6c58d9325a260f46d18d9b1b3a44e4b90887506460c94887977d02223e8cbe6956eaefb163c4c0977d2c2e3dbc9f38ed92ba958461a5803b1efe02848c78d3b1a22347c699957b2a02584412f826b04d233ecc488d052abe346c69795571afe46546d581ff1dae5ccc16e8d8b217a525ab08c6a92b3e02848b991452c223f5abe6cf691fad62c6bcb98a7a532497c5d04fc392f224947e14eab9302623ca8d52fda5fa25f49f8897f04be3aacc02c97d03b20e9ccaa834b30094bf64bf83a704be4bf42b293c7314e5f9cc5895d10b361664be681330ada3f5cc7c96ff1eda499c7af93cd317a3eb40eb818d032265e2c58ccfd27e24bf44bf8a1d316215949e39547195230745c6949d1fea629c12f97e721762c6c7f194ad25563faca9f948f2f7a52648548bf31306362c68897231b563dfca008d3b1af626042b68ba1253242247228cb31a3e58b49619569026663e474a83c124d65f9c4bf83a704be26046eb922729663f3ccab54b38aee15d483388251fae59447b694b329bd49ae9358d0529d6577c31b848f269265dc5ed97972cfa584c82690ed2eaa64a4a818e33009600d4c04953b046e5d92935cd7b24d5577e5ed95deaa7f2874c588565171a607c2b68b0717424a4494489811306249450e92fd316215dc237858f2e3e5c8c2ba953f1bae489c41294ef20ce4cdccc385b726463f5cb288f3d276154fe9f8897f143a4bf4c588565278e629c4c08d7b28025c8c4c195471a22097cbf390bb1636362c09998f91d2a5bfc2ba8c1d171a52747f194ad0b1e15b45d0981f160e4a44bcf91872f7a32a467e8e45196615dc8c88dab1efe0e9ca9f95e3104a53bc83399870b6e4c8c8668fd6aa7f32a460e949d1fea097c85d8b1b1fc652b49558feb28022e84948979f230e5ef4a4c90a91a7654fc74a83c104be42ec58d93c7276e65dc78b825f02f64cf49f58bdb30ee4f4ca5c4f17a4ce0ebc0c98195325e3c5cae693eb05a64632a9fd3b72cfa65dca75953ea7634da48ba56ff92fe0e9c12f956f07024f34c5e8e4183ae39029dbc18f030e499ac53d3f125fa2874c588565278e551c65489832e4636ac5c6949d2802307467e8d3b1af626044bc8bf1305a629c4bc858f0c9611bc9a78fef0aee375c9138825276d629e8c892f517424bdc6c594ad2bda4a04bcf97bd1fb252647228cb32152629c68294eb280259f45ed9796aa8f25fc12f8fd51d5655bac53d8a71b3636741929546a76f) (ReplayFast.packedGroup 6 0x35eca2f940f212a52947f995cfa1724d9e6c592ceb163556484a8d7f281d629e6bf945ea59b32fc95b9113293158ce6938d2927660a2414096329fbf3f7c6ca5501aa024b32a2fd5011b29555e6908d34a583347c96052a99a3e34d27facff525514aae7fa92aaa52f375c94b529b9bae4a6aa52cdd72949471681f91c4b0ff61fc4b85583ab0625c2bc7c49123bd5996b328f60a403438490058e5943a6392a89c49b2a25539ea738984aa4b1664a9255edabda25ea9c9d39312f55d7e2b2897aa6ab4d544bd52e1a5c225fab0cc2e72c3149feb46927ea5eb4bd44bd58898aea25eab08c56d12f55bdeb7b8984b017602c4bd5151a2a2260aa34d4692ad55a367f6968ca5fb63b49f356fb93025bec4c2894f0b36260c412911b21b61d647eb4ea59302564c752959f1fad5beeb7d92fd13065844c448ea592fa0b0c752834b0076481498a89812b265f147eb5889a5fa260cb0889812b26567c7eb57f392f224942c78fef0c96564cbac87ff11821aa488490d7201a5daccb697472fe55bee4bc961113065bec97e5611a5fa26044b9961112fa6224bf3803b06965b2491a975f1e224c547b489832f8a3f5ab85c97301de011cc345889a5fa26044c197691bae25e4492961112fa25cc60e94010b1e46445f89889197e5c2c6558b1d2f1e463c69d93f11af62f6c96492812f7a5264b2d9557078a0f0c6d5945f0c6e11642b28b8d25ea629cc588fd92cfa32ccaa093032d4e4afcab48ed926ce27c4460897d069600ec16183a703b2573cc0291ff27ce01ec099825722624a34807955f050e437a9b3ccfb1a0a34849b39767245e3b44be797f0a8bf555c1e18dab078a5844655897312fa622465f8c1d163a5e3c5ed92c925025ef4b2d970b29324bf44c089832ed2375c460918f1a764fc46bd8b0728be64248dd8be51fb232cc98196a7257e55a46c5914913e20f0c1e2897d069600ec16183a703b24cac71b95cf300a47fc7d781fd00f65a8c94695952d56529c0b3810f26be5a4cae19826aaaf58444be8973183a2c74bc78bdb25924a04bde92fd1302260cbb48dd712f26224b858cab231e34ec9f895571fce5e644c0898312fa0b9c09896f1078652f49c59729262a5f147eb57999b565e645f2856525e9555e4b9961112fa34446559889197e307458e978f25924a04bde965b2e16526497e898113065da46eb8979124a1aa446080a1231e34ec9f88d7b160e517c8dd8be51fb232cc98192bd2ad26424b538d1f1a6655eca8095570d5225f41a5803b058607649e08e372b9e47fc9da98b52941555e67d8d051a3634bcaab8d7f232a3654a078dab25a257c476b91c31cf2362c8a28f6b0e8a3644b748ef91b3e5db46cd5909963a5e3ca2f91bb17ca3f646598cc7130225e4492858f17e25eccc84922f1da24e049d69340af33362c6bd8d11293233ec85492bd2ad22fc45fd8cbf1fb25e647618f7529895846b088973036a0284a67955b00a60b647da99bf1e32522c9e398072cd25f8c05e80c1329a4cb42b2969326c5533e4c092fd1306567cb0894cf0aea627ca4a99830d8615d44c0959f12e627c4836856507823dfc46083a722963b6475a514b857e15d4a4a8973014226047eb81330b321d0ca929623208a452c9ee8f7301e602ec06180bf20264d8c0eb972f2b99660e7eb87dd08b218dc4c086a911821b0c4b981b5014216643a195252ff64114c7693dd30ce1c5407a878d33061b9c919589f97b625cc9f889812c22260c97e959f2ed2375ca6783c5078627c48369185197e2c1cc4f92b7183a2c74bc78565171a3f8ca56944d2d1a461cbde8ca92cb660d4a0096672f0a32ccbe096a71b56362cb1f8d0727524a0c2b68ba09d6b2604acf94950d522304361988f27ce1c54b2686ed1d6a572a836c6c32fce0b0c752834b2d9241b49da872b30323f5c0e793c8a99f584460e93f12fce26044c188c10d864bf4bb48973163a533c6548eab32d6260c4c289812dee25fcc1b84592e461b0c1e18ed9311e0b9c1a181310c6e2304354959f27ce412cb2687fd224e509c19f96cf2cb249bcc3890550aea5252cb5cfe71db236ac67d988f27ce1ca439592a3229a159465f91852f1e2e347f18dd7231e34ec6bd8d8b32d63444bc54eab92e64fc4b0897e71306533c6548c1d1efe50048c28cbf25fa2604bb48dd7163a5e3c7fa80a1289a463c69d8d7b160e517c8dd94ad25563fac95b8eab05ce5bdc098991d19f661c46888d8b21525b8c95e839f2ad22f6cc408be52f7a3abc68f8d332af654046c992d10aca2e34b33978519665f046828d1b1a5e555c6bf9405281e3644986945b261245ac9d48d9f2506366c6ce8ba1064660a4a9995149d6b3ad4b4b4eab960e25cc9f896112fce260ca6792fd13025da48c78d7b1b5615945c696671d5643bc5ed9185197e30746548b1d2f1e3fd4a2f91bb295a4aac7f592b712e651345c6968d230e5ef4b2d98351efe50046eb80a11a765e14a328cb319f65f0412f93bd2c2a3b54c5695532d4e5c0c68882dd1d1200bc68f8d8b2abe42f4bd14eab92e615946d593f12c225f9c4c194cf183a500446086c325fa2604bb48dd7231e35ecbd5935f1daa33ec5ed94659a76461465f8ca9163a5e3c7fa945f237652b49558feb256e25cca268b8d2d1a461cbde965b306a3abc95f95692f0a32ccbe08d051a42))))) (q (q (q (ReplayFast.packedGroup 6 0x38de4bf8ed31c6d66aec4289812df6260cc4982e905d625cca82897f335662b4ab79891009a510ca9093c713025bec4c1989327e26214ab78f6712a64d7c4bf92a70fea23042ba997d300a543497d86e929f21f22c94cd0521bf437c6cd8d9d064a64a2cd5c979310a4fc44c096fb1306624c4bf83a726be159412f81331c8262f4ab79805278e1b3449292a70d5215d4cbe9725335640ac37294d1286d62164c196fb130262149e6972331254f369e6949d12fe5becc3984a513021594c4296a91306624c12f969d057e63e4a41857712a615d48ef53cdad3a2604b7d8983312652744bf825f025e5f9c4bf83a7057e39ac0e8933d26fa4f34c48549d8aca2e34a4e933916363f8ca5692ab27e225fc4c096fb1306624c1d39873094a254cc4296a90d9a097cba2971f1b565a74a008cfd1af64f1caa38f7f19523074b088d111fd62e8494c979f230e5ef4a4c90a902664f4cc3996fb1302260cc49969d0aca62149e3897f094a254cb5486cd0aea15dca8691a11302209c86b964d1f9e4e1a9e9d3d327fe3d8c4d1964f035660245ed928917e6362c1ac8353196639142ba92c122ba2c1c75894eb1a0a346caab92c7324642f4a8792cb25164c2477496811b46425485c9077294a1d442cd891b104a23cc9fa93372761648e7b1804b32454ce6b4e89812df6260cc49897f315a06d4c42805327e20e9c12f9745265a5f9c9e393eb1ebe584499c8133316243847b1822d254561ceb4e988512fe4fc44c196fb1302624c1d3987329d2097cba254e9ad3a53a4c42587392e606d40299872b16315b4cbb5893930a166cc495929a58255a468d95572af65a0496790df252e367483b8877294a64a4c5854e992e606d405094e91ec604cc2b69976ad3b62144bc969d2df6163c4c189812e46624ab4ed6fb12f25a743258981094a62142378983124a163c92a93ef0ff225fc9f896a912a66624c49825f2e8a5104b7d897f27e26214b5489790b1e5a744c189811fde54d44a999893126097cba28e372df6254cb4e84a512f204cc4c189810b1e624c4bf856522c66214b5486cd305a4cb47b198e70ea6549ca855441a8821a849b190810ea61d3c7eb53639306260435085652df612944a9964f0266458c36687f9265a3d8c9b1810f2bca00ec01e980f325a3cdc7eb87532c9554d64a98981311e5e3ab4ed69d2df662144c1953512f226043a8972329695a764c1897f2df654d44a893f112f2163c4c087512d3a25ccc4294b505b2097ca2897451cca4cb2a28d6fb130625fcc4296a912f254d4099897312a226043a894b52bc60b642c7945111ea23dc412856d0d9a4da40298925014266e43ea91790f924d3c2f79022aa6b2614c4297232a69639e2bb90d731cd4d3e929934f1f1e3e94c975535adf615944bf93f1310a5aa43668953130a0e9c4b9805312f2163c4c1898105b2028412f8e652e8a54d424d988f2a4e04cc86b98e730ad54d69f8856512fe26141d3825f2e8a260c4b9898112f2163cc4282d900a602847e18e652df65aa43668925026666e43e3953531ce3d8c8098f6f1f6a3e94af9939b29ad639e4a998e721de579444b59b9a7e225fc12f988512e60b647328565074e5d1499680a12df6254c029858f30ae15b4b7d89810aea15dca86897f27e26214b5486cd074e260ca858fd721ae5994353931533726032c2bd01327fe615c7da550b8aca639c1a3810f12fe097c7bf80a1278e0afc1d3805313062604492858f2df63da4a85846d238a45049009473247e493c7af835929520bf40898eacae8b25fc0eb9744b2ab54843609954b10b260c4c086a92df61fd44a988c10daa1c7cc4284a5272a667c3a8859b123620948698f4711e63cfc99b9174b33f260c4c098852eb25bec35486d50fea230438f995f220a667c4c296fb094a1b544c188c112a625fc4c096f71daa15d41508e2532aa4cfc374997d325a435cb268fcf296d6216b7d898313021b5446086a9310a1d4448d88252e4a39d2c42d6fb1306260435486d50fea230438f995f220a4fc4c428973130a25fcc5683a7057e097c7bf80a11daa6014150829d07821cac99f90ad25465f8c0e8980d2e426304751830cb10b4fc44bf8985074e25ccb7d8ed31306260435486d50fea230438f856504be38dc050988502620d0cb028ef5323a1cac9518f631d22075ca7b8e9732e962164c196fb12a61b5446085751b56260435487f50e3e25cc4c29885014233f42b28b8d293a3b4c5838fed295a513458e968d230e4aac72792ad259a42a44bc892527e2362ccb694011af630742b68fd9174255acb618d050aee5434b85914d319e4afcadd92c725964a5c83b94a5212a368cb40984b1a22346accfc98313025d64b7d89790b1e11bc492999f29e162162b28f7f12f2163c4c189811f4a06e4c939884a907520c4bf5163adf61294b27813322c5520e03e9483247d618e24d857730c542064bf82bf21024302a2fd45f281e4254a5295cf20ed666ea00999aa26335ec68d95572af644c4b408d7f259e556494b8d291fe61eeca5296032a2d58cea529076b2b7656c7b79632a51b4a5c9465767a94a3fca86fd2c11a3655a4aab93c2a2bf50048af53c3a59655ec9e152638936498aaafcd7f226142064bf807d05164202bbcd2bd279e55a4bbc528da51a3fca807cda320ee4a3684a94a4a263) (q (ReplayFast.packedGroup 6 0x46c42ba897112fa2c744bf9207311e362c4c18dab183a4a246598e451fbe594c2b6897300a606d4b4991b10aea25c4c4797e71b56163c85687d50d9a126ca8698012a4e61d43e485d91fae435c3f686a71182423a856c973036a362c6bd89710c6e34ecab490ad1f2a5254cdf98bf1eda50c49d950ad9a7625cc0da805305b2097c6c590ad12e606d402982d92f8e0e9c12f8971015602b48db900f2ade61dcc3c9267032a4732856d9bf215a62fc80780f92765594eb298bf312e606d402997e72f8e2c744bf825f1b16500405580ad2aa655bc6889912aca762fc86f92631a75398e2b68974a1bf34446bd8ca912fa55a49d990df234e34149419480a8bf25dc4bf825f240e38d4bf38cfd19522c1494e8bdb32524b242b68565304a62049578ba1171a4a44a008be5307e5bf4a4c90a912e225f4c4785752f1e34eccc094711b1635ec6d58c1d290a4a245f98cb31c8a3f7cab4945f12e25214247897d0c6e0b6402981b51cc602acb29545f96364a0ca758d0530b255eca2f96811afe4b3c98592972f2641dcb099755294a579ca8b5653810e594c8c44e359c6a25cc02982d91306481ca008bdb19fa32a4582929d325225dc9649281255e15b42b2982517ca393ca4c90a912f246445d08b8d252260fc5f8979730ca391465985770aea2c744b9897f12e225f412f8dab183a59f4a758d05258e34ec3ea86cd09365434c0095271f4a3f5c86b944f1f0202ac05682a5308d4b1e7ef8d7b30b24b1c67e8b0512e255eca2f8d7f26164a2caa79345234e5e9c95f8d111a3538d64bb8979303e25c2b7dc89f10261b34c7f520792fa5dd44c1591385b225fc5828971236e0a94c3b8d3b322660e48f84e639af625f44b8848f28f6623c60e8b05253a2e84ccd8e632f7a362c0da805305b2500431b8dab19fa32a4b4985650aea65dc5c6978f252234ec8448e451fbe55a4807850309ae5fecb268f6d236e50c407580852765403e9f589712d36112c7b08f6d1ebe6074b10942931d650fa898cca912fa2c144b890df1a0a5204898920c9f0325cc4bc858f1f6a3f0ca958f811ec9555e77797291fad63fe46097aaa6174c2cc7f5859b0b2555a7efcd1125814afe95f95592ad23f7aa47d8912c41588e8339622aea30754ba8551392a6544ac0bd637302d5d1e7b091092e8d3be68a282d91df15ade9b796b6aea30c8cbe551d78b561d648eb53c3b29a3d8a9d9cd11130235ec9d993c2b0bb07dcb64985caaa335ec96095691b165542c0bccb3198e362c6bd928d2f6655a47ba922f319e605aa58c57731c955466829550a263553c9a291a727874f3cbd393c2a4f35b248e755e5a1de579444b581bb03625d2c94d2c9255547c665a89851af633f47ea91f129d664a2946cd8b130635eca349928a82f092ca0b58179af651a465993cf198e55eca2f96811afe4b3caac92971a3641dc68294a52f6642547ba9816aaa3346caa895bb2519486e98a903f0ef2486aac7d58f24f23d8a9f0cd8b1af65a9c96097792ad25542ac7c97301ee563aaa8cd8b1306349caa8918f27c244c2bc9cb052f2625c2a0bc039282d5e4e4b98b1b2f254dbe582936f12e14ac66bd92bd2ad232a465f96371966398466392b12ef252c4ba8914ca61335fcabd945eaa8355046825793a8e24a2a9a2d1a7268a633a776ceed202d3ee60ff8fb8a9c35564a7095512f264c2288dc94f223566c694e99b09cc7398ca4753e58ffe4f92ac5c9850ea22534412958aa51b55ecb4092bf2ab255a46bf92cf1b2236949464fdfaa0235fc94b8fdf201d52c66bd9779279e4534abd94b11eea557cbcb97b3240d559e6d59094b08f0e9cc235767a5365d9a9dfd0d72e494f7e9ef93bea40f59f49039558a5634ac4b5391852acd557e6bd955ea8bf35eca2f536d8c9a4db2c42d8852df6260471a960913063a94c495609b10a5bec4c08e352c1225f4252895312f2163c2b2864b02665c6499a97732d665fcc4c14e359c6a25ccc9980ed2df6254c05098bf05b261847d290c712f2668472f923f058625f4ab689829c6b25ccb7d8981014264cc0768e35010a42cc882995f130538d64b996fb0daa2604c42873d014264cc0768e3512f2163c4c1995f0d5215d49538925220a5dbcc3491ff12fa3e94bdd914eb26762144c099332df6254c39e91d1130564cec9989812df662144c1923512e6028478c99bf278e3c442ba976ea46b25cc39e995f0daa15d488280a1254e5dbc4be803b06961aa43fa97e712e648d4b6492f32ee60b0cbf1933d23d60a74a50993727b164ce4c199332ada25f478781f700765ce4099966caadb26044bc98852df655b4acf8fd6b26726044bc89252df6621439e87f50daa1aa42ba92a732665dbc4be94a123ff2604b7d98852ede25f401d834b12f255b416191ff262a5f147eb576fab3e5dbac42d6fb13026214cd5961905ce654acd5c97f2df666ac4c0898331263b4cb54825f32aa621417582e9057e4df4a4187d5091e26044a98575311e521a769d955310a2604b7d898331260bac174897f1da60afc12f937d29056556b7d8981335625fc4c19893310a1594caa825f026639044bf83a7278e62f4ab75955894a254c9af975932aa15d4cbe8e25254e5a4c87786e92eb966ae4c189812df6624cc4299ab12e638dc4b9805305d20baca82897f057e097cc0382d92b7d) (ReplayFast.packedGroup 6 0x1b343ea897f2a4e3f5c7b683a71306435ca6f944f262a39c4aba8f809ce3396c05691b72ade39c44609160a68b2ccc9a298f52ef150ae582897125223fc4a158b8cb25f25d460397d902fa05acc974e4d92e225ec726897f07865d24973972312e94b9e4b8897712f618dc91995d12ff60f0c97386492eae25e2873c97b3112254cbc74e4d92f615b4726897b130a25dc87390da9c9b25ec4bc8e4d1301490ebeb92cf2486425694b90952ece5e74b1956b797425adc4ba5243aac6368a952d401254951de4c188c1204148ce9198980b37b66f44c2523392ee48cc4bd89850b36253ccb98982a3af013c73d5491930a52444c2891f129e475ca3b8fd6a923524441895291fad39364c2891f11223932873c97500a606d41ab8981316e260c8738f8f104a1aa44609242a1b726144c0859b129e260c41290db12e225cc8428fd69c9b261472685751ef13b3ec4798e4adf32c144b896f92f093f168198fc49d8f25c47638ecf2d4148ce4bd8a1d24654f96cc093e4a35b32a4582929d295a4aac58d936f235a461c957962f29322fcc6bd8d8b12fa4224659962d26064f84bbc94811c8a60e467e93851719658ecb18970b1e72304c9386a90e3548ce919856d12f548ce91989811306246c93f897112ee25ec91989751306578cc79898112365c543548ed921d218dc4be927524665c5487489831dba25dc4bd89810b3623eca6587591fad49d6173834311821b0c82593e724ea1ff43f887290e561c9c8158efb12e64a1c7b8995d2a563c0c77b8f010a12524c1d390d91efa515cbee99491f1e4cb40238e4923f143a64ba897712f648cc4be9715249326044c1891b0d8626044b8863713063b64af186a92dfa23044129248a5fb3bec97e528792fe1f74943527f93062094b92523392f615b491983c31b5630744c0897b12fa5c548c28cbf12ee32a4582929d12e225d45d0999b295a4aac7f592b70aee498c69d927f1d923b347b9940121d233f4854954b1306362c76c86a92eea230493a8d7b0aca25cc58e8b8d25225e7c8c397bd1d5e3f7cab492cb252e41dca5290951b465a04abd98591a0a3984c4b954f234e4eca874c97112fa25dc4bd89750aee5c5436189810c6e1f744c18ed90d5215d4460959f3086412c9f3900d2c9a525487495250ffa1fc439391b5246e1b9c3c68f1d21865b5293fc97112fa25dcb8a897b130248cc1e189750aee498c69d8cbf230a30746548b05253a2e84ccd94ad25563fac95b86c31b5649fc4b8897d12ee25ec4ba857713025c5484f527f99fa42a44c18ed90d525dd4460927527ce159458e87290e462e348a9950928025a34c4b927f230e398484e8d112519427e36189831db215d4460959f30864f9cb26949524e640aa931d88924c542fe2ba951aaaaf555c4b85233a46625ec4c090bf213e25dc4c1897d12fe54644b885752b3e5254b9e501992fe40643ee8459271e3d94136926f2d1d48ce4be86c312e225dc4ba897b1db2260c4be9715130242fc84f93a38d5225fca8c89710fba116431b88c10aea567c9f3904b201a610cb26949521d24e8c373878d24654ba62ba951aad173444bbc50bf92f615b4688971512fa1b0c6d5898112e225dc4bd9185197e32a4582929d12ea2e84ccd94ad2556260c35488c10aea5dd42b28b8d28024a44bcf9187255e4adc76c9313311e42fc9f3904b163a34ec39487232a125a2c4b8863708b21f74c21900d25d2549437386ed0f1a5eac8969232ad1725fc67e968b04be42a49af99372e4a454cb3a91bd24fe3dc495e8c1d213a605ab8ac97b12ee5c5473189812ed2260ab8ac97112fa25dcb8a897b1cc654644c086370fba11644c1959f2c9a63644b982d9259227c4ad78ec11ed21254a9291f5236a40cc91b90452d2625d47d297e72d0e5f1c029962132ee5b5cab793c3239d4b264c089710c6e567ca8c964d31b225cc3ee8459259256bc7608f69092a47d48da90332e6a25d4bfe81332fce5f1cb10987130816366ac98fd6ab5f567c7eb52c99302567c3a18fd6a72f1424861571592ee25e44b88e63130225ecb94897d2a32260ca8d90d72e293ed62ba94949cc7398c92f972312e966864bd864933415bf636196289cc7398c4bd542ba856454a731c9811cc615b44ba4e6392ee398c2cd897f12e225f431b85750aee419cb7e97e7272625ccbe382d900a606d44c195e323623ed49cb97faadfb25f44bb897f1cc65bf44b98979259215dc2ba95af074e15dc2ba897712e225f47ca80ab015a54a4c6c956f2ca23eac7b691b7021a260cbb893152bca0c32ad7d3552bc6260a9cbc59b20ce209448d88f311ea25c44b982d9302218dc73d93971fae5944bb895af26d263fc7ac90eb0dea1bcc91c51b18ada5a4c8d8897305b2097c4b88637015602b48db956f1eda61dc7eb844b272e55c4b4d53938aee15d483389710b3618dc24790851fae59444b890851f560e9cc08825f30164e4c4c1977129924da498a88f5293e2644a1e97ef31421fcc90d86e731354d564b9805312e20b644bc90670b3654a4bfc935530ea6364b288fab1f4a53bc47a8983289e4da4a4f8f80adfb25e4c0f8970a59315dc2ba859b11f6531c4c14e639cc633f46548b05253a2f6cc9492c90ada1594c129881255e25dca008be517422e34948983f2dfa5264854945f12e6014c71a81b52d26))) (q (ReplayFast.packedGroup 6 0x55ecaaf95591a22346abfad3e7209611b43c88f6121ae5fd4bd65927b37a2604caf8982b23f260c4ba897d0d86574476c98f2a49352444ba897d337a25dcc3d897b129e4922a14cc1d241962ee4be987b12f65dd44c14ea792fa227c36195d120563a9cc5d94290fca1f6c98a991f249e40fc7c2526392a6498a868cbfb256161ee4bd856d12ea260cc3d897112f625dc76c9491130266f44be923311821b0c86893e712e65744c938fa512f2451c492988f30da0d0c1738979124a1aa47b8846724a63e3ca6e9949112251dac36d02b2e4a61b47c3587b92e225ec4bb8ed9337a26044b8897b12fa25e446086c330f64f9c29a9489205552464c0897b130a48ccae8894f32e6260a952c97517424a92a6ec97502d65372cdec97b0ada66f44bd898124665244763817b02f225c44be93eb2afe0f141c0838512ee18dc22c87dd2ba225d4aed89832b3e63644b995af05b2014c24a87432ea646d498d90451cf65a4cb6b968733513b1e4b8897d337a25ec4bb9519130225e4b9485753086260aabfc97b0ada26044be99bd1306567c4bd89772ed25244919957f02f625c40bc93eb0c6e11644ba8ec712e225f44bd8981292225d4b918dab160a4a745d0999b280266f44bb89832ed248cc7ce8c1d231e18dc3ee95d128e25174cc0848f290a602cb8f987f1a7646d4bfd84d71a2246b2763c9731d8e4fac4b896991f8a6252763cec70aea5252763d23302f625c44bb863708b225f48198ec7291e4cf2763c97712e211644be87dd0c6e5cd491995d105d209a493791e51d8e4062abfc97112fa25ec4c08979337a5ca44c1959f1fad3e764be89772a3225c431b84590fba48ccae8868f1f3a2424abf5491b37a26044c2897712f65da44c159bdb37a15b44bd59bd92e248ccae8897512f625dc31b99bd2f3a5244aed8e4d026665da726d23319fa3934cde897512f625dc4c0979d2922607c4c198e507123074582929d1742666ca568bdb31025ef49558ca91fd65264854857712fe097c0bd817921ce2f9458e940131122fcc5fd96f91c8a3f7cc3b83811a2215945c68cb31b1636ac8f899bd12f625c44be979d0aee498c4c051f19a7647c486f954f250561de4bd897d1c9a5dd44c1588992ea25eccde92332f3a25c44be89770aee607c4bf949100a6260cc72825f02f605e487393eb07020b64ae886372bb662240c59575239a3e548db96930aea61dccbb9879201d439e4b8897d12ee260431b92332ba2123c09990e72ff615d426b900eb1cb57444c0857731c9607e4ba940112e248ccae8897b12ee18dccde979d160a4a745d0999b295a4aac6548c1d1fd625f472689810aee36ac67e897316364dbca389981091e607c99b975f21ce422483e97fb17e62e3469d8cb31c8a526432a9839215253ac7ef8d0530b255ec7c689831d9e0e246c597872eea25f2bc3cd7b30fe5e1aaedc1b52bb64d22a48c975280233f4582929d1742666ca5692ab195266f4919897b183a3fac97797bd293242a44b88e4d12ee26044bc94910712521458e8973311234ec5f8979d1b56260c6c58d11226225ec726977512f944c66bd8565171a66cc6598e451fbe55a489859bd92f615b4cde923712e225f44bd897712ea26044bf92332ba25adc029992f02f605e40da93eb2b6e5a64056988f312a15d4a2790672361488e31b85cd0aea488c7c2592f92e225f44bd8e4d12ee25d44c096b705b2014c582929d1742666ca5692ab195230747f5940112fe66f412f92371a7636ac67e92332ba225e45f892ef23225214ccb8b1d293242a44c1992f28923e54b4c900b2bc61b0c7e1820d040e50ac74e8bdb19663914bcb967d29d63444aa8544992f625c44bb8975246625e4a4296b700a618dcae897fb1f4a512472c8e73047662daa24ce4d12f651244a099bd2d6e260c4be897112ee25d4c47992f337625e431b92332ba25fec3268fa51af6362c67e8b05253a2e84ccd94ad255632a460e8feb25de665ca4c90a9290a2c745f8898105b250044bf825f246e34ec6d596df1f060af472d80ad1fb63db468890c5171a66cc6598e452aa252049a2920c9fb73f6c4ba80531a765b04c488e9d1ce63914c5b906506a60d640b4995b217a5a2aa24c97b337a5adc4c18e4d12e225dc4ba988f325e66ec9198d7b1b1633f4582929d1742666ca5692ab195230747f592ef332e52648548979290a2c745f88981280248dc69d8dab328e2e34cd98cb31c8a3f7cab48d11226143164b889770c6e25f420090c5289166ee726897112ee48cc4bf83a712f252144be8975130266ec4a78575104a54a483393551ec23db4a6f93151ce164be4c18e4d12fa5dd44bd56b7960a4a744ba8ba1333652b49558ca9183a3faca00897112fa25ec726897712fe66f412f92371a7618dc6d58cfd246657444b98b1b26de5214cc0848f301641f4844897917e65feca4c8cb31c8a05ec0bc8fa50caa42a47ef8bdb2d6e260c6c5992f12fa39344bd9775130564be6bd83a730fe55a4965944f312a42540978da32d0255ecc2c8d05290259f4c978ecb32c6075cc9a544f92ee39344c0897f12fa253c9c954c7929e23ec2ba94c6b37b48ccae8897b13023b3c4c1523792e225f44bd898112a615dc931588992e225f4726897712ea260491995d10aee439c4b982d900a66224a86849b12a618dc91b8fa5337a) (q (ReplayFast.packedGroup 6 0x5d6aae0d5210d86570299dd68326766142ae0d5c12a3e5894cb05187a30e4af4a0195452a92543cb1b574190922264ba0526da4da60d4b40956919fa4b2c8c79500afaf5f5c6bd98a6aa832c149488cbf33365e0cb1b940324662c14aa091e72f193b969198b052a823b94bc64ecda79e43ce68d957b2ab2629a954ccfb2a82346c954957b314e43cc76694e0b14f629c9b392972ace41daaa0ccbf2a8143ce67d897f2ab243cca70ccbf29c1559ea5295671b164fe2889d26d22266082bd9d7b322265b62b40d26d2f1a5bccc2c9680ade73444b7952c1a5825e34c375681aad255ecb405563aaf64c2cbeb52cf8aee15d4bc75165a79e4592bebd7d7259e4a5c83b94a52ac64b02a80d3cf252e4596abd916520ed5a06b40950125364b04b195165ad024b04a5256b5ad6a4a0c65a9164b3374a74ccd99b0aacf3694ab3529b9b464a6a960cda32acd58b665a962ca52f36ac94b5835b06a4b02b79d6f325814af6c1a92bca30f5bcc95e568dad1a461abcfd79f230d6086c10944aadb3608468357b3af66341ac6cd8d912f54d4e9a99232ae8f435cba3558fab1e25cab86c57712f563462b2897ab1af635c4be57eb8aea25ea8edd8ab23b54ab695692ccb0630b64c185469a8f24fda998cb051fda4a44bcf8bfb24664cc4a3492152fd548f637886eb24794fb62bb93eca87325fc4848747287157264bb84590fc257229b6c94926d95fdea4a97f6a4b725c431b897f08b2496c8ea98d12e1a5b629bfd23312e21f749bf4fd3a4663f4c4b858d78402635a8afd15f336148ce582929d12e225f46549233337a32fc8c2897b13025e247648ecd2c2661ec60e8983216a65cc1c483c317b636acbba856d3252618c6bd8975174266cc7f585651a7615dcccd8cb31cc24adc5c690a5198e596ca2598351b163f7cab492cb212a368cb40957b30b234146838cfd27524ba4b3e8bf3254965ce4bd8981130648ccae89972b36748ccca399b2a6db1ff49b6587b92f615b44b8897d246625dccde897b130261eca8c927f30c634ec4c19775118236ac3549185197e30746548b05253a2f6cc948feb256e275cbc496131d9225d45d0999b214a2f94b2d98352b3e25ec4bb898324fe15d4cde88c112fa1b0c4c086a92a3225c431b92332ba2578cc08894f104a392cc8596fd26d663b4833904b27ce1ff43f886e90dda424c78e943eab3f567c12f90911b163b64b929313209624944b98b1d0f162fcc6888d2921a1567e4bd8977130615d4cde897d0d8626044b88637246625fc9d1959f31da5254725527fb37a26044c1987b246654640bc978912e225dc4bd86372ba225f493f95af274225cc1738ed526e225fc22c91e524de09a480e9643236e1b0c2ba93a32b3e4414a4a9033240556be4ba897112fa25dccde897b130261ecbc49519130649fc36182e71daa3b649d1527f923649faa8cc97b246657444c0898332e765cc4c2578992f615b4bc4511ba2362612bc4c983130225c44bb897b0c6e25f491995d12f1225fc3ee84592a321b0cacf85752b5e4034ac1949524e64e3abc4c97d337a461465f8b05253a25d45d0999b295a4aac654923330f65e2460e8feb256e2f6cc4099972cb660d45f28983130225ec4bb8971280242dc6d597750d8623046bd93e512e62c746c58ed932be623c9f395a51a761ca439191bd2a12454c7f89785307e32cc73096a71fbe55a4c4a979d213e159467e8b8d1a0a4a0c9845895963a25cc4be9185197e4a74ccd94ad255632a44c28c1d1fd64adc5ed9881332e596cc1a817902f66254056804d1a2255d45f992b0a16f61ecbc4898504be0f0c91989d7216d5e264ba978925fa260c4bd97892bc648cc4b8897d337a26044ba89772ba23b7446086c30aea3b649f3988f1fae588c81552fd930625ecaf1898112e225dc31b99bd246625f436188c1129e392c97e9628af1325ec91995d11302260ccb9c94f32e561ee4be898112e261ec4bd897912fe5ca44c1959f1fad61ee4bc898112f666f44bb92332ba225f44b8987b0d865e244ba8577323e260c354892511824f547c3857531da5fd2c8fc97d337a461465f897712f6647cbce8971246625e4a48978925ee4adc6548b05253a25d45d0999b214a596cc1a898130f615dc9318d3b290a2c741c486c31b562fc4c7998ed2aae35eca0089830d52230485f871b0aca33f43918b8d33663abc8a98e611fbe50a4682956926134ea4c2c930b2611555e4b88977246625e4a48897b323e5e244ba98f331da25f4cde9185197e5e7497b92b719522c1494e8ba133364294b2d9835130261ec2bb92631a76521458e836f07121b0c6d5825f17e218dcbba95572802363467e85651d5e2e34cd98fdf1cc23414c2c957b1f1a490c98593a928522ccc59891530a1a1c8c75393e6b1e725f4cde897712f625c4919978912ea260436195d113063b64c79591f92f615b44bb897912ea48cccde897d30f61b0c4c0897b2ba225c4c8f98ed311e3fd44c186a9124a23047c385752fe93fd64bd987b12fa25c44bb8975246666f44c08dab160a4a744bc91911742666c8528ca917e23fd4a5692ef255e5264c5d9249323e63b4c47864b163a35eca009185197e596cc1a86c3324e34ec4c1892511824f9c3948723228e40ac8de915308ce3fc4c2490ff2a3632cc7308cfd2d4e34147ef98592ad2) (ReplayFast.packedGroup 6 0x1aa4460943504be25c44bd9553129e246cbf5990b20ce6652aa9ced90e2a45147149552aaf30e9cabc97ab21de0e9c91981d927ee54844b88faf28d238a476c8f96a10b2604a1a89791e8225ec4b990852fce48cc1a587ff13065d6435488c1057625c476c96410e2a40a482586d328fa4cea842c971091e260c46086370b364214bf597fb221263b475954c78b36531ab98c9832eb2564cb98543592ea15b44bd52bb8ada25ea7fcc97112e6123c7fc4f4192f615dc7a04e299c5202ac95d4f4192f63d047ca8981286a63647768d7b12e225fcb948983290a2c744b9858f23225da48c7845919f6307469d8b05253a48ccb64940126da07dc16c805320e615b42ba8565143a3f5c5d094d32a3640345c692f51eda6154af68cab295a5f8cbcf8bf11f865ef4bc19153293258dc9068e4528663bc49bb95bb2ad255ecc5395591a22346a9b6c97b130250d4c6c94011e823bb46bd897112fe5ca44c190d7290a2c744b9918f19f6307469d8b05253a15b42ba8565143a2e84a8d900d22125d1c5c692f529a657b46558fed295a5e7cbde936d09622cccc4b956b26ee55a458e8ba128022c145c6989712f626044c192331af625fcbb48bdb25063444954536d92f626049b689830d522304492897112fe116431b8ed92e4a1c5438d91990fe2508cb77901b272e42627a0c971286a52144b98f4105b248cc0fb9193160a4a744bd97f90c922e84ccd94ad0c9a19144c098d91dda35ec4bf97291306435c58e91912ed2463c67d8c1d1a760d2ca0085750c4615947eb96932a3640345c694d31eda1a9c65595ed28b25e7c5f897bd2f065264b1b8e4526ee55a48da87d90fc241ccb8291b7021a362ca3b92cb2ea2437494b97bf20ee4834a529433258146d6919834b130624942c7897112fe116431b91b526965cd4c2a98eb275a45fca60932d1ee255547b298fd2a6d3d064b8897f1e82260c4c086a912f650d4c6c97f931da1934322972921ae163c31b85750c4644248cc95c89e8325c44bf845912f618dcb9a91b51306260435488c1286a6364bfc98ed0c9a1914b9490d70b1e15d4311900d2212598c8cc8f4121864f2a776c97112fe5ca44c1857522123bb2c6cc56d12e950d64bd857712f615d4a1a526f92fe09a4174926ea86b50d4c6c82d9246625e44c0897b12fe25c4c2194951eda3d842478f952fee014cad357f792f615b44ba4f61930225fc4bd8979286a6364c2194951eda51644bd856d12e9516602981b505b248cc0fb89712fce5b248db8f5f239e41cc0439459236952564f8979d201a0b6491981f712e2116431b964d292a5dac7b097f72e7a5fec7b4904523ae25d41a596931f4a55bc02997e7266665dc8e691cf2da26534c3c584392f248cca1a98d930863db4b3c985d12e959e62b6897ab0ab25fc3d49854b0bb5f9cc2e5843930225fc806943531b248cc0fb897912f625c4b2694951ec2610c7b4925b12e964a65ed9928b08715b44bd51d785b202b48eb58d9a46650d40fb898112f6260c4bf89732b2651ecc6c8f61308659e2c1ccbf3307159e64c089830d4e25d44bd959312e2123c22c8637246623043ff91092f8a0d2c98a9679049a3b6439058d99d8a6362c1ccb8d280260e2789d15f28024222a1ac97b0aee25ec4c0897f286a1d0c39f8fd6a86b25fca1a8f131f82651c98b8d7b12f65e7480b8ba1183a34eca008f990aea25ea7ccc97b130625c424a90d71f322c1494e999b30465ef4956898112fe5da48c78cfb2d722e3494890891db255ac9d193772b763444ab490f2a62f25ec4b88495262e2602ca3c97b1f825e7480b8ba11f322c1494e999b30463074bde92ad1e2650d44c188c1197e2fcc4c0897f2ed2463c67d8d3b12e2651c2cb85992c9a435c884984326025ae46558d7b171a500494890892ad6500c9bb8ed92ad2416458e8d111d99651e7e0897b2f3a405c5d08f99160a4a74ccd9823183a5ef49568f13286a260c460898112fe5da48c7897119f634ec31b97fb328e15d4c768b8d20b250049488b1d211255ac9bb917319f626044bf918f202e2e847cc8b05253a666cc118c1d2f7a4ab44b8897b2f3a651c5c692911e265004844956b26ee50d465f8bf313065da469d93891956500c77295bb2af63e346c597d72ab2344468d51739af655a49d195bb2af6629caac8d111a353b367728ecca7472c14ccd9291211225fc4c188c120b22c7465f8bf319f63b94a018cab0d864e8a7e0c97b1f8225c424a8f95286a3c4c4c08983118245cc2ba91089f8350d44bc8f1324664bcc7899435130225ec2ba89830d5223044bc8fc12ba21664b26993722123db49df8ef89f83260c46089791f823da4055910922e53f06bf3923328f2496a80bc56d12f545ce4c186a912f225c491997e72576451476c87149df3260c91997e725e646dcc9b8ef922e5496e4bf92332d924bccab7926fa4de496a789c97b0ada25d2a1ac97b130225c44b9848f130623047fc94351db23acaa1ac97312fe564c2ba9108ae6325c477797311ec13fe67fc94349ddb15d49808f60a3e747cc38b8eeb1dd95a46b488f1323aa405c2bd8fc0aa4711643bb9522a08355bc82090032aed580e919834b130625c4b0197a708a617cc01c816b32e2565ca604fed997e2c1494e8fed295a48cc96692b72f7a4854b465791997e5e44889575b8b26)))) (q (q (ReplayFast.packedGroup 6 0x546c91e897b130655bcbba92aaa47b07641d3834b1d1a3ebc81f923d309a07dc7ea82e930396136460984ca47b48f4919556f943a25ea955d233286a25ec4b897f90c9225d4a4289732d923e947a0825f05762604b4981d9074e0d2c95581f72b4202acab78e7f2b725ca49118fd71f5e3db4c0e52aba46632ac1a58f41074e0764582929d286a25ec4b897f90c922e84ccd94ad255630747f58975280263445c695ed2f3e5ef4a4c98ed290a2c744b9919104be0aec69d8981197e596cbc1898313021aa4460923306963d041d381d912f650d44b885772ff219244ba892504be1764bf3942f2e224d7c41390d71cfa65a47b494792b715e0e5f897832c6e500cae0898313021aa4460923312e225ec2c7863710264fb4746903f22023e12ae0cd7b1f5e4fdcae093312466260c460897b0aee15d44ba96c90b1e26044b8863708b24d2c80697292e8e3f5cb3190d72212537c77597ab0eee5a42998ccfd26625504b798bdb30b255a4a88957b2616629a73fc10f1cfe0c5a9fbc98324664fdca349029228a38a2911d3ed12e150be2e685d91306204c4bd85770aea25c4324897531da19343228981124a163c31b88c1285e219491194892eb61b4c9a696632f561ccca4654359e8226044bd8983246625c44bc9435298e123c24c84951f2a25cc86b95a1036a2304c948fd70d863db4bd597e72d923d7c377961eb2532c1494e9929183a32ac7f5923312e225eca63849513065f94bce8f41091e25cc7ca95a10696260435488c1197e50d44bc81b50932435c58e95e3074e076412f82bb1a7618dcbf396c90ada15d42b286212d263f5c5d09109171a60948ec8f6d25225eac7f69823267a3d7c94497bd3242021c8c494af2806362c76c911f30ce40fc38a940b0fe23444bd392cb201a3bbcb768d7b1fee58ec93652cb99fa4b2c6bd889d108a5d02a63c97b2fca5e74a1a89791e82097c91982bb130225c4bf394c703ee505c8c981b5303a3db4174994d2e1a5cf42ba9693292a65dc9708f62a32748cca6381f71e820aeca0b9193286a50041d381d92fca25ecbce8bf312f2097c60e8d3b130225c431b8983160a4a744b98b1b28e251ec8af8ba130464d1c9b78f132f7a5664ac98d7b2ed247bcb8699632fb245346c585750aca2e34c1c962d20ea33f4b5a9680a3df25ec4c08f41298e564c4b89435246607dc15d89792fce0d2c0ec98d723de4cacc75825f24660aec11a822f2696664abb4c98324665da41c18fd4ab2725ec4c1977512e63d0491981d9298e07dc15d834b23de635ca1a89792fce25ec12f8981046a08bcac99993b326410472a8e8ca98f48cc7a083a7286a097c4c0897112f618dc4c188c10aee3b64a63937f0d865eac9f390d70dd61bc4cac54c792f650d44b88f4112f248cc1a594c726265f94ae08ed91b1635ec65f8c1d160a4a7495d8ba13336608cbde94010aca2e349489089260a15dc2ba9929255a06d44c188c12fce07641df83c12f3a097c15d8d3b130232acbac94031cd2548414f8f51053251e49f38f693242021ca0590d72f4e447c8638d111d0a49b4ab081a32c7539a691996c906960e9c4bc825f057625c499598eb269639a4adc8379070255bc08a9014a69715dc2ba923306960e9c0ec89710c6e260c22c900d26961dcc3ba97ad1fae59347b4956f2d8957064c188c124660d2c1d381d904be0aec4c0897112f618dcbb4859b104a0e0c97092172ff65704a5398ed2f564f9c9a9940aa98f3d044bc94352fca4c4c4bd81b513062304bf3825f130225c431b923310263b64a639521053e3d44a3c90292f56021c8c487fd0fe22274422911f207e5d02a63c97b13023d04a1a93132fca4aec4bc89832f3a531cbba8d8b2ad6260c4b88637118248cc1a581d904be0aec3ff97311db26434c62556b963a32fc5828ba133363074a008565171a4a448448cab28064a74c1197bd260a64a495692332d920d2c0ec83bf07822fcc12f82bb1a7655ac6c58cbf160a2e84ccd940112f615945c692912112260cbba8cab28064a74c1197bd260a2fccbc196930aee15d4c9492ad12f206d4bf3923306965e744c0918f1dde40347eb96ed1ed23d74ab78f5f1a223a2c8c3954f30725e449e7957b24f65f5caac8d1b2f662f6cc0a556b99fa56e4ab596f31dca59ccc2c957b17b649eca889562a62750d47a0898112e225ec4c189730aea5d6476c9312aeb31ffc4c19759118248cc1a581d904be0aec4b886371db2643482c98c59cba56e47b998c52229564e2bb85752b265572965ccbf2cb655ac69d8cbf28065bccab48d8b2d024b2c7ba922f252e633c8b254c78aee531abf2cf412fca0e9c91981d91af63074582929d210a60c458d897112e651c48af98232f7a4d1c4c1898112f65c7c688825f2b6a451415d93ab1fa607dc8c9943517e625e469d86372802505c9c98d8b1db245bc2b68565143a2e845c6983926de3c4cb16959920226604c3f996324da5f64b5a50119e8248cc0ec825f2b6a07dc15d823520215ad65ed96b4a6ff25c431b937f26a54e4e919834b03ee097c15d898112f6260cbb4894f1faa4e4cb4157e5a4663d0484282bb04be07dcada82351306204c460897b2fca48cc0ec9010a10b50d44bc8f4104be26044bd898324662304354908527ee54847a89579246625e47a0908527ee0804a9089831302) (q (ReplayFast.packedGroup 5 0x260c3fc94129f4b25cc7d2805312e63db491992f9200e0aec8db82d91ebe56c4792553db00225c44bd981b12a65f9c2b6897502662604a9e95271306126c919897f0fa21cf4a98914503ee15dc7eb97170aea546c8da580192f62604c0d89710ada25d44c18ed932bd54f64b895272a795f9eca88981303625ec4c1958b12f215b44ba97e70aee15d4919980103ee5c5c0ec83a704be0aeca0b96932ba21664b2690d71eda1a9cad8924f242e49e4919834b03b225c431b849b207e5b4415d950d1306562c4a984fd2f1e635cc878f5f1ee6043cbef8e5321c65f2cb5691f731c6432293cd27912e55a4e919856d12ea60040fb82bb03b2260cac585750aee5434b49895312e2126c31b95db32ee51acc8755b192e218dc91984592b625cacb5857178ada25d4c0085770aea260cac58971093625fcb8b85992c9a536c7b6945912e55c5e4b8897f0fa248cc2b68975300207dc2ba85772a1a260cac5895309365c5cb49856d12ea60044a989710c6e576ccbb898312fe48cc0fb85750aee5434ac5849b0d9a1b74a9c976b1ed225cc92d82a522fd5c5eb8b897328b23db4a4a926ead6307641a596b0b21f48cc1a589710c6e643c79d9204b2a325ecc0d89531302260c4b8881332a2549c2ba958d0aee59944239626b2a325e4ca8897b0ada25d40da96931302606c4c1980132ee562cbf3805324660d2c4b8849b0c6e4b3c0fb82d92d924bcc8e796fb05d2073cc87994d2f02561494256b1ad624caa8bfd233069625c424d863708b24a14b9582d922fe563aca8c97312f24b3e919834b12f62604c0d898312e215b44ba980112a6204c967958b093618dc2ba857703ee65442cc964d310e54e49f99439321e4d9472e5951a466260c4ba980103ee5a4c1a5958b12a625c431b95db32a265dcc43990fb21e56e2c00c98312e23b64caf4fa59f4a6002c0dc98112f6260cc0d89850b3652c2c0dc97b143a25c44bd981b1db230744b8943513063d04a428973246625ecbfc8f952b42606ca008b0524be2e84ccd929d295a125424c90d71302249446086a906960aec12f81d91f6a3f5c76296b9171a57b4bcf97bd163a534c7f686d32d265eacb6483a71f5e3db47af8d7b197e578c2c78d3b0c6e598c9fb98d30dde596ca058d8b20425c9479c9153312e500c7d183813242580cbbb830b0222043cb1d96812a4633f27d1d2330696260c4b88fa3329204449709523aa465f127dad233130623044bd89710932125486b858f130218dc2ba8fb522123bbcbd593d71d1a211481f91d4aff325c4a1a97f912f619244ba98ed290a25cc7a0825f24660aec4c08637130655bc95585750aee) (ReplayFast.packedGroup 4 0x25ecc6a89850b36260ca588980b1ab63542b68974b1ab260ccdb923303fe0f0c173897131aa25fc4c08131329e4c54be2987d2466562cb5f96c9336e07fcc6a897f05ce0f0c4b88131329e260c9ef88c11db226043549333112a3e5c714587d92f261f47eb56bf92e23b644b9898327be23044c096bf1d656356cdb958b27be260491998d51ff226049ef99b72466562c0ff825f07860aecae298d512e6260c354897111825214b5f89790e2a595c2cd98ecad7f2254cdb558b9302562c4bf89712d7e25eaac5c9712b16126c4bd558b9302260cac5988b078666dac45c9713116657ca088984b2bf4f7c4c1988b119e26044b8897b0c6e657c9b0906f12e2622ca08897b336e544cb2b506f92f241bccd08567128665b4b0090a0b2bf657c4bd58ed92e225ec31b98ed2ff5622e4ba897b32bf4f7c4c0898312e23b64caf53df92f615b4cdb93df078648cc4ba82e731154f7e4bd89850b362604a588982a143233c4bc853b0c92163c85093df12965d3ac42c97b310a15b44ba53dfa7be4eb2cb6c9810fea260c354897132da47cc225967e9c7f26144c08983104a38fc9dd59b7b36e25daba7c7f72e9d66decdb897b1302606cca897e712e215b44ba95271306562c919834b02666004a9e81d9074e3ebc2ba85771fae435c3538fa52a1a))) (q (ReplayFast.packedGroup 3 0x66dc173958b24663ee4a58897f12e263547ca81ff1302260c72382ab2c8e09a4135994f262a0864be2928f2fa13ee64b898d512e6123c4bd54b1a46652c4cdb898313023ee44c2891b12e263547ca81ff12f6125424c859b205a4eec80298ab23b6474caf794e72a5a45448a289751db247744608982a3bb48cc8ee81d9057639accdb834103fe26044c193df0d52412c38b91112cee0ce41968ff722494016c6a8fb9130a260c2cd92332b1666dc7ca8981200a098c88d51dd92f6260c4c08fb9130a246cc6a8f952b1666dc91991dd318656b2a58c97131aa25cc247897a9f7363547ca958b336e48cc1e18fb8b1ab) (q (ReplayFast.packedGroup 1 0x260cc5583c312f6261448d95889c7f52c44bf8e3f12f6562c2b68974ab1725ecac5914513064f7c460897131aa125476c89810d521c542ba9108ab17) (ReplayFast.packedGroup 0 0x4bb98851c7e52c44bf8981336e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80000008000000008000000000000000060084000000410200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80000008000000008000000000000000060084000000410200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80000008000000008000000000000000060084000000410200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 52, 58, 86, 91, 101, 102, 171, 207, 235] 0x80000008000000008000000000000000060084000000410200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 51 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 85 ≠ false
    have hv : Q7.OrbitH7.ext p d 85 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
