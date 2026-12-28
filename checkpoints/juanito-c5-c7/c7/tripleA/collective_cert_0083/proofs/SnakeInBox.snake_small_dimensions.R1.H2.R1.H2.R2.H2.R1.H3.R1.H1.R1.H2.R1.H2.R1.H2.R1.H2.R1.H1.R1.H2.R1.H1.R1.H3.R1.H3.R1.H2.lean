import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1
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

def mult (z : Nat) := (adjacent 6 z).toNat + (adjacent 40 z).toNat + (adjacent 48 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 0

set_option maxHeartbeats 5000000 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 40) +
      (l.filter w.contains).countP (adjacent 48) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 40 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 48 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem geometry {p : Path} {w d} (h : Sheet p 7 w d)
    (sub : [6,40,48] ⊆ d) (b : Bool) : PoolCut w b ∧ ∀ x ∈ [6,40,48], 2 ≤ w.countP (adjacent x) := by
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
  have bound (x : Nat) (hx : x ∈ [6,40,48]) :
      ((columns true).filter w.contains).countP (adjacent x) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
  have h0 := bound 6 (by decide)
  have h1 := bound 40 (by decide)
  have h2 := bound 48 (by decide)
  have h0' := subsetCount (columns true) w (adjacent 6) (by decide)
  have h1' := subsetCount (columns true) w (adjacent 40) (by decide)
  have h2' := subsetCount (columns true) w (adjacent 48) (by decide)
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
def ports : List Nat := [6,40,48]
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


namespace TripleALeaf
open Wedge CertH7 Q7.OrbitH7 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 16 v)
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1d232454889)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xce12423807) (leaf 0x131832)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0xd9dac248)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x1f21e42c839) (leaf 0x130e5a4b2)) (leaf 0x1f23dc7a8e9)))) (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0xc257d23c)) (leaf 0x15229c51887)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x119e2c26e)) (leaf 0x1de3ac718ab))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x12b826)) (leaf 0x1822c450841)) (.fork (.fork (leaf 0x3103204c09011221842008) (leaf 0x1576a7290)) (leaf 0x64048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x11b886)) (leaf 0x1141a1)) (.fork (.fork (leaf 0xb215c29847) (leaf 0x10de14426)) (leaf 0x116a2b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xe2dbe24e)) (leaf 0x17e2ec5583b)) (.fork (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x14267d284)) (leaf 0x1fe3ec7b8bf)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0xd0599244)) (leaf 0x1d62b45582b)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x126e46274)) (leaf 0x1fe3c47786f))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xf8dea3d2)) (leaf 0x1a23346588d)) (.fork (.fork (leaf 0x3283505a09c13025442014) (leaf 0x173ee02a0)) (leaf 0x720dc0c817))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(inc h 11 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 60 [44, 28, 124] (by decide)),(prev h 36 6 (by decide))⟩,(up h 124 [123, 122, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(inc h 5 2 (by decide))⟩,(up h 83 [84, 81, 67] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 30 2 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩,⟨⟨(low h 68 [67, 66, 72, 76, 100, 4] (by decide)),(inc h 47 6 (by decide))⟩,(filled h 35 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(pinD h 2 1 (by decide))⟩,(bitC h 15 1 3 (by decide))⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(prev h 26 6 (by decide))⟩,(conC h 10 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 14 4 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 41 6 (by decide))⟩,(up h 127 [125, 123, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(inc h 9 2 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 33 7 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(prev h 20 6 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩,⟨⟨(low h 74 [76, 78, 66, 90, 106, 10] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [11, 12, 27, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1a02402803) (leaf 0xb155b2b4)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x109e0c264)) (leaf 0x1b634c6589b))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x12689c)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0x13766727e)) (leaf 0x1fe3ec758bb)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0xc958b240)) (leaf 0x3a05c0b015229044028)) (.fork (.fork (leaf 0x1be1842f81f) (leaf 0x11fe3846e)) (leaf 0x1fa3c47686d))) (.fork (.fork (.fork (leaf 0xfa1041e83b) (leaf 0xf45e1258)) (leaf 0x19231c43847)) (.fork (.fork (leaf 0x14224447889) (leaf 0x1656c3298)) (leaf 0x3a05406805))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e04407807) (leaf 0xbc5712e0)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xf21842c819) (leaf 0x113e2043e)) (leaf 0x1e23a4738a9))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1298a2)) (leaf 0x1fe3045f8af)) (.fork (.fork (leaf 0x11e22443883) (leaf 0x14d69328a)) (leaf 0x2023f47c8f1)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xd55a3246)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0x1de1fc3784f) (leaf 0x12c651278)) (leaf 0x1fa3e47a8d5))) (.fork (.fork (.fork (leaf 0x18220420839) (leaf 0x12f82e)) (leaf 0x3a0380688ce19832048050)) (.fork (.fork (leaf 0x1422644a889) (leaf 0x188f0a2ac)) (leaf 0xc216428849))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 6] (by decide)),(prev h 0 3 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 25 5 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(inc h 38 5 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(inc h 7 2 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 47 [48, 15, 111] (by decide)),(prev h 31 7 (by decide))⟩,(up h 118 [120, 126, 54] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 62] (by decide)),(inc h 19 4 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩,⟨⟨(up h 72 [71, 68, 80] (by decide)),(inc h 51 6 (by decide))⟩,(cycle h [2, 6, 10, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 3, 71] (by decide)),(prev h 3 4 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(prev h 28 4 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩,⟨⟨(up h 67 [68, 65, 71] (by decide)),(inc h 44 7 (by decide))⟩,(up h 128 [126, 124, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(inc h 10 5 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 55 [63, 39, 119] (by decide)),(inc h 35 4 (by decide))⟩,(up h 122 [124, 126, 106] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 64, 96] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 104 [103, 102, 100, 112, 72, 40] (by decide))⟩,⟨⟨(up h 76 [74, 80, 68] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [36, 40, 44, 48] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x1a2334648c5)) (leaf 0x1ba2844e88d)) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x107607262)) (leaf 0x1141d9))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0xdbdb035e)) (leaf 0x3643c85d0b616628849032)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x133e604be)) (leaf 0x1fe3f47d8eb)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0xc5d84306)) (leaf 0x16e29c51827)) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x11d633270)) (leaf 0x1fa3b4758ad))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xf15db3b4)) (leaf 0x19a32462885)) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x15e6b5294)) (leaf 0x670ae13c24045086))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0xba56d2d8)) (leaf 0x1c62cc558a3)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x11161b268)) (leaf 0x1ea394718a5))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xe5dc4386)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x14622c42883) (leaf 0x1448d8)) (leaf 0x4007f8fa1ec3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xd2d9e33a)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x12964b494)) (leaf 0x400788ec1d034058070))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0xfb5ef25c)) (leaf 0x1be33c6388f)) (.fork (.fork (leaf 0x1ae2dc4c897) (leaf 0x17e6f52a6)) (leaf 0x7a0ec1682b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,(up h 78 [80, 70, 110] (by decide))⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 24 7 (by decide))⟩,(bitC h 43 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(prev h 12 4 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(prev h 37 5 (by decide))⟩,(up h 125 [126, 127, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(prev h 6 2 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(inc h 31 2 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(prev h 18 5 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(inc h 49 6 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(prev h 2 7 (by decide))⟩,(up h 81 [85, 89, 113] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 27 6 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(prev h 15 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 65 [66, 69, 81] (by decide)),(pinD h 43 1 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(prev h 9 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(prev h 34 5 (by decide))⟩,(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(inc h 21 4 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩,⟨⟨(up h 75 [76, 91, 107] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [21, 22, 29, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0xb4561234)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x10be10266)) (leaf 0x1fa3746689d))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0xe05b924c)) (leaf 0x1ee2dc53897)) (.fork (.fork (leaf 0x1021fc3783f) (leaf 0x13be70280)) (leaf 0x1121fb)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xccd92242)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0x13a844)) (leaf 0x1e23bc758cf))) (.fork (.fork (.fork (leaf 0xfa1041e835) (leaf 0xf6de625a)) (leaf 0x360680c918c31044048)) (.fork (.fork (leaf 0x13225449885) (leaf 0x16c6d129c)) (leaf 0x13e23c0f80f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0xbf57723a)) (leaf 0x16a2b452885)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x11662526c)) (leaf 0x1f23c474869))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x12a8a4)) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (.fork (leaf 0x19226444885) (leaf 0x15369f28e)) (leaf 0x54028)))) (.fork (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0xd7da8248)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x13d84a)) (leaf 0x1fe3e47b8b7))) (.fork (.fork (.fork (leaf 0x18a12422805) (leaf 0x130830)) (leaf 0x1b235469895)) (.fork (.fork (leaf 0x13a26c4981b) (leaf 0x2b5)) (leaf 0x1021fc3085f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(inc h 1 2 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 26 2 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(inc h 13 6 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨⟨(up h 63 [64, 55, 31] (by decide)),(inc h 39 7 (by decide))⟩,(bitC h 60 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 8 2 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 62] (by decide)),(inc h 20 2 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨⟨(up h 74 [73, 76, 66] (by decide)),(inc h 53 6 (by decide))⟩,(cycle h [7, 15, 71, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(inc h 4 3 (by decide))⟩,(up h 82 [86, 90, 66] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 29 2 (by decide))⟩,(up h 116 [120, 124, 52] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨⟨(up h 68 [66, 76, 100] (by decide)),(inc h 46 5 (by decide))⟩,(filled h 19 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(inc h 11 3 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 2, 98] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩,⟨⟨(up h 77 [78, 73, 13] (by decide)),(start h 2 (by decide))⟩,(cycle h [47, 48, 63, 64] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1e23a4588a9)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0x10c147) (leaf 0x105603404)) (leaf 0x1f236464859))) (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0xdadae24a)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0x13e8cc)) (leaf 0x2023e47a8d9)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0xc3d802fe)) (leaf 0x16e2a453887)) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0x11be3026e)) (leaf 0x1fa3c4768eb))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xf05d93b0)) (leaf 0x400608be1782e050040)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x15aeae55a)) (leaf 0xf3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0xb85692d0)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x10f617268)) (leaf 0x1ce38c51863))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x128820)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x1021fc30841) (leaf 0x145683286)) (leaf 0x1fe3dc5f87f)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0xd1d9c336)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x128649490)) (leaf 0x2023c4768e9))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x12e8ac)) (leaf 0x3b06e0d019a3284604c)) (.fork (.fork (leaf 0x10f195) (leaf 0x152874)) (leaf 0x7a0ec0e81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(bitC h 34 0 5 (by decide)),(prev h 24 3 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(inc h 12 2 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 124 [122, 128, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(prev h 5 5 (by decide))⟩,(up h 83 [84, 91, 67] (by decide))⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(inc h 30 6 (by decide))⟩,(up h 118 [117, 120, 126] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(prev h 18 3 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(prev h 48 6 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(prev h 2 3 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 27 2 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 64 [63, 48, 32] (by decide)),(inc h 42 5 (by decide))⟩,(up h 127 [123, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(prev h 9 5 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 34 3 (by decide))⟩,(up h 120 [118, 116, 128] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨⟨(bitC h 9 1 1 (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [13, 14, 29, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0xb355f2bc)) (leaf 0x17e27c4d88f)) (.fork (.fork (leaf 0xc214426849) (leaf 0x10ae0e264)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0xdf5b724c)) (leaf 0x17e2dc598a7)) (.fork (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0x1408d0)) (leaf 0x3f43f87d8f21d43685d07a)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xcb58f240)) (leaf 0x2e0580a914c29044028)) (.fork (.fork (leaf 0x1021842f859) (leaf 0x121e3c272)) (leaf 0x1da394668ad))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xf55e3258)) (leaf 0x1b234464849)) (.fork (.fork (leaf 0x1a62cc4a893) (leaf 0x168eca29a)) (leaf 0x1322240c809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0x11d80a)) (leaf 0x16a2a452885)) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x114e22442)) (leaf 0x1e23a4728a9))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0xea5cd252)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x14e23c43883) (leaf 0x15069928c)) (leaf 0x2023e478881)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xd65a5246)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x12d653278)) (leaf 0x1f23d46a8b5))) (.fork (.fork (.fork (leaf 0x9a12422805) (leaf 0xfedf625e)) (leaf 0x1b635c69853)) (.fork (.fork (leaf 0x1b22844c889) (leaf 0x158880)) (leaf 0x1aa34c2a853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(prev h 0 7 (by decide))⟩,(up h 79 [77, 71, 95] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 25 7 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(inc h 13 4 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(pinD h 39 1 (by decide))⟩,(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(inc h 7 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 32 4 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 19 6 (by decide))⟩,(up h 100 [104, 108, 36] (by decide))⟩,⟨⟨(up h 73 [74, 89, 105] (by decide)),(inc h 52 6 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 82 [84, 90, 66] (by decide))⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(prev h 28 6 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(inc h 16 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(up h 67 [65, 71, 83] (by decide)),(inc h 45 6 (by decide))⟩,(up h 128 [124, 120, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(inc h 10 7 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(inc h 35 6 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 2] (by decide)),(inc h 22 4 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩,⟨⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 63 0 (by decide))⟩,(cycle h [41, 42, 105, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2041081101201401802003) (leaf 0x119802)) (leaf 0x1ba2744681d)) (.fork (.fork (leaf 0x10614b) (leaf 0x108e0a264)) (leaf 0x1be36c698cb))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xdcdb2362)) (leaf 0x1111b3)) (.fork (.fork (leaf 0xfa1ec3685d) (leaf 0x134e624c2)) (leaf 0x1fa3ec758db)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0xc7d8830e)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0x11ee36270)) (leaf 0x1e23b4728cd))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x12c8a8)) (leaf 0x19e32463847)) (.fork (.fork (leaf 0x19a2b446885) (leaf 0x161ebc296)) (leaf 0x790ea1cc390610a2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0xbb56f238)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0xf21842c855) (leaf 0x112e1e26a)) (leaf 0x1de39c718a7))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xe75c738c)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0x3105209411822042804) (leaf 0x14585a)) (leaf 0x2023fc7e8c1)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xd45a1246)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x1da1f43684d) (leaf 0x12a64d498)) (leaf 0x400788ee1d83a058070))) (.fork (.fork (.fork (leaf 0x1822042083f) (leaf 0xfc5f125c)) (leaf 0x1e2344668c9)) (.fork (.fork (leaf 0x16e25c43817) (leaf 0x1558fa)) (leaf 0xf21d41c835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 1 [2, 3, 5, 9, 17, 33] (by decide)),(pinD h 0 0 (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩,⟨⟨(bitC h 36 0 2 (by decide)),(inc h 25 3 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(prev h 12 6 (by decide))⟩,(bitC h 24 1 2 (by decide))⟩,⟨⟨(up h 62 [61, 54, 46] (by decide)),(prev h 37 7 (by decide))⟩,(up h 125 [126, 117, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(prev h 6 6 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(inc h 31 5 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩,⟨⟨(up h 70 [66, 86, 102] (by decide)),(inc h 50 6 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(inc h 3 2 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(inc h 28 2 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 128 [127, 126, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 10 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 54 [62, 38, 118] (by decide)),(prev h 34 7 (by decide))⟩,(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 64, 96] (by decide)),(inc h 21 6 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩,⟨⟨(up h 75 [67, 91, 11] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [26, 28, 58, 60] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3204404805) (leaf 0xb5d642c6)) (leaf 0x340380600a113c26048020)) (.fork (.fork (leaf 0xb215429815) (leaf 0x10ce12422)) (leaf 0x3b83f0700dd1b43506605c))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x12781e)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13f6774ec)) (leaf 0x1fa3ec7687d)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0xced96242)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x124e42482)) (leaf 0x1e23bc738cf))) (.fork (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xf7de83ce)) (leaf 0x1b63346584b)) (.fork (.fork (leaf 0x1aa2644a885) (leaf 0x16fed829e)) (leaf 0x1a624c29813))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0xc157b2f4)) (leaf 0x3483905a0ac14a28842024)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x11862926c)) (leaf 0x1da3ac718cb))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0xed5d3254)) (leaf 0x2023045f8a1)) (.fork (.fork (leaf 0x1922a448889) (leaf 0x1546a1540)) (leaf 0x5d03a)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0xd8daa248)) (leaf 0x1822c454831)) (.fork (.fork (leaf 0x106a0b) (leaf 0x12fe584ae)) (leaf 0x1f23dc6b8b7))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x1025fd260)) (leaf 0x1ee35c698c7)) (.fork (.fork (leaf 0x1762744d81b) (leaf 0x2bd)) (leaf 0x1021fc3e87b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 12] (by decide)),(prev h 1 5 (by decide))⟩,(low h 80 [79, 76, 72, 96, 112, 16] (by decide))⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(prev h 26 4 (by decide))⟩,(low h 110 [109, 112, 106, 102, 126, 46] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 40 7 (by decide))⟩,(up h 126 [125, 118, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(inc h 8 6 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(prev h 33 3 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 62] (by decide)),(prev h 20 4 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩,⟨⟨(up h 74 [76, 66, 106] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [9, 41, 73, 105] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(prev h 4 7 (by decide))⟩,(low h 82 [81, 86, 90, 66, 114, 18] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 29 6 (by decide))⟩,(up h 117 [118, 113, 101] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 17 4 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩,⟨⟨(up h 68 [72, 84, 100] (by decide)),(prev h 46 7 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(inc h 11 5 (by decide))⟩,(up h 88 [84, 96, 24] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(prev h 36 4 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 23 4 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩,⟨⟨(up h 77 [78, 93, 13] (by decide)),(start h 6 (by decide))⟩,(cycle h [61, 62, 63, 64] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1422744c895)) (leaf 0x1ba2844e89b)) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x104e02262)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x12581a)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x13165b4b4)) (leaf 0x1f23dc7a879)))) (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0xc357f2fc)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x11ae2e26e)) (leaf 0x1f63ac718ab))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0xefdd8256)) (leaf 0x400608bc1702c050040)) (.fork (.fork (leaf 0x15623c45883) (leaf 0x157ea8290)) (leaf 0x70060))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0xb7d68236)) (leaf 0x1c62ac528a3)) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x10e615428)) (leaf 0x1ca38c51863))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xe3dc024e)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1021fc3e841) (leaf 0x143856)) (leaf 0x1fe3dc778bf)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xd159b244)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x13b8c6)) (leaf 0x114a27))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0xf95eb3d4)) (leaf 0x1da3344684d)) (.fork (.fork (leaf 0x3283505a09c13025449014) (leaf 0x151872)) (leaf 0x820e410819))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,(up h 78 [77, 80, 110] (by decide))⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 24 2 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(prev h 36 7 (by decide))⟩,(up h 124 [123, 122, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(prev h 5 4 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 30 4 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 18 2 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(inc h 47 7 (by decide))⟩,(filled h 47 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(inc h 2 2 (by decide))⟩,(up h 81 [82, 85, 113] (by decide))⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(prev h 26 7 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 14 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 64 [63, 62, 32] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 127 [123, 119, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(inc h 9 4 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 34 1 (by decide))⟩,(conC h 9 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(prev h 20 7 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩,⟨⟨(low h 74 [73, 76, 78, 90, 106, 10] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [12, 16, 28, 32] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0xb255d2b8)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x10a60d264)) (leaf 0x3e86f0dc1b63284d05a))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0xdedb624c)) (leaf 0x1ea2d452835)) (.fork (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x13866927e)) (leaf 0x1fe3ec5d87b)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0xca58d240)) (leaf 0x3a05c0a914c29044028)) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x120e3a272)) (leaf 0x1e23b45686d))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xf4de2258)) (leaf 0x1b2344648c5)) (.fork (.fork (leaf 0x1a22844888f) (leaf 0x14d86a)) (leaf 0x9a11406805))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c07807) (leaf 0xbd5732e4)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xf216424819) (leaf 0x114621440)) (leaf 0x1f23a4738a9))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0xe95cb252)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0x14e23c44887) (leaf 0x1468dc)) (leaf 0x2023f4788c1)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xd5da4246)) (leaf 0x1de2fc5788f)) (.fork (.fork (leaf 0x108a0f) (leaf 0x12ce52278)) (leaf 0x1fa3e47a875))) (.fork (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0xfddf425e)) (leaf 0x1b635469853)) (.fork (.fork (leaf 0x1b22644a889) (leaf 0x1578fe)) (leaf 0xc21742884d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(prev h 0 5 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 25 6 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(inc h 13 3 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(inc h 38 7 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(inc h 7 4 (by decide))⟩,(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(inc h 32 2 (by decide))⟩,(up h 118 [120, 86, 54] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 19 5 (by decide))⟩,(up h 100 [98, 104, 108] (by decide))⟩,⟨⟨(up h 72 [71, 80, 104] (by decide)),(pinD h 52 0 (by decide))⟩,(cycle h [2, 6, 34, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 15, 71] (by decide)),(prev h 3 6 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(prev h 28 5 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(inc h 16 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(up h 67 [68, 71, 83] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 128 [126, 120, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 10 6 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 35 5 (by decide))⟩,(up h 122 [124, 126, 58] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(inc h 22 2 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩,⟨⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [38, 40, 46, 48] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x1e23b4688cd)) (leaf 0x1ba2844e81d)) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1328b4)) (leaf 0x1181d9))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xdc5b1360)) (leaf 0x10d1b3)) (.fork (.fork (leaf 0x1021f43d86d) (leaf 0x1346614c0)) (leaf 0x1fe3f47d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0xc6d8630a)) (leaf 0x1622a4538a5)) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x11de34466)) (leaf 0x1da3ac5686d))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xf25dd3b8)) (leaf 0x19231442845)) (.fork (.fork (leaf 0x19a27446885) (leaf 0x14b866)) (leaf 0x790da1ac35061092))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x11c888)) (leaf 0x2c8550a614828c41022)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x13583a)) (leaf 0x1ee3bc738e3))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xe6dc6250)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0x12a23444885) (leaf 0x14968b288)) (leaf 0x4007f8fa1ec3b86f07e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x123896)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x129e4c496)) (leaf 0x400788ee1d834058070))) (.fork (.fork (.fork (leaf 0x1821041f831) (leaf 0xfbdf025c)) (leaf 0x1e2344678cd)) (.fork (.fork (leaf 0x16e25c49817) (leaf 0x181efc2a8)) (leaf 0xfa1b41e82d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(pinD h 25 1 (by decide))⟩,(bitC h 43 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(prev h 12 5 (by decide))⟩,(bitC h 24 1 0 (by decide))⟩,⟨⟨(up h 62 [61, 64, 54] (by decide)),(prev h 37 6 (by decide))⟩,(up h 125 [126, 127, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(prev h 6 4 (by decide))⟩,(up h 84 [83, 82, 88] (by decide))⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(prev h 31 3 (by decide))⟩,(up h 118 [117, 86, 54] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(prev h 18 7 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨⟨(up h 70 [66, 78, 102] (by decide)),(pinD h 50 0 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(pinD h 3 1 (by decide))⟩,(low h 81 [82, 83, 85, 89, 65, 17] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(up h 66 [68, 70, 74] (by decide)),(inc h 43 6 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(prev h 34 6 (by decide))⟩,(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 96] (by decide)),(inc h 21 5 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩,⟨⟨(up h 75 [73, 91, 11] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [22, 30, 54, 62] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0xb4d622c2)) (leaf 0x1822844c891)) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x10c611420)) (leaf 0x1ba3344e85d))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0xe0dba24c)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xfe1ec3783f) (leaf 0x13e6754e8)) (leaf 0x1fa3ec7a8ed)))) (.fork (.fork (.fork (.fork (leaf 0x720840c815) (leaf 0xcdd94242)) (leaf 0x15a2ac5182b)) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0x124641274)) (leaf 0x1e23bc7586f))) (.fork (.fork (.fork (leaf 0xfa1041e81d) (leaf 0xf75e73cc)) (leaf 0x19e3346584b)) (.fork (.fork (leaf 0x16a2744c895) (leaf 0x14f86e)) (leaf 0x19e23c2780f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0xc057923a)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x11762726c)) (leaf 0x1f23a4648a9))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xecdd2254)) (leaf 0x118a2f)) (.fork (.fork (leaf 0x15222442809) (leaf 0x153ea053e)) (leaf 0x5a034)))) (.fork (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0xd85a9248)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x12f65727a)) (leaf 0x1f23dc738d7))) (.fork (.fork (.fork (leaf 0xca13422805) (leaf 0x1015fb260)) (leaf 0x1be3646b8d3)) (.fork (.fork (leaf 0x13a26c4581b) (leaf 0x2b9)) (leaf 0x1ce38c33863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(prev h 1 3 (by decide))⟩,(up h 80 [76, 72, 96] (by decide))⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(prev h 26 3 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(inc h 13 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 63 [61, 55, 31] (by decide)),(prev h 40 5 (by decide))⟩,(up h 126 [125, 122, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 28] (by decide)),(inc h 8 4 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(inc h 33 2 (by decide))⟩,(up h 119 [120, 117, 55] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 14, 62] (by decide)),(prev h 20 3 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩,⟨⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [7, 39, 71, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(inc h 4 5 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(inc h 29 4 (by decide))⟩,(up h 116 [124, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 17 3 (by decide))⟩,(conC h 11 (by decide))⟩,⟨⟨(up h 68 [66, 84, 4] (by decide)),(prev h 46 6 (by decide))⟩,(filled h 25 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(inc h 11 4 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(inc h 36 3 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 2] (by decide)),(inc h 23 2 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩,⟨⟨(up h 77 [78, 69, 13] (by decide)),(start h 4 (by decide))⟩,(cycle h [49, 51, 113, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x17e2ec5b8b3)) (leaf 0x1ba2844e895)) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x106605262)) (leaf 0x1101d9))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xdb5af35c)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x13365f4bc)) (leaf 0x1f23d4748d9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xc4581300)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x138840)) (leaf 0x1e23b4758ad))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0xf0dda3b2)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x14a864)) (leaf 0x7f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0xb956b2d4)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0xee15c29817) (leaf 0x110619268)) (leaf 0x1d2394718a5))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xe55c3250)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1021f430841) (leaf 0x146685286)) (leaf 0x4007f8f61dc3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xd259d338)) (leaf 0x1da2b45588d)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x128e4a492)) (leaf 0x2023c4768b1))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xfadee25c)) (leaf 0x1be3446788f)) (.fork (.fork (leaf 0x16e2644b893) (leaf 0x153876)) (leaf 0x1422741081d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 78 [80, 74, 110] (by decide))⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(inc h 24 5 (by decide))⟩,(bitC h 43 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(prev h 12 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(prev h 37 4 (by decide))⟩,(up h 124 [122, 116, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(prev h 5 6 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(prev h 18 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 49 0 (by decide))⟩,(filled h 62 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(prev h 2 5 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 27 4 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 15 2 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 64 [62, 48, 32] (by decide)),(inc h 42 7 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(prev h 9 6 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 34 4 (by decide))⟩,(up h 120 [118, 128, 88] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 21 3 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩,⟨⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x11a884)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0x1a218428849) (leaf 0x133836)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xdfdb824c)) (leaf 0x1ee2fc5b8a7)) (.fork (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x13ae6e280)) (leaf 0x10ea1b)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x121812)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x1021842c851) (leaf 0x122e3e272)) (leaf 0x1fa3b4668ad))) (.fork (.fork (.fork (leaf 0x820f41a82d) (leaf 0x12d82a)) (leaf 0x3a06c0d019231844048)) (.fork (.fork (leaf 0x1a625c49883) (leaf 0x14e86c)) (leaf 0x7a0b40e80d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0xbe57523a)) (leaf 0x16a2a452825)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x115623444)) (leaf 0x1f23c4748c9))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xeb5cf252)) (leaf 0x1fe2fc5d83f)) (.fork (.fork (leaf 0x1922a444887) (leaf 0x14785e)) (leaf 0x42004)))) (.fork (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x124898)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0x1ea1f43a835) (leaf 0x12de54278)) (leaf 0x1fe3e47b8e7))) (.fork (.fork (.fork (leaf 0xaa12422805) (leaf 0xffdf825e)) (leaf 0x1b634c49853)) (.fork (.fork (leaf 0x17627c4e89b) (leaf 0x18ff182b0)) (leaf 0x1b634c2d853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 40 [36, 48, 104] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(inc h 13 5 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 39 5 (by decide))⟩,(conC h 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 32 6 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 22] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 53 0 (by decide))⟩,(cycle h [6, 14, 22, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(inc h 4 1 (by decide))⟩,(up h 82 [84, 90, 18] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(prev h 28 7 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 16 7 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨⟨(up h 68 [67, 84, 100] (by decide)),(pinD h 46 0 (by decide))⟩,(filled h 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 58 [62, 26, 122] (by decide)),(inc h 35 7 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 2] (by decide)),(inc h 22 6 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩,⟨⟨(up h 77 [78, 79, 93] (by decide)),(inc h 63 7 (by decide))⟩,(cycle h [41, 45, 105, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x107103) (leaf 0xb0559232)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x10960b264)) (leaf 0x1be36c6989b))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0xdd5b3364)) (leaf 0x1171b3)) (.fork (.fork (leaf 0xfa1d43685d) (leaf 0x13f8ce)) (leaf 0x1fa3ec6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x120810)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0x11f63746c)) (leaf 0x1fa3c4768cd))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xf3de0258)) (leaf 0x1ae32463847)) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x14c868)) (leaf 0x9211404805))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xbbd702de)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x11361f43c)) (leaf 0x3d8770e81ce31853066))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0xe7dc838e)) (leaf 0x1fe3045f8b7)) (.fork (.fork (leaf 0x3105208c11021441004) (leaf 0x14c69128a)) (leaf 0x2023fc7c8c1)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xd4da2246)) (leaf 0x1622bc5588f)) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x13c8c8)) (leaf 0x400788ee1d83a0680b0))) (.fork (.fork (.fork (leaf 0x1821041c831) (leaf 0xfcdf225c)) (leaf 0x1e234466851)) (.fork (.fork (leaf 0x1422644b889) (leaf 0x15687c)) (leaf 0xfa1ec1e83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(bitC h 0 0 3 (by decide)),(inc h 0 1 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 25 4 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(prev h 12 7 (by decide))⟩,(bitC h 24 1 5 (by decide))⟩,⟨⟨(up h 62 [58, 54, 46] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(prev h 31 6 (by decide))⟩,(up h 118 [120, 126, 102] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 19 3 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 51 0 (by decide))⟩,(cycle h [2, 4, 34, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(prev h 3 3 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 28 3 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(prev h 15 7 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 44 5 (by decide))⟩,(up h 128 [127, 124, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 10 4 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(pinD h 35 1 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 24, 96] (by decide)),(inc h 21 7 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩,⟨⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [29, 30, 61, 62] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0xb6d662ca)) (leaf 0x1101a1)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x10d613424)) (leaf 0x1fe37c6d85f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xe1dbc24e)) (leaf 0x17e2ec598ab)) (.fork (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x1428d4)) (leaf 0x1fa3d47687d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x122814)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xd219431845) (leaf 0x125e44274)) (leaf 0x1fe3c4778cf))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xf85e93d0)) (leaf 0x19a32c4584b)) (.fork (.fork (leaf 0x13a25442815) (leaf 0x1706d95b0)) (leaf 0x1322540c815))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x11e88c)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x13783e)) (leaf 0x1f63bc758e3))) (.fork (.fork (.fork (leaf 0xf21041c837) (leaf 0xee5d5254)) (leaf 0x2023045f841)) (.fork (.fork (leaf 0x15226444809) (leaf 0x1488e0)) (leaf 0x43)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0xd95ab248)) (leaf 0x1e230458891)) (.fork (.fork (leaf 0x1f22043c877) (leaf 0x1306594b0)) (leaf 0x112a23))) (.fork (.fork (.fork (leaf 0xae12423807) (leaf 0x1035ff260)) (leaf 0x1ee35c69897)) (.fork (.fork (leaf 0x17626c4981b) (leaf 0x63e)) (leaf 0x15229444885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(prev h 1 7 (by decide))⟩,(bitC h 15 1 1 (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 26 5 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 14 2 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 126 [122, 118, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 33 5 (by decide))⟩,(up h 119 [120, 127, 103] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 20 5 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩,⟨⟨(up h 74 [78, 66, 10] (by decide)),(prev h 54 7 (by decide))⟩,(cycle h [10, 12, 74, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 60] (by decide)),(inc h 17 6 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 47 1 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(inc h 11 6 (by decide))⟩,(up h 88 [96, 72, 120] (by decide))⟩,⟨⟨(up h 60 [59, 64, 124] (by decide)),(prev h 36 5 (by decide))⟩,(conC h 8 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 3] (by decide)),(inc h 23 6 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩,⟨⟨(up h 77 [73, 93, 13] (by decide)),(finish h)⟩,(cycle h [66, 68, 82, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1ba3344e88d)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0x18e12423807) (leaf 0x1318b2)) (leaf 0x1f23646a8c9))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0xd9dac356)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x13165b27a)) (leaf 0x1f23dc7a8d9)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0xc2d7e23c)) (leaf 0x15229c51827)) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x11a62d26e)) (leaf 0x1f63ac718cb))) (.fork (.fork (.fork (leaf 0xf21041c835) (leaf 0x12b8a6)) (leaf 0x20230450841)) (.fork (.fork (leaf 0x113189) (leaf 0x1576a754c)) (leaf 0x6604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0xb7567236)) (leaf 0x1c629c528a3)) (.fork (.fork (leaf 0xee1642b853) (leaf 0x10e615266)) (leaf 0x1ce39471863))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xe35bf24e)) (leaf 0x1f62fc5d83b)) (.fork (.fork (leaf 0x1021fc3e861) (leaf 0x142e7e284)) (leaf 0x1fe3ec7787f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xd0d9a244)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x13b846)) (leaf 0x1e23bc6786f))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0xf95eb25a)) (leaf 0x1da3346588d)) (.fork (.fork (leaf 0x3283505a09812a24842014) (leaf 0x173ee05be)) (leaf 0x13225c0c817))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(prev h 11 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(inc h 36 7 (by decide))⟩,(up h 124 [123, 122, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(inc h 5 3 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(inc h 30 3 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 60] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 96 [80, 128, 32] (by decide))⟩,⟨⟨(bitC h 3 1 3 (by decide)),(prev h 47 6 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 2 1 (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 26 7 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 14 5 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨⟨(up h 64 [63, 62, 48] (by decide)),(inc h 41 7 (by decide))⟩,(up h 127 [125, 119, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 9 3 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 119 [120, 103, 55] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(inc h 20 7 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩,⟨⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(prev h 55 7 (by decide))⟩,(cycle h [11, 12, 75, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0xb1d5c2b6)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x109e0c416)) (leaf 0x1f636c6989b))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0xde5b524c)) (leaf 0x1ea2d452895)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x137e6827e)) (leaf 0x1fe3ec6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0xc9d8c240)) (leaf 0x3a05c0b015229844028)) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x139842)) (leaf 0x1e23b4668ad))) (.fork (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xf45e13c0)) (leaf 0x1b2344648c7)) (.fork (.fork (leaf 0x1a224447889) (leaf 0x165ec4298)) (leaf 0x5a09406805))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0xbcd722e2)) (leaf 0x15a2a452885)) (.fork (.fork (leaf 0x1b21842c819) (leaf 0x11462126a)) (leaf 0x1f23a4738c9))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0xe8dca252)) (leaf 0x1fe3045f89f)) (.fork (.fork (leaf 0x12e23c44887) (leaf 0x14685c)) (leaf 0x2023f47c8c1)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xd55a3344)) (leaf 0x1de2bc5588f)) (.fork (.fork (leaf 0x1de1fc3782f) (leaf 0x12c6514a0)) (leaf 0x1fa3e47a8b5))) (.fork (.fork (.fork (leaf 0x18210418821) (leaf 0x12f8ae)) (leaf 0x1121d1)) (.fork (.fork (leaf 0x1422644a819) (leaf 0x15787e)) (leaf 0x19a32c2684b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(prev h 0 4 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 25 5 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(inc h 13 2 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 38 6 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(inc h 7 3 (by decide))⟩,(low h 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 22] (by decide)),(prev h 19 4 (by decide))⟩,(up h 100 [99, 104, 108] (by decide))⟩,⟨⟨(up h 72 [71, 68, 104] (by decide)),(inc h 51 7 (by decide))⟩,(cycle h [2, 6, 18, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(prev h 3 5 (by decide))⟩,(up h 82 [84, 86, 66] (by decide))⟩,⟨⟨(up h 44 [48, 12, 108] (by decide)),(inc h 28 5 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(inc h 16 2 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩,⟨⟨(up h 67 [68, 71, 75] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 128 [126, 124, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(prev h 10 5 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨⟨(up h 55 [63, 23, 119] (by decide)),(prev h 35 4 (by decide))⟩,(up h 122 [124, 126, 90] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 96] (by decide)),(pinD h 22 1 (by decide))⟩,(bitC h 39 1 2 (by decide))⟩,⟨⟨(up h 76 [74, 80, 12] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [37, 38, 101, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x1e23a4688c9)) (leaf 0x1422744681d)) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x132834)) (leaf 0x1151d9))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xdc5b124a)) (leaf 0x3643c85d0b416628849032)) (.fork (.fork (leaf 0x1021f43d875) (leaf 0x13466127c)) (leaf 0x1fe3f47d8db)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0xc6585308)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x11de34270)) (leaf 0x1da3ac668ad))) (.fork (.fork (.fork (leaf 0xf60ec1581b) (leaf 0xf1ddc3b6)) (leaf 0x19a32462845)) (.fork (.fork (leaf 0x15a27446885) (leaf 0x15eeb6294)) (leaf 0x3905a0ac15021012))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x11c808)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0xf21842c857) (leaf 0x111e1c268)) (leaf 0x1de3a4738e3))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xe65c5250)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0x14621441803) (leaf 0x148e8a288)) (leaf 0x4007f8fa1ec3b85f07e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x123816)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x129e4c276)) (leaf 0x400788ee1d034058070))) (.fork (.fork (.fork (leaf 0x1821041f839) (leaf 0xfb5ef3dc)) (leaf 0x1de37c6788f)) (.fork (.fork (leaf 0x16e27c4b893) (leaf 0x154878)) (leaf 0x15a2ac1682b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(pinD h 25 0 (by decide))⟩,(bitC h 43 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 12 5 (by decide))⟩,(low h 89 [90, 93, 81, 73, 121, 25] (by decide))⟩,⟨⟨(up h 62 [61, 64, 58] (by decide)),(inc h 37 6 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(prev h 6 3 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(inc h 31 3 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 61] (by decide)),(prev h 18 6 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨⟨(up h 70 [66, 78, 86] (by decide)),(inc h 49 7 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(inc h 27 7 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(up h 65 [66, 81, 1] (by decide)),(inc h 43 5 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 34 6 (by decide))⟩,(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 96] (by decide)),(prev h 21 4 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩,⟨⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [21, 22, 85, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0xb45612c0)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0x1a615429813) (leaf 0x10c611266)) (leaf 0x1fa3746685d))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0xe05b9370)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xfe1ec3b83f) (leaf 0x13be704de)) (leaf 0x1181fb)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xcd593242)) (leaf 0x15a2ac5188b)) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0x13a8c4)) (leaf 0x1e23bc758af))) (.fork (.fork (.fork (leaf 0xfa1041e82d) (leaf 0xf75e725a)) (leaf 0x3a06c0d019231862048)) (.fork (.fork (leaf 0x16a2744a893) (leaf 0x16ced229c)) (leaf 0x15e23c1780f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0xbfd7823a)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x116e2626c)) (leaf 0x1e23a4648a9))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xec5d1254)) (leaf 0x1101bf)) (.fork (.fork (leaf 0x1922a444885) (leaf 0x153ea028e)) (leaf 0x5602c)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xd7da834e)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x13d8ca)) (leaf 0x1fe3e47b877))) (.fork (.fork (.fork (leaf 0xaa13422805) (leaf 0x1308b0)) (leaf 0x1ea35469895)) (.fork (.fork (leaf 0x1762744d88b) (leaf 0x2b7)) (leaf 0x1ca38c32863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(prev h 1 2 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(inc h 26 3 (by decide))⟩,(up h 110 [102, 126, 46] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(prev h 13 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 63 [61, 59, 31] (by decide)),(prev h 39 7 (by decide))⟩,(bitC h 60 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 8 3 (by decide))⟩,(up h 85 [86, 81, 69] (by decide))⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 119 [120, 117, 87] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 62] (by decide)),(inc h 20 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨⟨(up h 74 [73, 78, 90] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [7, 23, 71, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(inc h 4 4 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 29 3 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 17 2 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩,⟨⟨(up h 68 [66, 84, 100] (by decide)),(inc h 46 6 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(prev h 11 3 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 2] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩,⟨⟨(up h 77 [78, 69, 93] (by decide)),(start h 3 (by decide))⟩,(cycle h [49, 50, 113, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1e23b4588ad)) (leaf 0x1422744a88d)) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x105e04262)) (leaf 0x3b03806c8d61a83204c058))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xdb5af24a)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x13365f27c)) (leaf 0x2023e47a879)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xc458123c)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x11c63126e)) (leaf 0x1e23b4758cd))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xf0dda256)) (leaf 0x400608be1782e058040)) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x15b6af55c)) (leaf 0x7e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0xb8d6a2d2)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0xee15c29847) (leaf 0x10fe18268)) (leaf 0x1d638c51863))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1288a0)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x1021f43c861) (leaf 0x145e84286)) (leaf 0x1fe3bc5f87f)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0xd259d244)) (leaf 0x15a2ac5282d)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x128e4a276)) (leaf 0x1e23b4748d1))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xfa5ed25c)) (leaf 0x3b0680cd1943104604c)) (.fork (.fork (leaf 0x117195) (leaf 0x17aeee2a4)) (leaf 0x13a26c0e81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(cycle h [86, 88, 118, 120] (by decide))⟩,(up h 78 [80, 74, 70] (by decide))⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(inc h 24 4 (by decide))⟩,(low h 108 [107, 106, 112, 100, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 12 3 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(inc h 37 4 (by decide))⟩,(up h 124 [122, 128, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 5 6 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 30 7 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(inc h 18 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(prev h 48 7 (by decide))⟩,(filled h 61 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(prev h 2 4 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 27 3 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 64 [62, 60, 48] (by decide)),(inc h 42 6 (by decide))⟩,(up h 127 [119, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(inc h 9 6 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 34 4 (by decide))⟩,(up h 120 [118, 116, 104] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 21 2 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨⟨(bitC h 9 1 5 (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x11a804)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x10ae0e41a)) (leaf 0x1fa3746d89d))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0xdf5b736c)) (leaf 0x17e2dc59837)) (.fork (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0x13a66d280)) (leaf 0x3f43f07d8f21d43685d07a)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0xcbd90240)) (leaf 0x3a05c0b015229852088)) (.fork (.fork (leaf 0xc21742c821) (leaf 0x12263d272)) (leaf 0x1da3945686d))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xf5de4258)) (leaf 0x3a06c0d019231044048)) (.fork (.fork (leaf 0x1a626c4b893) (leaf 0x1696cb29a)) (leaf 0x11e22c0780b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x11d88a)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x11562326a)) (leaf 0x1f23a4728a9))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0xeadce252)) (leaf 0x17e2ec5b83f)) (.fork (.fork (leaf 0x15226444887) (leaf 0x150e9a28c)) (leaf 0x2023e460881)))) (.fork (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0xd65a5348)) (leaf 0x1e2304588af)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x12d6534a4)) (leaf 0x1f23d45a875))) (.fork (.fork (.fork (leaf 0x18a13424845) (leaf 0xff5f725e)) (leaf 0x1ae34c49853)) (.fork (.fork (leaf 0x14226444819) (leaf 0x158900)) (leaf 0x1ae34c2b853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 25 7 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(prev h 13 4 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(inc h 39 4 (by decide))⟩,(low h 125 [126, 121, 117, 109, 93, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(inc h 7 7 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 116] (by decide))⟩,⟨⟨(up h 48 [46, 44, 16] (by decide)),(inc h 32 5 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 19 7 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 73 [75, 77, 105] (by decide)),(inc h 52 7 (by decide))⟩,(cycle h [5, 7, 69, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 28 7 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(inc h 16 6 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩,⟨⟨(up h 68 [67, 76, 84] (by decide)),(inc h 45 7 (by decide))⟩,(up h 128 [124, 96, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(prev h 10 7 (by decide))⟩,(up h 88 [87, 96, 120] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(prev h 35 6 (by decide))⟩,(up h 122 [124, 90, 58] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 22 5 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩,⟨⟨(up h 76 [80, 68, 12] (by decide)),(pinD h 63 1 (by decide))⟩,(cycle h [41, 43, 105, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x105103) (leaf 0x119882)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xa21342280d) (leaf 0x108e0a412)) (leaf 0x1f637c6d8d3))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0xdd5b324a)) (leaf 0x1161b3)) (.fork (.fork (leaf 0x1fa2043e875) (leaf 0x13f84e)) (leaf 0x1fa3ec758bb)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0xc8589310)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x1be1842f84f) (leaf 0x11f637270)) (leaf 0x1e23b4728ad))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xf35df258)) (leaf 0x1ae32463887)) (.fork (.fork (leaf 0x15a2344280d) (leaf 0x1626bd296)) (leaf 0x10a20c02803))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0xbbd70238)) (leaf 0x15229451885)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x11361f26a)) (leaf 0x1ee39c718a7))) (.fork (.fork (.fork (leaf 0x1660ec19823) (leaf 0xe7dc8250)) (leaf 0x1822fc5b8af)) (.fork (.fork (leaf 0x3105209411021441004) (leaf 0x1458da)) (leaf 0x2023fc7c8f1)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xd45a1340)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x1da1f43682d) (leaf 0x13c848)) (leaf 0x400788ee1d83a068070))) (.fork (.fork (.fork (leaf 0x1821041e821) (leaf 0xfc5f13e0)) (leaf 0x1e234466891)) (.fork (.fork (leaf 0x1ae2dc4b817) (leaf 0x1857032aa)) (leaf 0x820fc1c837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(bitC h 0 0 2 (by decide)),(pinD h 0 1 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(prev h 25 3 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(inc h 12 7 (by decide))⟩,(bitC h 24 1 4 (by decide))⟩,⟨⟨(up h 62 [64, 58, 126] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(prev h 6 7 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 47 [48, 39, 111] (by decide)),(inc h 31 6 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 19 2 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩,⟨⟨(up h 70 [66, 86, 6] (by decide)),(inc h 50 7 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(inc h 3 3 (by decide))⟩,(up h 82 [81, 84, 66] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 28 3 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 89] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 128 [127, 124, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(prev h 10 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 54 [62, 22, 118] (by decide)),(pinD h 35 0 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 16, 96] (by decide)),(prev h 21 6 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩,⟨⟨(up h 75 [91, 107, 11] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [27, 28, 31, 32] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0xb65652c8)) (leaf 0x3403805089e13826048020)) (.fork (.fork (leaf 0xba15429815) (leaf 0x10d613266)) (leaf 0x10f1dd))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x12789e)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x142854)) (leaf 0x1fa3d4768dd)))) (.fork (.fork (.fork (.fork (leaf 0x1321641c819) (leaf 0xcf597242)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x125643274)) (leaf 0x1e23bc7386f))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xf85e925a)) (leaf 0x1d63346584b)) (.fork (.fork (leaf 0x16a2744a885) (leaf 0x1706d929e)) (leaf 0x720d40c815))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x11e80c)) (leaf 0x1161a5)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x118e2a26c)) (leaf 0x1da3ac718ab))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0xeddd4254)) (leaf 0x1822fc50841)) (.fork (.fork (leaf 0x1922a44c889) (leaf 0x148860)) (leaf 0x60040)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xd8daa352)) (leaf 0x1e22c454891)) (.fork (.fork (leaf 0x108177) (leaf 0x13065927a)) (leaf 0x1f23dc5b877))) (.fork (.fork (.fork (leaf 0x18e13c24847) (leaf 0x102dfe260)) (leaf 0x1ae34c63897)) (.fork (.fork (leaf 0x1b62744d81b) (leaf 0x2bf)) (leaf 0x13225444885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(prev h 1 6 (by decide))⟩,(low h 80 [79, 78, 76, 72, 112, 16] (by decide))⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 26 5 (by decide))⟩,(bitC h 45 1 1 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 126 [122, 118, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [28, 44, 76] (by decide)),(inc h 8 7 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 33 4 (by decide))⟩,(up h 119 [120, 115, 55] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 20 5 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩,⟨⟨(up h 74 [78, 66, 90] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [10, 12, 26, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(pinD h 5 0 (by decide))⟩,(bitC h 17 1 4 (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 29 7 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(inc h 17 5 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩,⟨⟨(up h 68 [76, 84, 100] (by decide)),(pinD h 47 0 (by decide))⟩,(filled h 31 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(prev h 11 5 (by decide))⟩,(up h 88 [84, 72, 120] (by decide))⟩,⟨⟨(bitC h 58 0 3 (by decide)),(inc h 36 5 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 99] (by decide)),(inc h 23 5 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩,⟨⟨(up h 77 [78, 109, 13] (by decide)),(start h 7 (by decide))⟩,(cycle h [66, 68, 74, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1622b4548a5)) (leaf 0x1422744d81d)) (.fork (.fork (leaf 0x28c3183305609c11c21006) (leaf 0x105603262)) (leaf 0x1f236464899))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x12589a)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x13e84c)) (leaf 0x2023e47a8e9)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xc3d8023c)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x11b62f26e)) (leaf 0x1d638c658ab))) (.fork (.fork (.fork (leaf 0xf21041c819) (leaf 0xf05d9256)) (leaf 0x400608be1702c050040)) (.fork (.fork (leaf 0x15a23445885) (leaf 0x157ea854e)) (leaf 0x73))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0xb8569236)) (leaf 0x1c62cc528a3)) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x1348b8)) (leaf 0x1d639c71863))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xe45c124e)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x1021fc3c861) (leaf 0x1438d6)) (leaf 0x1fe3dc6f8bf)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xd1d9c244)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0xee19c31847) (leaf 0x128649276)) (leaf 0x1e23bc768b1))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0x12e82c)) (leaf 0x3b06e0cd1943104604c)) (.fork (.fork (leaf 0x10e195) (leaf 0x1776e72a2)) (leaf 0x14226410819))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩,(up h 78 [77, 80, 14] (by decide))⟩,⟨⟨(low h 35 [33, 39, 43, 51, 3, 99] (by decide)),(inc h 24 3 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 124 [122, 128, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 5 5 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(inc h 30 5 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩⟩,⟨⟨⟨(up h 28 [32, 12, 60] (by decide)),(inc h 18 3 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 70 [69, 66, 86] (by decide)),(prev h 47 7 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(inc h 2 3 (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(inc h 14 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 64 [63, 60, 48] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 127 [123, 111, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(inc h 9 5 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(inc h 34 3 (by decide))⟩,(up h 120 [119, 118, 88] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(bitC h 9 1 0 (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [12, 16, 76, 80] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0xb2d5e2ba)) (leaf 0x1be2844f88f)) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x10a60d418)) (leaf 0x1fa3746d8cd))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0xdedb636a)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x140850)) (leaf 0x1f63ac6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0xcad8e240)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xc217c2e859) (leaf 0x12163b272)) (leaf 0x1fa3b4728ad))) (.fork (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xf4de23c2)) (leaf 0x1b234464889)) (.fork (.fork (leaf 0x1a625c4a893) (leaf 0x14d8ea)) (leaf 0x11e21c07807))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc07807) (leaf 0xbdd742e6)) (leaf 0x15a2a452825)) (.fork (.fork (leaf 0x1b216424819) (leaf 0x114e2226a)) (leaf 0x1f23c4748e5))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0xe9dcc252)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0x18e23c44887) (leaf 0x14fe9828c)) (leaf 0x2023e4788c1)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0xd5da4346)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x12ce524a2)) (leaf 0x1f23d4728b5))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0xfe5f525e)) (leaf 0x1aa34c49853)) (.fork (.fork (leaf 0x1b22644a819) (leaf 0x18c7112ae)) (leaf 0xfa1b42e84d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(prev h 0 6 (by decide))⟩,(up h 79 [80, 71, 111] (by decide))⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(prev h 25 6 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(prev h 13 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 125 [117, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(inc h 7 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 48 [47, 46, 44] (by decide)),(inc h 32 3 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 62] (by decide)),(prev h 19 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨⟨(up h 73 [74, 75, 105] (by decide)),(pinD h 52 1 (by decide))⟩,(cycle h [3, 7, 67, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 23, 71] (by decide)),(prev h 3 7 (by decide))⟩,(up h 82 [84, 86, 18] (by decide))⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(inc h 28 6 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(inc h 16 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 67 [68, 71, 99] (by decide)),(inc h 45 5 (by decide))⟩,(up h 128 [124, 120, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(prev h 10 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(prev h 35 5 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 22 3 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩,⟨⟨(up h 76 [74, 108, 12] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [38, 46, 54, 62] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2042082102202402803003) (leaf 0x2023fc788ef)) (leaf 0x1ba2744a88d)) (.fork (.fork (leaf 0x2943283505a09c12c2100a) (leaf 0x108609264)) (leaf 0x1ba36c6989b))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xdcdb224a)) (leaf 0x10f1b3)) (.fork (.fork (leaf 0x1fa2043e87b) (leaf 0x134e6227c)) (leaf 0x1fe3f47d87b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0xc758730c)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x11e635270)) (leaf 0x1fa3c4768e5))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x12c828)) (leaf 0x19a31442845)) (.fork (.fork (leaf 0x13a2344280d) (leaf 0x14b8e6)) (leaf 0x3906a0cc19021022))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0xbad6e238)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1358ba)) (leaf 0x1de39c718c7))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xe75c7250)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0x14a25446885) (leaf 0x149e8c288)) (leaf 0x2023fc7e8f1)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xd3da0246)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x12a64d276)) (leaf 0x3c4770ec1d034058070))) (.fork (.fork (.fork (leaf 0x1821041f821) (leaf 0xfbdf03de)) (leaf 0x1e2344678c9)) (.fork (.fork (leaf 0x16e27c4b817) (leaf 0x15587a)) (leaf 0x720dc1a833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 1 [3, 5, 9, 17, 33, 65] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩,(up h 78 [74, 70, 110] (by decide))⟩,⟨⟨(low h 37 [39, 33, 45, 53, 5, 101] (by decide)),(inc h 25 2 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 12 6 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩,⟨⟨(up h 62 [61, 64, 126] (by decide)),(inc h 37 7 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(prev h 6 5 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(inc h 31 4 (by decide))⟩,(up h 118 [120, 114, 126] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨⟨(up h 70 [66, 78, 6] (by decide)),(pinD h 50 1 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(inc h 3 1 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(up h 66 [70, 74, 82] (by decide)),(inc h 43 7 (by decide))⟩,(up h 128 [127, 126, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 10 2 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 34 7 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 96] (by decide)),(prev h 21 5 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩,⟨⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [25, 26, 27, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0xb55632c4)) (leaf 0x1822844c821)) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x10ce12266)) (leaf 0x1fa3744e85d))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0xe0dba372)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xfe1ec2f83f) (leaf 0x13ee764ea)) (leaf 0x1fa3ec7a87d)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c815) (leaf 0xce595242)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x124e42274)) (leaf 0x1fe3c4778e7))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xf7de825a)) (leaf 0x1d636c668cb)) (.fork (.fork (leaf 0x16a2644a885) (leaf 0x14f8ee)) (leaf 0x3a06c0a813))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0xc0d7a2f2)) (leaf 0x15a29442825)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x117e2826c)) (leaf 0x1de3b4758e3))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xecdd23a2)) (leaf 0x1822fc588a1)) (.fork (.fork (leaf 0x15226448889) (leaf 0x1546a128e)) (leaf 0x5b036)))) (.fork (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0xd85a9350)) (leaf 0x1e2304588a9)) (.fork (.fork (leaf 0x2ec3d83c0770e41982b036) (leaf 0x12fe5827a)) (leaf 0x1f23dc738b7))) (.fork (.fork (.fork (leaf 0x18a13422805) (leaf 0x101dfc260)) (leaf 0x1b235c69897)) (.fork (.fork (leaf 0x1b62ec4e89b) (leaf 0x2bb)) (leaf 0x1d638c35863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(prev h 1 4 (by decide))⟩,(up h 80 [76, 96, 16] (by decide))⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(inc h 26 4 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(prev h 13 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 63 [61, 47, 31] (by decide)),(prev h 40 6 (by decide))⟩,(up h 126 [125, 122, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 28, 44] (by decide)),(inc h 8 5 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 33 3 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 20 4 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩,⟨⟨(up h 74 [76, 66, 90] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [9, 10, 13, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(prev h 4 6 (by decide))⟩,(up h 82 [86, 66, 18] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 29 5 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(prev h 17 3 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩,⟨⟨(up h 68 [72, 76, 84] (by decide)),(inc h 46 7 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(prev h 11 4 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨⟨(low h 59 [60, 57, 51, 43, 27, 123] (by decide)),(inc h 36 4 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 23 3 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩,⟨⟨(up h 77 [78, 93, 109] (by decide)),(start h 5 (by decide))⟩,(cycle h [49, 53, 113, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x2023fc608bf)) (leaf 0x1422744a81d)) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x106e06262)) (leaf 0x1111d9))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xdbdb024a)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0x1f61f43d83b) (leaf 0x133e6027c)) (leaf 0x4007c8f61d03605c078)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0xc4d82302)) (leaf 0x1ce2a453827)) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x1388c0)) (leaf 0x1fa3b4758cd))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0xf15db256)) (leaf 0x400608be1782e0580a0)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x14a8e4)) (leaf 0x2702e03c04005006))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a04406805) (leaf 0xb9d6c2d6)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x110e1a268)) (leaf 0x1ea3b4728e3))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xe5dc4250)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x14621c42883) (leaf 0x144858)) (leaf 0x4007f8fa1dc3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xd2d9e244)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x12964b276)) (leaf 0x1e23a4688b1))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0xfadee3da)) (leaf 0x1de3446788f)) (.fork (.fork (leaf 0x16e2644b887) (leaf 0x1538f6)) (leaf 0x1c628c31823))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩,(up h 78 [80, 74, 14] (by decide))⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(inc h 24 6 (by decide))⟩,(bitC h 43 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 12 4 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 61 [62, 29, 125] (by decide)),(inc h 37 5 (by decide))⟩,(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(prev h 5 7 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(inc h 18 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 49 1 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 22] (by decide)),(prev h 2 6 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 27 5 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 15 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 65 [66, 67, 81] (by decide)),(pinD h 43 0 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(inc h 9 7 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 34 5 (by decide))⟩,(up h 120 [116, 104, 88] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(prev h 21 3 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩,⟨⟨(up h 75 [76, 67, 91] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [17, 49, 81, 113] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0xb3d60234)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1338b6)) (leaf 0x1fa3746a89d))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0xdfdb836e)) (leaf 0x1ee2fc5b897)) (.fork (.fork (leaf 0x1021fc3d86f) (leaf 0x13b66f280)) (leaf 0x110a1f)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x121892)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0x12363f272)) (leaf 0x1fe3c4778eb))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0x12d8aa)) (leaf 0x3a06c0c918c31044048)) (.fork (.fork (leaf 0x1a62cc4d893) (leaf 0x14e8ec)) (leaf 0x12223c0880f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0xbed7623a)) (leaf 0x1ca2a452885)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x1368bc)) (leaf 0x1f23c4748a9))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x12a824)) (leaf 0x1fe2fc5b83f)) (.fork (.fork (leaf 0x15226444885) (leaf 0x1478de)) (leaf 0x4e01c)))) (.fork (.fork (.fork (.fork (leaf 0x14218410819) (leaf 0xd75a7248)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x12de544a6)) (leaf 0x1fe3e47b8d7))) (.fork (.fork (.fork (leaf 0xca12422805) (leaf 0x1005f925e)) (leaf 0x1ea3646a8d3)) (.fork (.fork (leaf 0x1762744d893) (leaf 0x2b3)) (leaf 0x1021f43085d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(inc h 1 1 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(prev h 13 5 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨⟨(up h 63 [64, 61, 55] (by decide)),(inc h 39 6 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(inc h 32 7 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 73 [77, 89, 105] (by decide)),(pinD h 53 1 (by decide))⟩,(cycle h [7, 8, 71, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(inc h 4 2 (by decide))⟩,(up h 82 [84, 66, 114] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨⟨(up h 68 [66, 76, 84] (by decide)),(pinD h 46 1 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 48, 80] (by decide)),(inc h 11 2 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(prev h 35 7 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 50, 2] (by decide)),(inc h 22 7 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩,⟨⟨(up h 77 [78, 73, 93] (by decide)),(start h 1 (by decide))⟩,(cycle h [46, 48, 62, 64] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10b103) (leaf 0xb0d5a2b2)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x10960b414)) (leaf 0x1f636c698cb))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x12681c)) (leaf 0x1ea2d4598a5)) (.fork (.fork (leaf 0x1fa1f43683d) (leaf 0x136e6627e)) (leaf 0x1fa3ec5d87b)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x120890)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x11fe38270)) (leaf 0x1fa3c4768ad))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xf3de03be)) (leaf 0x1ce32463847)) (.fork (.fork (leaf 0x15a2744680d) (leaf 0x14c8e8)) (leaf 0x11221404805))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0xbc571238)) (leaf 0x15a29451885)) (.fork (.fork (leaf 0xc216424819) (leaf 0x113e2026a)) (leaf 0x1f23c4748e7))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x129822)) (leaf 0x1822fc5b83f)) (.fork (.fork (leaf 0x2904a08c11021441004) (leaf 0x14ce9228a)) (leaf 0x2023fc788c1)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0xd4da2342)) (leaf 0x1622bc5388f)) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x12be50278)) (leaf 0x1fa3e47a8e5))) (.fork (.fork (.fork (leaf 0x1821041c821) (leaf 0xfcdf23e2)) (leaf 0x1e234464851)) (.fork (.fork (leaf 0x1b22844c897) (leaf 0x1568fc)) (leaf 0x19231c24847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(bitC h 0 0 5 (by decide)),(prev h 0 2 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(prev h 25 4 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨⟨(up h 62 [54, 30, 126] (by decide)),(inc h 38 4 (by decide))⟩,(up h 125 [126, 93, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(inc h 31 7 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 19 3 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩,⟨⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 51 1 (by decide))⟩,(cycle h [2, 4, 66, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 3 4 (by decide))⟩,(up h 82 [81, 86, 66] (by decide))⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(inc h 28 4 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 44 6 (by decide))⟩,(up h 128 [127, 120, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(prev h 10 4 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(inc h 35 3 (by decide))⟩,(up h 122 [124, 126, 114] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 16, 96] (by decide)),(prev h 21 7 (by decide))⟩,(up h 104 [100, 120, 40] (by decide))⟩,⟨⟨(up h 76 [75, 80, 108] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [35, 36, 99, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x11b806)) (leaf 0x1121a1)) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x10de14266)) (leaf 0x1fe37c6b85f))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xe25bd24e)) (leaf 0x17e2ec5989b)) (.fork (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x141e7c284)) (leaf 0x4007e8fa1d83705e07c)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x122894)) (leaf 0x15a2ac4582b)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x126645274)) (leaf 0x1fe3c4778af))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xf8dea25a)) (leaf 0x1b632c4584b)) (.fork (.fork (leaf 0x1aa2d44e895) (leaf 0x150870)) (leaf 0x13a2540e815))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0xc1d7c23c)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xfa1842e855) (leaf 0x1378be)) (leaf 0x1de3ac718cb))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0xeedd63aa)) (leaf 0x202304588a1)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x156ea6290)) (leaf 0xc3)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0xd95ab354)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1f22043c839) (leaf 0x130e5a27a)) (leaf 0x2023e47b8f5))) (.fork (.fork (.fork (leaf 0x18e15c24847) (leaf 0x103e00260)) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x19a31446885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(pinD h 2 0 (by decide))⟩,(bitC h 15 1 2 (by decide))⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 26 6 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 14 3 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 41 5 (by decide))⟩,(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 85 [86, 69, 21] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 33 6 (by decide))⟩,(up h 119 [120, 127, 87] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 20 6 (by decide))⟩,(up h 101 [109, 69, 37] (by decide))⟩,⟨⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 55 0 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 5 1 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(prev h 17 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(inc h 47 5 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(prev h 11 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 60 [64, 28, 124] (by decide)),(inc h 36 6 (by decide))⟩,(up h 124 [123, 122, 128] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 99] (by decide)),(inc h 23 7 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x22fc6a9c08f0ede0ef404a876c9aa3238c47c88fb1a72237269bcd371a6222d269bcd37180e229269bcd331a6e2252699cd4f1a66220a6a7c87b10fa35266a4876f072e0e7c3b6805b0ee5352602b805f0eda0e6c3b94d419a8a35044b64d4592be344c4b04d419a8234fc69d895b129235346a288fd11ca239c46988c7015e22f26a2cd0b1a8234cc69b8c071a7634c44ad8d4d12ba25146a58931122e351444188951a92229445a88c89a9b252c4a487c711d9352e4a58949123e1f344904d499a6634dc6038d311296252448b8919120a241c47c88e31a8a220c44a88a5116a231445e88bf019a10043b74d45920e24144a5894910f621f406784030edd35066858d41128d342e49c8d0b127535066a08d3b1a7e24d449b891f1242351446388e71802245c6a3c9050f96241a600cc0111f93516490891f117a1efc45f4d3f9a7634fc4664d3b9a7634c445b4d3b9a76301c4534d3b9a6e34ec44b4d419a66350269bcd331a6e2212699cd331a6a21c2699cd331a8634bc42d885d10a62154422883110561e7c4164d419a8234dc69d8d3f1a62301c48e8c0111fa246c4838905110a225c45388b7119a239c46388c9117a22fc45a88a5112a220c43d887d01a210243b74c019a7e34cc69a8d371a76301c6988d39180234f4465885b11ca21c447f888511c2225c46388a7116d34fe69f8d31117134fe69f8c07115134fe69d8d3f113134ee69b8d3b111134de69b8d3510e534de6998d3710c134ce6a18d33108d350e41f8d05108134f669e88ec9a8335046988c071a7e34ec69a8d371202240c4768d3911ca300446588b911522264444887310be34f642987a910a9300647688bd0f7a22fa69cc8ed11a61f0c46a4d419a8234ec69f8d31180e34d469988e911d6234c46a8d3910e6222444c88a91172232c46688bd116e229c44b888510e23004423885b0162214a600c83f1802210269ccd371a66217c4308855108e31944204d419a8234c46038d3f1a7634d469b8d331a5e233c46888bd117222a444c8887111221ec439885f10c2214c4248023105620c269dcd351a7621d269ac8691a0e21aa6a0cd311a8222ea698c8ad1a2222ba6a0cc071a8222aa603c89d1a12227a6a0cd3f1a82226a69fcd3f1a76222c446887b10ea21a4603886a9a83350469f888e9a83350469888789a83350469a88669a83350469c88509a83350469e883c9a832fec5fc88289a7f34c469d88769a6334d469888649a6b34e469a884e9a7334f469c883a9a7b2fe45fb88269a7734c469b88629a6334d4698884c9a6b34e469a88389a732fdc5fa88249a6f34c4699884a9a6334d469888369a6b2fd45f988229a6734c469788349a632fcc5f888209a5f2fc45f7881e9a5b2f1c3c38bc49a4334845574d2b9a422ab2694cd211555349e6908aa89a4b34845534d23954a34863be8aa29a3f00243fb800a9a3b00243fa800a9a3700243f9800a9a3300143f680069a2f00143f580069a2b00143f480069a2700243e7800a9a2300143dc80069a1f00043da80029a1b00043d980029a1700043d880029a1300043d780029a0f00043d580029a0b00043d380029a071e243bf87989a031e1c3be879699ff1dfc3c4879499fb1df43c3879299f71a1c0054cf98d0a002a67bc683001533d6340800a99e719fc0054cf18cfa002a677c67b001533b633c800a99d719dc0054ce98cb6002a673c6590015339632b800a99c719540054ce18ca6002a66fc65100153376327800a99b719340054cd98016192c0044cd7801619240044cd58016191c0044cd3801619140044cd18016190c0044ccf8c46001a666c621000d332e30f8006999318740034cc78c36001a662c619000d330e30b8006998317f40034cbf8bf6001a65ec5f9000d32ee2fb8006997317d40034cb78be6001a65ac5f1000d32ce2f780069963001c2f68004995f001c2f58004995b001c2f480049957001c2f380049953001c2f28004994f174c0014ca58ba2000a651c5cf000532862e68002993f13940014c9d89c6000a64dc4e10005326626f8002992f13740014c9588a6002a649c45100153246227800a991f11340054c8d8896002a645c44900153226223800a990f11140054c858886002a641c42900053206213800298ff10940014c7d875e001a63dc3ad000d31e61d5800698ef0ea40034c75874e001a639c3a5000531c61d1800298df0e840014c6d870a000a635c369000531a61b3800298cf0d940014c6586c6000a631c36100053186163800898bf0b140044c5d8586002262dc2c10011316615f800898af0af40044c5585760022629c0090572002a628c2710009313e1378004989b09b40024c4b84d60012624c2690009311e1268004988b092c0024c4384920012620c247000930fe1228004987b090c0024c3b8482001261cc23f000930de11d8004986b08e40024c33800a08dc0034c31800a08d40034c2f800a08cc0034c2d800a08c40034c2b800a08bc0034c29844e0002613c0df0001309603e8004984701ec0024c2180f2001260fc0770009307603a8004983701cc0024c1980e2001260bc06f000930560368004982700040348002982300040338002981f00040328002981b00040318002981700040308002981301240004c07808e0002602c0450001300e0198000980300c40004bff805e) (q (ReplayFast.packedGroup 6 0x3a7a787c25104ae3bca786c7550f1937f60a48dfd0ef53c2e39f878a9e1317243c14f078e9e1e32770ce9f012e1db2774cee91dc13c163c5827506413c0e3b8846306e61282780c78304461e941124eff8ee61e8c09e4efd8aae15743bc814b0eed3bee148829519f93be629c87769cb70d0c72d4ef78ee20dec33a84a09deb039477280d69de702fc0618cfc9de31ddc2a885389ddf1de40cc8c2303393bb6192878a9dd7052c0ac85269dd307342ac87789dcf10bc74f8ee5850e1e12771c1c9039e1dec770c55f0eed3b7e02e80d29dbb03247178cfc980b1e0c1108c0504493b6e36d880b0da53b6674986d30daa197c76bc68d1a053b5611087829da71b6440986d49da3042c6804ecf885e1dbc3c28ecd80a60a1c0694ecb8102024c67e4ec99d920c443c64ec98e2e1c943c5830f0ef13b1e15a87849d8b07bc0fa87810f0619cc71f4ec39d861e746b14ec38eda305461080269d83036c3b74c4b8eda3054610803d1ac530de61b8c4b182a33f275fce931d0a372275dc785052a300475d8ebd8bba1e0a75dc7850456300275cc4610ee13ade23084d09d6b13fc2828eb383361de2758c4f70ee13abe3c181f304413ab66a480551d5739e43c14ea9850e1e12753c77101f203ec3b6836f09413a960da828706413a8e3c182291d4307a41104e9f81a61dba74ec08d00fe33f274dc77709fe15ac29c4e9984161e0274bc76f0842200c2114e9585ae0c92749c6b70d5e340a748c3ed07e61e426f4c47f1bd13a3e3b9839d1d1b1ab42684e8b89e61612744cd530122149a743c78b068a068418383290fce0c9a742c6bb0d6a340a741c78b04ea0c141a18e4f1d031f541934e7f88da1dc273ec7770ef213fc6f584b90a9539ee0e481c11c7613fc3bc4e798ee61a8c27984d09bd71ddc6f585389cef0eec23485269ceb182413387809ce71db43d28e6e9ce30cac3c54e6f80521db2736c6e30f1539967328b489cc7398c5cc4e6b9cca2d2a734ce651699399e7318b9a9ccb2d1468b8b469cc72e5468e8b969cc31e2c18681a1064d397e71c8cff0a06149a6fcc4b91bf139763c58275064e313415a4e5b852209d415a4e59838a1ddc0e281c103921de427f85369c17382c5ae4e579c162d7a72ace0b16c1394e5b6829f16dd394613f823c9c9f1e2c13a8343060a0caa726c76f1c7233fc1f7841c9c9707040f24e498ef60d0c3c684f70aba161a723cddb085e02f2628cc5119f939163bd876b06861e3427b8e438aae162a720c3430f1938fe2ec869d1c7b13dc3684e3b8a921de271cc3b3077e33fa71bc6370c6a1e2c14687829c6b3454173823c9c671dcc26884d919de37e2718c20f0f0138be1fc80cb0ef138b63bd842f0b0938ae68b82f3052a093a714c6e30dd6389e190878a9c4b1d8c3ae876b0f161e34711c307064938862a8858a9c3f097c3c04e1d8dca0bb43c54e1b84b6095467e4e198ef61d7461ec55d0b1530e63c68c39187a0cfa70bc3270f15385630486070179384e37186eb1c230c8c3c54e0f891a04143bb4e0d822a0b3c09d4e0b96b234645ad4e098ee20dbc703c45b0951371e2628dc69c0b127423584591c071b4c3688ce319d6340a700c76d012203e40124dff8c5218b467f4dfd89f21dc26fdc7510f1937e62588d029ac313fc3bc81c11ac137de6a983b7076a034c029876c998f1e343a68cc70ea537d630185ff19fd37ce01e83750ed9312660082af1886312467e4df1856a1f946004c7598ea33fa6f7c501191a14e26f6c7770c0a180467f8503079a14da6f5cdbf1bd3122c6814de78cca19ac6814de5837e07346b24de3896612f46814de18df61bcc3bb82f50f19377e18383269bbb0dec2504ddb81de1e126ecc28705061dbc1ce87829baf11cc22e8d029bab1b8c3c54dd388ca115c6814dd18ee603fc09c4dcf86121c943c64dcd821e04546804dcb80ba1e0a6e4c3410f19371e26481111a06371668e8d009b8709641298cfc9b830cfc3c64dbf8eee11fc28085389b7b0b6c35287729b771dec07285849b73039c0748db78b0a1dea6dac7670ef6039c3c24db384221e026d8c6eb05da1dd26d7cbed17f9343e6878b249b5b343c5914dab9a1e2c826d4cd0f163d343668689ee9b4f34344f64da59a1a27aa6d1cd0d13d1368668689e69b3f34344f24d419a8225fa6a2cd4512d536766a289689b3735144b34d999a8a25926cbcd4512c5342e68589449b2b342c4a14d939a1625026c8cd0b127d363e685893c9a7f34fc4994d8d9a7e24c269dcd3b1229362e69d89129a6f34dc46f4d899a6e23726aacd551185361e6aa88c09a6334c44594d859a6222c2603cc071145360e60388a09a6734cc4494d4f9a9e22026c0cd4f10fd34d669a886e9aff34d44364d439a8621126becd43108534be69788329af734bc4184d7997de20726bbc7890e5535d63c487289ae71e242894d718f1214426b7c78705ed35b63be82169ad71df41034d698efa00626b3c77d002d35962c5877a9ac700b43b64d618ef20c1c087815b0339357e23e84871a0535761578c390565356e241848f1a05356638a873e9aaf05dc3ba4d0f9636343c58e4d0d93c234344f14c0185621e1269fcd3b123234fc6004d51815602b43bb8cfd07b6345467f4d3b9a6e34ec6a84d3f9a7634fc4734d379aaa34dc4624d3b9a6e34ec4644d55917a) (ReplayFast.packedGroup 6 0x42ae0b98776a1530cec3c650a78a9a1de2852c5890ef5428e26b8772a143134c3b9509f89aa1dca84ec58d0ef5426e2c3877aa13315143bc50978a8e1de284ac13b0ee5424e1068780a12310843b7508f804e1db2846c5330eed422e2a58778a11314ec3bb50878a721dda842c5350eed420e20e876ea1033464312507f9a2611526a8c0a11aa141f668e865ca0f716bc3c05079867a1e3283bc3390f1935be6f08d6ea0eb172c3c150738b661e02838c16d0ee93426684806aa0df04fc3b9506d82861dca835c1390ee541a62538770a0cf0ca43c5506589461dc2831c4a90ee141862508770a0bf12943b8505d89b21dca82dc41f0edd416620d876ea0af0d7c3b6505586ba1db26aecd5d0f09414e06a876ea0a3035c3b7504f81b21dba826c2af0f09412e68a823ca09308943c15047856e1e12822c02b0ed9410e012876ca08316c43c0503f8b5a1e0281ec5ab0f0140d667a90349b8f04646e3503b829e143c3bb4c9d993a1ae43c84dcf9d92373c3bc5039813e02a467e50378d7a1afc3c8503599ce3efa819c7711bd2129a818cd1d059140be25c869309b5350e6a188589f433e844fa502d9f4227da815cfa113f140a65238a4aa04f291c5265025948e2922811ca6f14e540865378a74a03f29bc5384f9f9f3e2a0a80ecf9f1509406e7cf8a809f3b3e7459f4f9b9f362d9a7cccf9917213e5e7cb8ba09f2b3e545d450199f4227ea80bcfa113f940565238a4ea027291c5285011948e294a807ca6f14ed40365378a78a01729bc53d50099f3e2a1a803cf9f151140167ce8b40a0073e745a150019f362da27ffcf9b16d53ff67cc8b929ff73e5c5d14ff99f2a2eaa7fbcfa113fd3fd67cf8a8a9f233e445ed4d459a8a25f27accf5917953e3e7c78bd09a8335044ca4ff38ece3d1a6eecddd0ee13fc626084b51a05381e01d80431c0e1db27f7c2dd05be34027f6c7730d421a746e5813a9fd71dcc350869d1b9604e27f4c351069e1e427f3c77300ba0b5c09c4fe59de6066a7f1c76f04f6030c06b4fe18d3e13cc3684fdf88d211843b6877300a637427eec4690ed93f6e13187849fb3060437187749faf1dc42518c85094138f63378e3c9e6337f479886d09fab1dc43378fd389ee12827e8c7731a9a13546438fb69dc31dbc6a483991dc13f3e1bb836b0f213f36378878c9f9737a4681845b09493f2627786d09f8f339c6814fc581ee3e227e1cc3f19f93f0625084a90cca3efe6468d029f7b1e1407582ae9f7711a4230846d0eda1dcc029813a9f730fdc71d4fb799ea340a7dac78d060e1de27d9c0551d453ec63b98463072635327d7c4ff0a4d3eb61f783f719fd3eae3c180591d453ea623584591d253e9e07c876c9f4b0d6c3b64fa39a920e4c1ce8ea30ed936360e3856f0eed34fe37187749af70acc3c24d2f8a4e1dd26a6c4d10ee5342e3b984b109ad34d60638cfc9a9f052c0aa87770de2352e6f485389a7b34f447a4d419a8235166a28d4b1a6e35546988c071a66353c69a8d4310b2214c68589571292362405988d29a97352c69d8d0b12ae353447a4d4b9a1625646ca89571a9624b269ecd3d1a72362447b4d3d9a7a350c42c8d351a9e34cc6038d311aaa34e446c4d439a8634bc6bc881b103235ec415879b1059342e6858d3f1b16241c4828d8d123e1f2c4904fa18ee23e843b989f309e227c27d0c9f11bfa27ca7cfcf9f0ef23e843bd8a7f038629f27cfcf9f0f1a29fc2b68a7c9f4329fc7748a7c9f3f29fc7718a7c9f3b2cec68a8b3c9f371e147cd876f16ca0a245b14f9b96ca38dc5b14f99971a346c5c74f97973e19c45ce4f95974a347c5d34f919f221de47ca878b17b2373c5eb4f9597ae2f647c88f938e3e1de27c8cbd91d922f5a7accbc91eb21b943c54f8f979a37845e74f8d8ee219d47814f8b850e0a247854f8982a205b2635c3b119fd31b66368c6b0f213d4602e8f509f0f0dcc23484a09c3b38740b64c358ede035406987b7055e0acc6ae8c35189e33f27c2c1571c353e0e6f086f11b813e063b884ed1ded3dfe558859315653df65618ac50b4216643c84f7b88c212827bcc0f902753dde3c08cff1bea1c3c65e85ac9eeb02040498efa98831ddc6218c4102e53dce3bd80f103c93dc629b87769edf0dcc3b64f699ed21dca7b6c46109a213b42788f6b83ca1dea7b4c4ed1d6d3d6e3bc85511eb53d9e68c8cfe9ecb14140ac87769ec711842934f618a4e1dd27afcbe517cd3d766778cf51d7a1b5436d88090ee13d6e27f8e3a9eb336c45e44f578f1618c47854f5589fe3bc27a9c19d0ef13d4616b813c9e9f08043c74ebd84563af27a6c6d510121b6a7a5c2d31a013d2604380d7184605b27a3c66f0db13cce799878c9e8b176436d4f43930212344c14f4189121e4277fc7731dfe050279fc6710db13cf63d080d49e771e0c2e488110b8d3ce613b828119f93cde1ac876c9e6b07040df81c30f1a1ddc799c6f11e513cc633787709e5f19bc3b84f2d8cde1dc26d9c20d0f3a36ca795cd351a9d3c463b780531e213ca63a9878c9e4f2ac42cb8ab29e4b2b0c56281fb04061e3a791cf17052e094415b4f218ede095c7878cfd010e035a78fcf1b04ea09fc77d8cfd1e3b09446004f1b85660abc12b8efa9e2f3c5c36a4f198ede3a7c06a809b1de53c5e1168ed30f013c561e683d119fd3c4e02a8f11812e))) (q (ReplayFast.packedGroup 6 0xa843c7510595e616e4578510195aa2b44862910099873bec7634ccd8f060f3c78a8791199a330c881c5d51e113f9e3b7805d1fce43dc84a510195d22b9457f8afb1b3e40b45978b2d218e36045c08d309b971e146e5876e9f6b15442ae8fb4a1ff197c36c8ce30e1d43f6749878c9b973af42ec8dcb186941d675e8f17045233cc83a50fb86060c2c87cc78d0aae1de287bc1210326414a87ac4cf20d543ce2b085531f6943c627f908aa1df0c1c3c68e931e5143b62ec903ca1d71ddc844908d09fe1bc47da50e9810a026467e50e78f0a3bec6e18ec6a1cb0e443c850e395be2be27cbcadf15e9366655b8ac69a472adc5665009a012348a80dd01b1a45409e50c9026a04b28648125001a002281a7d0cfa1140d398e73189b29c1726744d94e699cc626e27fbc99d1371360e4ba89869b2f25d44c64f959f2a365a6c7cd8f1b2d406680c8d831fee40268048e6b9cd639a47059001a0023ffe7ff8e639cc6399e7338d991f2a3e5a77ac42f1de93e5669e8f949a6705d43bd4d439a8634ca6c4cd431b1134de6a18d36a193350c86450199a8640626c1cd431b053fde6a18ff6a013350c8044e6b9a8639aa734cd431cd1382e6a18e0aa003350c8004fff9a863ffa731cd431cc5399e6a18e669b33350c6cc4f979a863e5a7cacd431f293cae6a18f2a9ff3350c7fc4d3d9a8634f2870c5750e65437e2ba8614a1bb190430950db8d8a0e0a86cc6fd0c1d435e37e8518a1ab1cbc31d50d38e5e145a868c72f0791433e0e88208a19b0b9400e50cb85f2006a69dc72d0a2934de69b8d3aa19334dc4874d899b124322795cf2b12153fe67fc890a9a6734cc48550c99a66244269ecd331a793e467c88be09f1f2eec7c74d85977a36126bfcbbb1b093ff67fe8bb29a6334c45d95003a00635fa863d00316ed361e6c38b769a1f2c146874d55960a3552862cb031aa9430e56c8aeca1832b5c576500b95b22bba690cd211581405e80b8ac0a0234044805501fa022407a803d007203d42fe5088a289ff728445154d0d938634326cac9c51a19395e4e28e569a8335044d54d8b9b16365269dcd3b1ff53cae79588f09a6734cc4784ff99a663fe27c9cbe317cd35f64158d7c9af320b46be4d2d905634b2603c82d1a593e667cc8bb0a00b40146034d7fa00a2de26c0d00516e53e767ce8b70980f3e745ba4d339a66236269bcd331a6d3cae6998f2a9f232f547c84f8f97863e3a6c2cbc11f1d3ff65c38ffc9a632e147fe50039666400a6c3cb312005343e58c8d0e9aab2c5c6874dad962a36b26cfcb131b5936ae5888daaa05b2c3c6d54da9961a36a2815cb0b1b51406680c8ac89b07360c55c50199b062ad2690caa11a41405e54f8d209a572a746954d25953634aa694ca991a51349e54b8d269fef3fdc6924d23952634926c1cd831a453fde6c18a94a01729b4805501f94d6402a806ca6920193e7e533900ca01f2994807501d94c6403a810ca612041408e52f9020a0134024811501b94b6408a6c1cd83203540266c18a5ca0232914808500794864042809ca4120253fd651f9012a02b28f480a4e6594764052813ca39204d40a651b90269cd739ac8145025946640a26c1cd83204939ae51a8d839b06285a734ca1b1b07360c5024e0b9b062822686c9dd1a19395e4ef8d0c9b4f276c6d34e5593b2369a6d2c9d71b493e6e4ea8da49b47274c6d14da193a2368a800d0011b413e864e68da09b07360c7d05001939e360e6c189b09fff26d46c1cd831335398e4cf8d839b062612733c9891b07360c4b94d999b0625da6cec9551b39366e4a98d9a9f2f3e5c6cc4d97929e36626c1cd831b2d3e5e6c189509b2b24bc6ca4ffb925a36526c9c92b1b2536464948d929f2b3e546c84d8f924a36426c1cd831b1d3e564938d839b06242269ecd83121934de69b8d3c9b13362469e4d839b0623ba7fcc8f31b07360c46b4f2b9b06236a6a1cd431e5536be5f48dae9eb32fac6d74d7d903235f2696c81b1af93e3e7c78d2d1eb13ff67fe8ff89f333e647ca4ffd9ffa3fea7cccf991f2d3ff67fe8e669f333e647314ffd97163ff27cccb891f31400e8018ffea00b40148004f9d9f3a3e6a801d0031ca940168028e569f3b3e747055003a0062d5a802d00516a93e767ce8b52a007400c7345005a00a39aa7cecf9d1cc9400e59c9002a00b2cdc8024f9d966a3e72691ca911a45402e8058ff4a01b4034803500fa01e4022810d0212039408e8118f9ea037406c52c901ea04b28c48124d0d9a1a3fda6d3cda7202d36966d290189b47368c8154da19b4240b27d0cfa11396367a6cbc94d1b2d363e4918d8e9a6734cc6aa4d839b06361a699cd331a61360e6c18d849a6734cc6034d839b0622446c088571afd35f66be8d79105d3b267648f92a17b1b946d8878a9c3b38743ba4f6d9eda1dca790c2511e413f067e087709cbf397c3ba4c35986a1e12767c4371d9d3b9e21b8ee69deb3bd43b74f1b9e361e1272ece5d0f0939261a68e489c8b0d347224d6183663582702c49f1c09312662487849dc30e747704feb8d3e3faa7e2cfc50ee93a96752878a9d5b014c7564e779cee1dd285dce210ef5394668a8e509c1b38343b950b99aa60f0a85bcd53078942d66a983c098db326c63650b38b161dea739ce731ac5396e72d8784a163067c3bc50af83321de2856c1970ef1) (q (ReplayFast.packedGroup 6 0x454e0e08778a2a30fec1f88cfea29f00dc3c7514d8ee241a43fe9064a2971db401d81e900b238028a4c77902a2043c7a951478d121a5c6f451459b42282a8a1c229208d3d3e7a79092a28335fc7c8513f9dce35fa6b9c7790eea05546b94cc3956207ac559513d935e045c4d651298f8a3daa889c77b0f161b8c0c087749e8312147a05057890a12247484ef18eee1de487884ff206a3bc2898ccf5098e1b6c2ea87909bfb37f43b94df79bee41d61da876ea0a713242628d029cff39fc07d87749b6736cc3c05139a0c23f5c89c4c51935e3fc44d64f3d83c636da666ca011eca280a873caf315e244942da87909dcf2edc7428bb49e6f1db46a4805d1e6e165c3c14f4f83f23d3a615cebd0da13f9e3b884631d9d3b467078ed09d431e0c02c8ea0a21b428c685910c99d31dc4332870f19d241a2712c907018a2412892caf30b7a2bc2750cea10f05449e89384f3224a1dd471282e90f0a0d2c217876f050e10d421b842d1b9e1dc47f38c2b0af21d7c3b2878d1c4e0c141838dbd0ef23b9c74f8d491a9a427c2338fb308c6119425c84af096e3d2489d903b0eda439c3bb8e3b00aa34546f48ccd21113b9e043809b21cd30ae3b88c2b1dce449c27991250eea3894174842f0ede3ecc231876d1e7a025c0c8913b0ef2060c6284c2b8ee2449c2338ee79fce449c89287751c4a0ba477351278ee63f9e3b38785086e10bc3b782871c4a0d2c892877505d23f9c7a491271d7a3c443b6877106de13dc767866f08b611bc8328c2b0f1a3a4c3694c2b886e1e14217876f050e38941a591250eea0ba47a4912709ee0c148738dc31856026c71a90532276086c6a487770f0637a487685970d1641d27f3c4370f0a10bc3b78287224a1dd4788876d01f63b3a712ce2509e63f9c8988767224a1dd43c2842f0ede0a1c21b877120ae19bc231846508ae119c3b68f3d012e3a7c6a480550f061a8c88987792252374c6d8877122761ddc87f8de907d24192712c77320af36c43c2842f086e44943b38775226203ec7f387710cde415c75e876f050e3c443b6846f08b613dc7128e930da5389621784370f0a1dbc14391250eea44c407d8f490ece3f9c3b8866f20ae3af427b8f110eda0dbc832846f08b6373c3c683071c4a44f404d8cc31fb6380c387513d8ef21dd4838913b20761ddc8458f5d1bd138963c687851d7a1d9c3ba82871f6a1ddc89d809b19863f6c701870ea2771dd43eb90709fcf44c43b391250eea1e14217876f06260d0c1a6878d1fce13cc6b28efd0ee23ece3ba846308ce1db404b90709fcf1e1489891250eea10bc3b78287086e1dcc07d8f110eda3f9c3b84c899912321c845513999be3a4a7f3c77306861e3418a87670ede0a1c27b8e450cde116c23787791d263f9c87b8782a0af1e143b782870eea3c443b690571b623d2289bcc89190a421a87bd0f70db144c689891371b623b9e89287751dce1db421b8785085e1dbc14391390f0613cc7d9913b1a9a35247128c34a2771a7c16c8e269dcf10bc3b78ead012e3b9a7d9c785085e1dbc14383151f6544e67708e789f671e0c7678ef70eda3ecc3c05137886e1e14217876f050e44943ba8f111d9e1db289acebd04521b44899c66d0f0144c689287750f0a10bc3b78287086e1dcc7888ecf0ed9415e3c2876f209a35ec6ae8c35189a33f402e825721da1e0a7d2c76d1f4a1ffc82b4fc3a08e424c6268fc2a25f1bc47b8512d9bd241927a4c7751e921dba895cf150df23dc2894c7730d2612e484f4c51a1761dda87acd4921e9414e89287750f0a10bc3b78287086e3b9c829808701363142893c785209a35ec6268dc299c31c3c37086f919fd31ae1dc8c6aa24713dc3b84fdf9f6a3592712c7671d7a1dcc279911d0da21e0c33682290f0144968928e2509e61dca712d1250afe389418a8fdf0f0a10bc3b78287086e0b6c89151259c4a0c547ef8785085e1dbc1438437224a1dcc6de8767214635346a48ee7186a354c7ae8ebd0daa1b44670866d0cce340c3c08c93045234bc7708782a24b389418a8fdf0f0a10bc3b78287086e0b6c3b391238f0a1dbc3b88ecf1c7a1db475e8053186938963c28e25069610bc3b782871c5137763b886731bb944863458d02a23f2db48848b6e9e1f352402e80531e1d3a361cc8e8c9c4b1e14217876f050e38947144f0f9e6e16443c14e259c4a1de43c28e450ee138963c2842f0ede0a1c71483070f1a1e14217876f050e38947ef834d1e1e13cc6b2911f0eda3ab427987850ee23bdc7ea866f0f020fa4751870f0d461d147f9511f9fbe3b3a88ec3991cf1442631f91089d9f1dc41b78fd49e1f10bc3b787731e1e1db40448ece9e1f3f7c7878770a2372edc3608bb49deb197c6814f0f86de3f5287bc8150da53f7e3b884690eda10bc3b784610ee610dc3c2828700a63f7c61a87671d7a38f416d8e289fbf11843b9876f050e0c547228fdf1f7643dc3bc51138f0a0a1c183878d1d26444c3c28f0f1de944663c28ec70fc235ea88ac343069a44543c651178bb21e0a77acf1720993cf63c2842f0ede0a1c21b8f3d1de944562ab875d1ac9444e3c0866d0bb21b72876c7810c0e1e042c8866d06e243b2888ce430ef1308e6118c1b2155443e37686630e1d443625c8d02a1e31de46e78fb521e1442e0f68cfca21318f467f4cc38f0a1fe466151078536) (ReplayFast.packedGroup 6 0x367c5978afb205a2cb48018af720562cac8028ffd17022e0c5bd8e531f393b76483890523523b743bc4c5198a2487c6e251cfa046408452b9025245a473a91bcb7f1f322ee291ac76d1af2004c603523391a6028446a52319b364812917ca5703122952916c9af097626b2698cb2f200636046985229a4522b12915c60b0702436c3085223a4461e146618e1b2425488e9118784a0bf4194403905ea453167c56152278a0e34ba912c0eb0f09488e1399221852235ea661c78519fa386c13e904ca36746cc661876c9a632e0469851579306455c4c04ccd9402280c666850b0ef1487e4d789ad243b12ec08f8778a4372b142ce8ac2a4333b444c04c999932326c8515217869a1e1288bc2d7222d372e3b78ebd0bb245d43c18dcb186a1dcc6a480550d3e1db42318d4c9e1f014c3b684691e1d48563c2825324270a5460052119df63002907c2851d3d48362a88778a41715442ab877705e21e327a5c2cd1e9546c61c783890bae1e42903c1750306481c3bb52099bfe416a903d0650a621c3a75ecebd0f09376e3bd8d6523ee36dc6ed878504be06e48268c01240e0a1c13f876f2412020c7238041006e05dc8d88776a4133bec3c6855d02ee1dda8d8c55d1f6a15443c68779053a0a6477d8eef021a46c2903c785209a09fc13a90391892307c60d87771f6a15447594d9d84be00ec05e4d0d8bbe4132740c78b1d0239c280cc78b06060b3473851018f1615447da87790352385a8f1c78505223b1a717cebd209946768ce8e2ea3c347848f19100a18f478c8f090c6a00b478c802518fa31e467480c4e6ba31e46747354fffa33a463c7ff4e67a31e46747334d419a8234326cacd411b29395e6a08e569a8746746a14d89a33a3622795d19d1e553fe68ce8ff89a7b467469e4e69a33a463c7344d97a31e365a7cad19d1f2934de69b8d9ca19346748645003a3c6400a7fed1e11ff9360e8c78d829a6347846984f99a3c23e626c3d1e31b0d36068f18d809f3b478c7ce4e63a33a463c7315009a33a463c8045001a33a463c8005205a31e25e2901d18f12f535166a28992a4031dc42348fd4a3ff1dd427f8e76a3fb03e43b884ed0ee547ee81d814b1dfa1ddc3788f151ee147e66f082fd0e1d37ce6f98770a3ef3b8c3c6855d0aae1ddc6f28778a3eb36c439b8dcf1c2d39763c58785069a39728f9c7770de236fa81ec7810b2240f28f8cdf320c947be16d86d8a3db37843788dc8a3d713dc2c751e988c2374284bc779212e203484c506b9a920e7483551e783e2164c3c051e595e616ec5784f97a33e3e5a83ac1b1036a41d43ba4d8b8c56351e38e8f0aa077055481d87789a8335144cb8d409a6f467469b8921123e351c6c5519f960e467c58451e3969e3f6c5a851e1975e36f45d64d459a8a463e3b8896f231e25c28cec855233a1e043b8837f10a5467642a804310a5362e8648d8a9987330c8ce8780a3bf1dc41b7846320c13fae3b88feb228e39fc82f4dc7a27a371c3bc51dd8d163f1c87b51db8b2241528ecc78b1b9e419a8eac6a70d5247528ebc6910d2647568e987829f4b2ac40f88ab29fcb3f943bc4e098ee2354c04b876d06de38246488fa4a3a71e2c1458e26a3a3307c67e51cf9c163e827d3c05d06de3e9c1bd878106de1db404b837d06de1db40f490429ab7356c8344dbd9b7a1a843c551cd8ee2116c76751cb8f0a08a4142904ca393241c1fe89049b1b3b8c6c651c79bd21434843503d86e640f276fc28b1dbd42863b990a1100e427a8e2c6f70e1d418e3b8906320d1470e81a9068996732cc65d8faca3833fbc6e451bf8eee15a48dec4ff1bd546ee3829086a3731dc42309192a36f04547a951539d36454a8dacac50fbe2b0a8d9cab103ee2aca8d8c1130f1d46be3f28ec6a3371dd48cd8770a35b11647b051ab8dc61dd2717d0c9120e24141fd8e2ea353241c1fc8904a28b408c4db91452051469e4c18d1f130145168a28a1c9b8f26bc6e389ac9c1b4254706810f1a0146965b68b6f054a0a8c67e51a3a2ee41328d0c8d301562352717c8ed1b1238bc469519f95e61f8c5784e2f91da362486488d5120a38bc6a8519d95621654559519ba0663d8428091998cc219a468151979306356c4c05195958a07fc561518d9a9245dc8c651938ee240cc6f490639002418a6accd590f1546468118b2d1a4e40b455d8afd15962b826a8c3d51aa134b669683531af9463e73f84670ee5463620c8e9ea31737147f851899d3e1f2c06e51878ee2418c83086691bd14616831880920bd460e0e0878ca30311ac22c8d02a2ff340c22c9032a29f01048a751758bb245d27eec7711be600ec7ee9060a2fb2bcc10a8af0a2f715a43789086a0ff3234648907ea2f3234c1ea88d4a2e30fec8b851779c6e18cc3b791758f0a45ce14287829a3f356c68f8ed0a2e33b741f88d1719fd45be02680510f1d45b68349035214545ae6e99068a2d302b467e5167a0b6133484c51658cca1c3a73ace7504be458438751639bd21bdc84351618cea1e026c6cd8d0f193d9e1ed8f6719f9455e2499156a2bf1dc46f4914ca0ff426483f84811d2145763b8866f228e45328adc6f51a05431e5688ae51602367c59790c71a622e046c08b2d205a2bec57e8af315e22b841098acb19fa2b141028ac2a2b32db45b78293052e33f28abc4911a0545565db8fef1769)))) (q (q (ReplayFast.packedGroup 6 0x2af44db8acf1b422b945058b01143a367c81491911a613b865798af1158a2b0c2dc859d19fd398e3c5869d0eae3c2a8ded1bd0eed35066a090bf1a6e480c6a289a9137e39545078a25203e405c8648d911b3648144c889a513763e6c5068a2120263e7c6928abf21863cac6c78d97134226dc6d08a0b143a405480e8d29157a478455d8d27204640a48138a2f145a3e847a191a11cc53ece3bd84f71b6d41661dd839520b13dfe8d98f7f0f0548fe21783b520b1372e3bd8551214948f67ce8b82a40f1e347718dc0a0df1dcc02c906e98eb280481d8a029983330463a9088a3f71e2c8fd86e30ee947f68fe876ea3f71e2c34f91fb240e1e3491e8785085e1dbc21b878b0ec613cc3368d651fc20d240d78dcb0ee1366656d91b51b313c4614c878ea3f7481c91e842f086e15dc8fd4dc3a42a1e1479c8d591af60a446e14d4f8eee3c54842503f9d923e2a83dd07b102240fa8fdc78b0dbe1e34303876f0ec647ec769866d0f063f8475e8d4f01163c426a7c785050a35643b18d4900ba3f4418090fe9e231dbc3c2878b23f61e0c1428e9f034a1de42a881770eed47ee3b1866d0bb23f8282fcde920bd3f3e5968d30a40f10bc3b784370f16481c3bc90bd0dc21b7c37187751f9e47ec7888d4f1dfa48fa6a7c775034a1dc46a78fb29e231dbc3c586e30eea06943c287630d221c447c58f0b0c4e1e0c789876d08c61dc28fdc42f0ede1dd40d291fb1f661dc27e7cf812479481e91e842f240e13b43b852078f161dc43b1876f0dc61dd488885571aca42f4303867506f63e043ba8fb320761f5c903912ea47b1e143c0825f247934d60608d349e4736b46988b2d1fcf40b46d5919f15ed378e37a870ea11b33a488652418eea1dbc0d2808724821dba8e5c10320d148f63c5842f086e1e0491e878323961b7c37086ad211a1e143b7876309e6378c7f3876d1e463f3c6ac8f111dc23c5c685865f1fa13f3e6f184f30f1610bc3c0923d0f061b7c35687850ede1d8c7c58fcf1e2e342c6788ef49f9f1e2c3b1842f0ede1e1491e87830d5a3e2c7648281086e1e048e5908d217a1b8436f86e31bc63f9c791876d012e13cc2168fcf0e863a146788d0319ce1ae46718c932076326477d8c0106920d1c6b291df23ee3f0264cc4f3192640ec64c81530eee483477c4fcf8f161ab42798fcea483054c05f8ec11a9249027e7cff30ee13266279913b029a040c07c8c930ee23f546a68c99071a3f3a791c4f30f161ab43c28763035e06948888d650ef247dc6a390bb0eee3c8c6ac8f8b1d921c6c681865f21ee197c35d8ce31f82344467f860102f21c3a7e0c2811e723bec17990769e471d8c1168e3d0ee1342e1168fe0a3bf1ddc37b865f210a0f7c3874de389e61e2c91e87830d5a378c8ef8d0b0eda117c74651df990a32348514d0b8f1648f43c1908d1bc6342c3bc8cd923be115c3b851dfa17a1b8c279842f0ede069404b8c932076477c36f87830d5a428c79183dd1f81324e83881031925477e0a5923f19271dc433790689a171e2c27986ad1a16115c3b84de38f1648f46f1908c9a8f1e2c3138d469bc710bc3b781b709e61b8c85e87831bc60e64267876d012e03e4838913b20761ddc6498f2308fe1dc2649c3dd1fa9378e27987830d5a378c26d84570ee1378e217876f036e335c27986e30dbe1b8485e87830d5a1e1421b842d086a1d8c2658de31926323425691df012e3c4407c918d22763e2c3bb8f23079e3c543c88ccb22053c8e842870120d1477e767876ca11b1e2c3718774a3fb413c3e48e9e9ab31e1482387f12099472e3c591cb0dc61dd2628c11b18a1472e3c5923d0f061ab43c087850ec6472c1168e3d0ee1472e8e5878b0ec61e3491e87830d5a10dc3c2842f0ede411c60091771f16356476487110e2642f437086df0dc61de40d291fb23fa1db41cc877109da3ecc1b78fc109b547f6217876f0ef2069437186df217a1d8c04b907103c20bfc8fe810301f2359485191f71f8242347a951cba47a1e0c8e587809c1335343e984daa48341c409a87711f6635328e5c78d0f161ab43c2842f0ede10dc3b190bd0dc21b7c37191cb222249048fb855d0aae3bf43bb8779247e38247c58f0b1dc2189c6a684db1e221db43b891df06de1c047e08cf51e1a3c8c31f91091e3231ac04d8f3720953826217876f0ef21b8c85e923f0ec6444436f86ad1d921c447a981791c1244ec09390a31f8242367f883e919d138263b880971c121db46f391dea4831e2c3b1878d0dbe1b846b292410e221c4c0ba87710eee1bc46f48f15211949063c587631aca1dbc3c686e1217a1ab43c28f8b248237ec37881750eed49063c2876f2212026c82581ed0eda1dc433791dea39713b43b8523d89e648f2884c297221144be8978776a2130a4c8848d1119f93c663b781a51e3148f63c5923d0dc61dd291ed23d086e10bc3b7878123961e141428229208e1fc43c6878b0ec644443b88f130eda0dbc7ea4f139e261dba888c1af034a444291ec785086e10bc3b7878123960a1411490470fe21e3491e81e10eea1dbc3c587631aca155c77e8779217a48fe3ba81a51f661dc291ec4610ee13a2e3b38e8aa477306c67e523984be413290fc9971341337e66f8c851a0533068438cc1211140167178784a31b1dbc8bb918d1e223532801cde102e24212862d0c515fe) (q (ReplayFast.packedGroup 6 0x348a6c3d2931b0d40266668fa52011405e7bf9016a0033e9466690009f4333347d04e579cae333485f4ffb999a395c7fd52cd999a282a965cf7f15754b269498b2a9a8b35144df4d379a6e2642963cd4513814b166668a0ca587333450752c19efe2af295fcf7f157d4af69498b2ca5774a4c59752b99a6e263a95bc5d90ce61b5a8a0cbbf22814ad6073877b09e636e2952cae515962c049524e3584ba38d2959c6d11fae47748325299920e389494c52b18d161a6436686c920654abe85e8e169d871db46108ec29c6b07b471a52ad91a6350a955c34d0dc61e2a940cad5201647827bdcf7b0ee13f7e7ef877aa3c34a4c56a8ad115d62bfc6cf8d0f1a624784596924f25013f4e7e987709daf1a6c76b52a9850a1e1290cd21913054a9e56592a595c23c8e9498f22a44f489c3ba52538d3e494a6e8cebd1c6e4132791cafd1e453c9e3bc81531b2b1de405f8eb2a3671dbc1ce90829e3b3c7479c8f1a9e3b0a5478e4d4b9a961dda72bcd451cae46cc3bc8d95245a27228d9cd451cae365489e89c69a8b34dc4cb8d4498eb3d0c4cc4ccd999a31d43ba4f7f9efe1e048d98f270f05395e4df8e56a30b1e141a18efb2231334e66c8cd30ee237a48c2524d845249346154e238f160d0c711506f8ee639fc83780590fa2374269bcd371f4b252c8ef8948a217442c8214f279e4e3e943b6515ba20a47948ad8cfea54737a481a8cef0dad3b363b780891d993f3e14380dc9e1342f4371906699ef33ac67b8f0898bb4a4c68e8c5d1a062b0c8f28acf15fe2b946cf8afb1f9d3ca66c685511ed533ce39b91d899ef33dc6798f28a5431de427f8fad1c754a7e0da80e7050e37da94ecd79002a301a94dd21b1efa16fc67f51fd850a47f294cc3ff0ef146d656a8ae915d62b6c8da8acea46f36047ce8b81246d37061778dc09fd71dc48a38feb1bfa419294bccf11e153f863b28fe0a52b176434e86d0a38347043c6529396523af45934dc58eba1e327f8cff102363712624c0a118914a463b8877308c219bc27791c520661a34886528fa0d2323c7b0528d89de353293fd27f0f154a2e77d9078a5131e2c0d88f68a50f36f439c91d89f8313dc2c74ef9872a3be43b94e7f9cfe3f043b94d0d8bb234343c182830f094a1679b858ea50719bc3b85281959640b45738afaa4ff06cc8814d5b9ab61dc293ec3070342419a93dc76f011206d474f52799c6e3af46ac5153838a454a8a2c77914aa48b48a252438eee335492152779fb6181c3c28781069a0a0c93152759b9e0c1c71d527388b211ac74992718eb619bc87b4fcd837e07047e68776a4df33d4678908aa4db1e1412a912ea4d7306c7595269860a09d4776526799f2429a847cd630f3a423a932cd4d19de417291dd1df01d636da627cc4f188648ea79ed1df1bfa3cf2931c229209944be3c28343052a3b1a901d039240644ba771c1cd1dc61ddc2b7878ca4c314b43bb4eb99d7245828fbc1d51bfa47dc6b2525f8f160c1413a8e16a14b477c0eb90a4a4bb1be4387507ba0f61e02909c0e324b63ce412a9212a4b71e146bd904d04b63bea839c4ed1ac945de336918ca2831e347c9911b228143961c590e4a31b36f48c64e379c6e45dc3b75041a082200483952598ee60e7473c5257993e1e4292ac779034e385a929cdbd0d4649467b48782a49f2b748da8adaa49b19cc3c0524b9d923c2a924c4f70ee1448e0c191230ef5474e6de869f23a5440e881878a9ed33da43c552479b7a1cd48ec510385ae3da61418e269f731de438e8fb8a44313cc3b952459d26331a79bcf370f09490e37b8dea9e6f42f437181811e6e1b9c2929243248a48143b852458ef6477c3c585790aee491413a8e171d0239c40d38dbd0ef2155c886878d0cbe30ac9105245a48a058c70b52458ef615e42bb91f723be1e2c143828304fe1dbc3c1816302be059c0bb90670ee249143bb8dbd1ed215742a88d491bb20e543c68eb30ee6312c8818cfd1d7638f2922cfd50ef5376e67d8f3aa4871b8c0c092430f1543e6182830d21f13da66de877b1ed20b5c3c1876709ee19bc71e8c2b0bb2376c3c052438ef6490c92284f70ee149163bd87671ac9490e7da81770eed3cde0c0877b1e6e13dc3b84f3783023cdc3c68e1902ee1dda825c77106e63f52897ccfd207202b48974f378dc61e2c1a187849c8339043c24dfd89ea37f2752c78b069a3a9278cc66d0da1440e12f87810cda463688b86d09df30b5c3c15203814244ba8b0c03b20fe45843b84d85869a1e1283fcdf320c13216642907ea26333bc8984f999f3236126a2cd45135134de69b92029f8311dc3b6810308ea1dd28bbd177051e1e2a8efc0e50ede10cc076877a989b31343c251dd8d324772706ce0d0ee54436886877299333ebc3ba5059a0b21dba91fd23f0edd324e0c0877a9d173a2c3bd4d8b9b161e2a8ebc69523ad475635591d4a2f745ec3bb4edf837a3b7a615cdbd1855447688e87729d1b3a343b94fed8d3e3fb287ace7f21e934b6696876c9ea73d947a94c4d84ea3bb46268ec699c71abc8195185a30a1dc27e7d02d1f9d3bd636b88170da1448634c91209a1735fc78b4d9995c22b8c6cc8adc9e2f2f4c3718bdf1f2146463bd84f70ebe42ca90fc557240d48163bd84f70ece42ca6cdd0c91b22366c9028777145e46847328d43203a363c6948d97243e) (ReplayFast.packedGroup 6 0x42f489d4c7f86861e12965c78d0ed21dc4756877b228a1dd46a992cb217e1dcc0db866f09ee3a9c6b285510eee42f489d52cb86861e126d0cd451caa4b0c5128e571fea404480b92b921923644918898b134e26ec7cd92c51442399480e8d2925822b5480589a1136e36849668a1d2052408c69392cb15a2478457592db203640947d08e0b1b06363c6a188d311aa0f5c1ec90e69f03350c7c04c538ef613b46b24ead9d5a1dd40c087710ef613dc6298ead1aae38643bb4ead9d5a1b8c3c54ead9d5a0d343c24ead85fe3ab276fc77b0eee13dc70c4ead9d5a314c3b8877b0eee13dc70c4ead9aae3ab407187849d5b1da43b88ead081e3eca756cd531d5a3b7c3c18c530ed231fc0d58fe30ee21dec29186e70f0a0a1c76692e51d3e1db405f8d4909ee19bc70d8e1921ee1ddc74993011be63f7425587811922476a756c77b18a61da43b8877309da35942b085631c321ddc6db8c7f1aa61e14337877308c213b40d58fe3050e414474f80bf1a923ab470d905d1a9a49943b693010d3637cc7ee84ab0f0240d46468edb1a0631cc2eb9055221d3e767ce8b7ea5cb41443d6904e9fb3355c3bb4c7f8ef2314c63f87711fb21dec27b92e498ff1e2c63f877b069a1e12751cd8f1a4e360c9658e0b15a23a8a63fc1e10ee213dc3bc8c530aae3592982c67306e64182889c76d01fa3b148214c538f1a314c3bd83452225314e3c6876918a61dc43c28343068e0d243c586e32609381e27b866f176a3b9c16e82df0d6a344c23f8d0122be381c3b680531d8a3802982d30509ee19bc3c280e31aa635946db840f18fe38f434e878323fb01748fe4c7f881e31fc3c280e31d7a31cc21d843d087e434486c8cb7196a3f6c85b8d59195e45d43054cb78e1e32dc6ab926121694c1627b866f0f0a038c3b98fe120e63a2c34f8ebd18e631fc2078ff30876328c21e90d1260a32d47ed90b51ab2118c7469172a60b1dcc34f866f21fe32dc36f8fd11aae42d41aa8357070e1ddc7a084aaa60737cc98052ed9b1e4bb2930d26122993f1e36886d31fae419467586971f8d4c063e080bc98a71e3462983430f09314e3c68c530ef60d243c24c5383c21e2c3b886e30eea1de427b8d650aa205dc3bb51a5961235548aa8d7f0f06469462952ff9b2248c297ec66323894bee7748eb2a18f19b494a4ea39d464b6a629cc53218e3402955d2ab1b0531b68148fe9936e3e9450e4ea39d46406a82ac5a50b4641547f48c6d1a061bb483e52f98aba1e327b3c8d311aa02b47b351d1a3a23f928dbc30b236d4bde67f86ef0e1d3d463b981bd1ea13e769688f9ca5eb0a1c3c24f6791a623548bc92331ecd3e066c78f80a14b307484751e38f0a09dc8f14ddb9bb6136a746c77309da3a32975d2eb20353a8e7d090249f03406c976cd8325d737548125075a352350a954d02d25794bce6c78d82a28b0edc3b691450f0601541da8d5325e64aa483a92eb0f094aa6371878aa5e70edc3b691450f0601541da8d5325e64aa497652f38ef60edc3b691450f060154979828b037a06ac3b987791d1613cc3c283e11f023a8c6de90a49f031dcc7c08780a5e34bc43c052f38dc61e2a978c78300aa0a1475152efa5362bca976c77b0ece3ecc3b84f818ee211847c04f539ea61de2954d1df25514bae073920ea5534aa474f50bfa17e1dea8becdfd09ee3daa6e0c78d060e3702728c1f31ca1314e584878318a645f48aa92e0a5d333ac7e352e5a5ca1dea973c78305aa07d476a52e58eb2390a96fd2cb15a24b7a971cd2725962b4496d52e1a3c235fa96fcaeb25b54b763b68c071af2003c008878ea5b7348c5738d9925b32c0496c529da53a1db2895c777225633fa96ccd0f1e454b5e407909ca5334a6467f52d5a17a39c2969cd1b1a014b4681592c8a59f34a496052a7935e414c4d64f7d8f022b6c7be92a6a17f13b48fd4d41920e34d448252a795ca4a9a788c29d1e2147ee3bd878b0ec647ec6db5281a04634a469392c125964a027d2cda125994ad66948d2725824ad2955cd431b1d31464d78c5113593dfe69392caa56b4b2c8f04f6da5322412910cff71b424b3450e9029201e34a496091e12596349c6fbd02320422954812913d1bab382c7d0508fa11e1db28a2d1451baa41d43bd8767228a37540de87730d4641d43bd84f303561de46db83e1214b1dcc3b88f7b08c219a4330910c9d63348c5738d9915f63f9c57b92bd205636049648b811f3a2dfc7cc529f9bd212aa7cccbbf1f313756371878aa28b0ed46a98785228a039c6ea8287253e3a7c3b98d490d463adc3b851458f0a45143bd8eb1050e1d9c3bd8ee9214a35946fb92209d6345143bd8ee90f161d947588d649d6f3adc3b95145876a354c3c28dd5050e45143ad8db50ece1e3474f8df70ef60d246a487730d463db43b851458f0a375414383b51aa645143b986a3256a3a7c6a48f7f0ef64aac7b687709eff354c1da87851baa0a1c8a28773256a3a7c1db876d0a463ab28a2cdd50f0a0a1c0718df69d6f13bc75b4ccd999a4512949d2931efe3e946668d409b333dfc6cc52319f4a48c26cdcccd1f4a3dfc9498d9a9a634a4c69850c5a52643128e7cccd239d431e94990c6a31f33347d28f7f231d39ae6668fa51cd53ffe7d28ffe9ccf3e947334e699f4a39a27cacfa51f29363e7d28d8e9a433dfc6904d239efe))) (q (ReplayFast.packedGroup 6 0x8a476a51b595d246d456e4da39b464b327f1c7711fc613dc7ec876922221e141a48d64a22344447ec90bf252a37cc6dd90bd0eea022c3b88fe3036e1da4774855d0aa21de43c2834901c60d0c3f8878b0cde1b7c6ab8db7082a4744834914d1cfe1db483880531f8a054c8898fed0f0643dc34e90c71fde38f47ab87811d7a3b2412f8d9d20ee35646238f389fdb1e14071828501ba030c0c78e1b1fda44d46ac4d579fc644442a88a57217e42f43ba87791aae28b450a8dbb132e1dc47a192b9134a4b1c89e89bb1b4e4b0c5128ff51f3e3f643c28349151a349495f87691eb215747af834317ba0d1c5e98f910f161b7c3378bbf0fe2394c0718b7d1c4a156c77492951be6022c47681b71242483c3c18b0721ee1a748638e3d0f023af46388e0704be35fc6ac80bd24f236844e4924123a23e2c79c90691d9233c46238dd2a3a3451c6f492971fe544466ab87769fb31dc47f184f71fc61e340f087691fb23592907c05d241d44de23f913720d13f662ae8fd8a52b1dc47f18769252a44443c2834909ee3592888d2950ee2355c3bb8dbb1fc61dd40db87690f0a038c1a183470f1619bc27b8feb0dbe41947e38ff30a5a37a43878cf11fb649e478552958ee23f8c27b8d570eee1e347f181e11c313a9e87b8782a17f1dc47f18769217e3a9c1f584f71b6d3a9e3b88fe309ee1dc47f18ea70f0a4a543bb80e30dbe1dd46dd81b70ed219bc8328feb017637a488883431fe638f467892791e1544463c6855d2272444294ac1770ee93a9e3c5877501161dc47f190bd1b7606dc33784f71d4e44ec94a878d06861e1294acfe30eee157485f92050ee142fe0f08fe38eea06043bd51118e223cca8b2c6ed22c9367e6cf92ba9ff3349495f52d995c24b6294cc55d0b1d472648291c9253134e69798e0a9e573cac69c8ff8a33f1e343908d0f8f1a15a47994dbb9b760604687878b0dc61dd2687cdbb069a1e126ddc7730ed21dec2798dba9aab3554687919f15fd447681a854ea2f345e467f88d307b6235261ecc3d0ef53fc64db8fa4a0573a4c7694fe79a4636645738afd15ee3f9c81592bd259248da6ddcdbb1fe238640bb87769b773fc43b98dbb1d5a1dd4373877108c219bc7a3928f1d2536ee3b9869f1fe236ec88e877b22221e2c6de8db70f0a449c14390bd1c2144763c5877b1b7636f47f887751b6e35942ab87850ef20a1c0d591271c2536ee3b9869f1b754b7e61e877a9b7736ec7f881771c321dda693cad51a4e402c96f4edf8ee219bc8af51fb8ef206ac7748cfd21f23f926ddc77b1fe21dd43b98d650aae1de470c87770f1606ac6dd8ead23f61a34351878305161e1476f876d223a0c346e787710ee63ab43b6828b0eee19bc3ba84710f0a1b9c7ea8f8d251e37cc3c08e931a06097c11486ed208e4c0478682971d393b7e04480551d72037498080bf0186386a8fdc78b06861e127f8c78d1fe20d1c3c24ff19fe21b7c3b991fb0d3e1dcc3b884630cde3d1c851903522993fc63c6878b06861e1288ec78b0ef61dcc3ba8d6508e21b9c7748d2f223a42f43c1828b1c2236f416882cb214614f43bc8ff11ea547ee3c6878506861dcc3bd878b23f635947748dbb1b6e1a7c3f8876d1dbe025c7f18f370dbe42fc3b88f471c7a19bc6ab8ebd0eee4a543c0825f1b3a356414082771f163b2467891d11bd2311c8348dd3a0ee1aec6e952959d7a1dcc34f929522ea1e0c789904708263f6c87f8fd09dbf1e343ba878506861b8c3c55155a2aa344c7734fe39fc606943bc90bfa17605dc3bb4fe38eea1b8c3c6878b06861e12965d0c324413ab675691450eea06043b8877b09ee4b2c3b4877b1fc61ddc2ae8d649fc73ab48a2877502f21dc43bd84f71aa61dc4756877b259645147f190bf0ee61da476f909b0aba1ddc3ba81b70cde3a9c85e913a9dbf0f8c7564fe39fc64b2c3b487711d5a1dec8a287751aa63b7c0dd831b227639fc27b866f1b6e0f847e94d91a1923644918898b1b2e26046c7816f25593f8e75691450eea1e2c0dd92cb0ed21dc43bd84f70cde1e141438fe32136392477e877725e21db43fd877b1aa636c48388e7f1fa54bc63c287710cde1dec27b8ead228a1dd40dd8d5325e20f9469490bd227534a673f8fd4a5e34b2c75691450eea1dec77e81bb0ed2354c6d8870f20e21d1473f91fd21ee3bdc9784fe38f161da43bd912707c236c4708913923fb36f436c52cb8ee23ab43bd8769259613dc7164c6d98da408a965d2cb0ed21dc43bd84f71b754b2e3c692cb068e1e1263fcbb522aa0cbc8a452cb92421e343b48f591ebe1dc4756877b151a451450a8e570eea354c5e992cb0ef2295c71281a5219236449188d3718fe1e2c5ee8f910f0a19bc27b90bf0ee6272489e91fd1a8a1e0c5838e55218e4b0c56e8a25203e405c7f18777145a3d0c7fa898b1f3e269c69289bb257e3e6c86192c51442399480e8d2925822b545748d5507ce1e343c287690ee2354c3b991fd0f061a7471e8ebd09ee431c56e87810cde43dc5838ead228a1dd47538bbf1ca61fc45be81a523f2497485e86df20e205440a98ec10eda1fec6358d19220a2bfc6cf929f1afe34c495e902d15f62b9456791951e723c84823529f976a3b9c35a845b253d3b063b984f70cde1e340298ec10316064483b8e851fde47347eb803f22253f8e3ba8ea71aa6) (q (ReplayFast.packedGroup 6 0x49247ed82870ef636e43bb8e190f1a44bc7f1904d0eea06ec3b38c2b1aca0cb4774855105d605747f24db982ee1dd26d8c7671c794926924877b03021dd2924c7670ee23f8c3ba8d41037649246d891d31c7a3af42768ff30cde1e141438db9209a484c3c682610e1e1bc43a2877702ea3592909cd412492484c18387790ece1dd40c08daea4273f8c3b387710eea35040dd92491b62474c71e8ebd09da484c6ab877703023c9c6b24db19b623502793cee90aa23c9a924c78501c649243bd81810ee949263b98d410f0a0a1c7f187750376492485e8e270ee219bc825904d0ece13dc8c6825f0f01305660a80dca0971dd4649876720954b2e7fc92caa0971dd46498ebd24921e146a082870eea06ec7f190bd1c4e36f471e87709c3b3e447af5249a492324c3ba52498f0a038c92487851a820a1c7f1904d04be1dd43dd87811a821d8c3b992490f0a0a1c7f1904d060219b438787751b6206ec0bb87770de21e349098d1119c2387473f80f920961db270ec7751c3a3d2481d8153241a3ee27e3c7711c1a1e041b98fc6a49349243c18ebd1fb21dc2924c7850ec63504924873d226935063ba8d41035e06dc3b981a51f4e1de2905cde124161c3a7d3c78b0ef61d8c6d7c77b02ee1dc43bb84ed217545068a08dae9ebf3d7c6d74f939f2636ba6a0c7751a8206043bd4d418f0a038c6a051d583e646927f5c5db09fa1b4289fccd9227d38361148e0d0f0535063ba87bb0f1635043b18775030a06040bb87770ee213b483990bb187a3fac0b2866f1cfe1e34774877109da1d8c3c28fe30eea41a423f848b0a5a47543878fdb1f4e484c826903f1e4d3e9e75e8fe09fd71dc4337878b0ec61dd43b881811a8205dc3bb84ed187a1e3485d87791fc63fac9098153217a41c27f5c78b1a823af47f04ecf9d7a3f826a0c7750ee635047678feb0f1635047d38783226e42f489d4e0d9d7a3f627f5c78b1a823e9c3c187710f1a3fac7068f1d0f0219d49704f1d8ee61db4029877501f23f8c78e908f184a42f483852e18ec638fa706cd410ee61dd4767878b1c1a3fac3c687631fc61dd497081830fb2370c83881530ef2448c85f52e1a5c21e2c6a08fa70f061dc436f86e11c1a3fac3c687631fc61dd497e86750cca1e0478e8d11217a1c04838903b02a61de42a891c722561a3c6a352fda5c21e2c6a08fa70f061dc436f836f0dc238347f5878d0ec63f8c3ba92fd0f023c7468890bd20e240ec0a987790aa244ac8b18d470d1e3f2a97ec78b1a823e9c3c187710dbe0dbc7068feb0f1a1d8c7f187750c0e4bf485e8fcb20e21a3c8768f1d1a22054c95f8dd4a5c342f489d4e0d8eea35043b98ecf0eee42f489d4feb8f1635047d387830ee23af47ec4fa78ee21dcc3c28fe30eea0a147d38fc7017641327e3c7710ec63af433784f71f8d35066a08feaa26f1ddc378855d0ee21d8c33784f70dbe43dc89b8e929a831dd40bb87770aba06048c887709fb31d8c7ec4feb9b5e1dd40bb8777145a06145e9818113921dcc5ee878b0f0a3f8c3c68f5f1ca63e447f58d41242537563b18df524ba1b8467f4f95a04a3e546ea4d41951a28544cb87711e864ae46c18a251fea23b49198d89186230bc6a08d431b26262c4d089bd1f362884732900d1ff2395c80890170ec62df43c28775177e19bc27b92a50ef2295c89e80bf203a26dc9678fa515aa2874805902920463dfc7068783160e38fc3c092e10eda367407c805321494b863b8866f229a11fc36f92e11dbd3836142805d01b93fae3ba81770eee06043c587850ee219bc75e878d0ee61d8c7f187751c7a13dc6de869d1fd6451c8ae92a50da61e0c6f990690eda1de4142805d2226380473f80dd212a38340f980bf031a064c16f928aa57f351c3bc4ecf9cfe03e4767876ca5a74b4c82952e1a3ca3b9c9704f599d7a41326d7cdaf0ed23d6295ec9bb258d4aee4c58d369cab09ec1828e16a2c71ddc66a9162a3af1a4c3548de8a3a7474c3518782a3ab47548eb8d029b4f347c8554f9982ea1dea8e3c777238e340a8b4c8d311aa48cc8b44c439886311c9034c5f98be41e27cecf9d1f314b2667e82f32151336e66d87729ffb13b46db4d999a4636626c3c4f71b6d336e6a6909f19b637e2769cfef1da546668cc87709b534a5c8b5512da3823d1a8ccd19922593e5e24d86dca2d71dc46f4916aa38b19948e252d1a5a23e5c6d4523d8f062c1c873923ca29f453c05e4f898eea03cc7c4523da5522bdc6c092d1247a361c7fe4da99b524b22963d2c71b4d35166a28e549b074b1c72a4d379a6e269a6cbcd3713494ae695c89a49b1f363c6cb4f959f2a360a6d6cdad257536ae6d592bc9a5734ac95f4da79b4e4b0a72ace55258536966d292c49f373e6c9624d939b2648c269ac76f1a6a4142846d08d0ee532166478c84a263130c8984fcb9f961dc278ecf1d0f093136626878aa54b4a943bd4d259f5e1dd2982d3050ee149a6934878aa427484c3c2524399a2490a839d0730ef549f61a2927c9e7339fc23c4fed9d7a17828e8d1df08713b0e71b8638a3fb1da48fe4c15982a3b0a820d0410f0147e63b491f89aaf05dc3ba5247a17a491a94ac6670d321b42952c5511ac946563c08add232a4a9263fcbb5066231fa85fc5511ac93fc650e89a11fe144465b6910916dd3f6634e8e3ca59b1e0c142878300ba) (ReplayFast.packedGroup 6 0x4074967898b134226dc7d28a1d2052408c7bf8ad11a8a28947fa8f9f1ff2395c80f901715aa402c8da8d55232a4b6c76e8f8098ab04948384fc38f160d2c774855d1ea64402904cfad24113bce8b88904a0bf119482f4f5384fe09d43c68efb1b8233f2756c6711e7e328c368524989ee49226ddd21d2145462e3518f189d1f408c6fb8a5720ea4bca731c78b0c62398a97dd2a525f642ca7bcc77300b23de2643d04f190e3a3a8cbd1970ee1383e7078770a43b48748c5504f8ee61ab41ce909e9d9f08a476786730f0146d656a91b4a35f46bc3c252498eca36da730c2751cc1449e3b8845908d64662745c1ad03464a943bc51af84c23bec1a391af244544de75987d121594a3634f928c9f6f38bc3bd4c898e02422c6448fb70db54b2e80b92ca9b971dc43738de7206538be3b38e2f1b961e3489b8e8b09e638647218777224e36f42798f2d0f0a3f943c5877108c219bc9248c2b1e6e413c6dd8ead062a04ac7a9504f9fca1e2c3c2828701c63cb461a904d0826097c75b904f0f01449e79691371fca1e2c3c28287224e36ec71451279e5a38bc6e5878d09e638643bb91371fca1e2c3c282871c52384c8938ef31f853eee86e860a9c5f1dc46e5878d1c5e13dc70c4e2f9c5e19c43bb87731b961e347968fe50f161e1414380e30ee23eec62a82d7059a308c3c18ebd222e13dc70f90f70f020c547d4825f1b723f5483490471da23cb47f2878b0f0a13dc88a87791d5a1ddc7f18eeb188236527ddd1371e5a3f943c58785050e384c7f2878b1c5e1dcc89b8f2d0f0a0a1c71491278ee219c43bb8dcb0f1a44dc7968fe50f161e1414380e31d5a3bcc722877909ee3ecc1868fe3224e3eec04580891d3a1db437384691fa64534775928f0f023a4c36990f71d7a4b348238c571a3e3102717d0bd0eee1dcc7178ea71fca1e2c6e5878d1e5a1e1414380e30ee2308c33784f71c3e3af488b91fd062a411c3c08fa91b723f548498c3f1b2b3cb47f2878b0f0a13dc88a87791d5a44dc0718fb31fc6359477583eb1b2a47ec04693009d4f3f943c58785050e44dc7138e111c5e1ddc3b98fc38f0a3f943c58ead1b961e3489b8f2d050e038c3b88e450cde3ecc27b8779224e3eec045807f011a02243b686e724023f4c2348df30f024a3c7e182291d263a9a7ddc77109ee19bc79680e31fca1e2c9808df31fba3f543c08fbb1ede064c7e74e2f8ee61e147f2878b04be1e047178dbd222e38f43b84e2f8f0a44dc7f2878b050e389c3c28773226e3bce7f2878b04be1e0412a825b1fb63cb407187711fa639146a0876d0ef202247798fce9c3f308c27b918d1c3e38ba6e5d0bd1b963f943c58785050e44dc1a18e1701c634d4183877924da395474e8f2d1c9e1ddc27990ba9c9f1dc47278ffc9a6b3f943c58785050e44dc1a18e1701c649b472a8e9d04b634d412f878104c20c1c3bc87711ffa13b4839904f2119372e85e8dca984736f471e4dcb9fca1e2c3c2828701c60d0c6e5904d1d7a44dc7138dbd1c7a1dc26e5c7731fca1e2c3c28287068644dc12f8781209e1dc269acfe50f161e1414380e324da44dc7968dcf060e3d6c3bc8d35080e372a827cfe50f163cb47148dbd222e38f289bc767217a44da727c4ed1c9d44de7f2878b037a1dcc279878501c63f943c58287037a36ec89b81ab0ef21dcc7968db72176390c3bb878d24da478c74e8e4f8f821dc4230866f20c237cc1f580bca26f3f943c581bd0ee613cc3c291371fca1e2c0d58779037a36dc6b290bb1c861e34846c7771dd2097c3c08fdb1b761dcc7968fe50f160a1c07180b701721dc47c686e70cea11849058f7b211a418c6748dbd1c6639c47278d4908260c0c70d904f184630846258ed118b2411289bc7671fca1e2c0de81ab0ef21dcc27990bb02fe1dda81fc5511f81344e6898ebe9f5f3cdc7d74f538ef23d4c7b052d7a5ae36da7d3c11320d94aae9558e0a9ea737947a94f198bb23c627ecc9b725e6268a6cac77902ae36528c6c67323193ee62958a2ca5db0f4c67f4f0f9d923ed47854f6f9e5a014c7b78f0e9f2b0c1c8784d39a052409c5178fa11e8634e26c9d2b91b0628947fa8f9f1ff2395c808901713763e6c5108e65203a4b3c56a900b21923cac6c9898b134226dc7d28a1d2052408c7bf8ad123c22bac96d9105203645e47ca51579a8a28947fa8f9f1b2e26ec7cd8a211cca40746958e57200e34849678ad52016363c4d089b71f4a287481490231efe2b448f08aeb25b6479480d915725d9364672b9007202e43246c892ff1a6e26846c189bd144a3e6c7fa8a211f3e39947fc901d259e2b548058f2b136e3e9450e902920463dfc5688aeb25b6406c8128fa11c164bcc733898102de234a906c4e70ab635928d6c5072359340607a80fd1a013d2628f852920d1412e27585531ac93c9e22c928e9aaf19c475e86d0a4273afc68991c09fcb1b8c7964f459d263d12883cb6d220e2dba86ad0d50c193f8e77481d91ac949266a481371a9930e661c9248a4970c5c92550d3a1a615ca7aacf550eed3f4e3b8846906e63f4a6a0c7810ce6017402987831a821db27b2cf650ef1442e60a910aa493310c05e4db9a5063f727e9c7710ce63f4a6a0c5d920793cb679687751926350427b87709a831e140718d4103021dd26a0cd410ef636e43bb92490ece3f7a924cd410f0a))))) (q (q (q (ReplayFast.packedGroup 6 0x36f48a3869722ba1a7c34e868920ca41a43b689c90f0637cc7d2914b00b23de450e8adb1c02444c087902903e645546e690231a3a3dfc6818c8b180e46947c8873d17b9469656891b51afe469496d8c312466492a7f0c76324aa36543b787851ca6060454689970ee205dc3bb8f432572247c620919d25fe262c4d089bd258e3cdc50a8a251ff628b47fa9011202e2df447687bb17a60d0c3f88bdd177e13dc3378e19254a3a2c7af877914ae3e4489e8f9f136e3fe46d28a211cca40749678ad5236a402c7f089c91f4a287481490231efe2b447f18dbd228e457434e90650eda1e0c6f9914b00b23de456d8e012226043c0f98c7f234a35fc6189233246a4b6c925cedd20113f8e6ca876f0f0a0d0c3f892550ee21d8c0bb877709ee3a2c7f08181254a1de489e8a571fc63864902866f1e6e247c6208997151a1eec6d88f4724963c2c8a490bd0dbe33c476f8de90eda419483480f923e241c481d8153238a3f6c12f91f90f0241dc71f8ed30f06016488951c58f0a13dc33787770dbe37a43b691f10dc23af45168a151e864ae48ce92ff131626844de89b71b4a2884732901d259e27247d28a1d2052408c7bf8ad1258e28947fa8f9f1ff246d41a18bdd17a63d7c7c8855b0ec63f8c3f88e5316fa10c421588ed1c8e47146818c8b180e48ac38791f90a5e41dc46a82df1fde0b841718d3d1d8a444c9798e6f0096013c02c8e0b17fe359c3c18b071f421e3c00f90c722ae409405190cf15ba38c480d8ae51ad62c046348d9f21ce3ac2915c7770e06169c9159084a38b1ddc66b91c50dee3ce42d3908508f632ec7dd4fe19b2a1dbc3b1877109ee3f8c0bb8777030238643378f37086231043dd869f1fc242f437086df1e8e492c7858da919e2335c8e2848b0d763b7c8cc8fdb20d241dc6f985a71c8e39fc838903b200648ae65d83d9245549566ca876f0f0a394c0c08a8d132e1dc40bb87771e864ae448f8c41233a4bfc4c589a1137a4b1c79b8a15144a3fec5168ff52022405c5be843108561eec5e98773138e13b47cd8e1914423d7c732900d1ff249543b483430fe23f8c6d7920d0f162f745df877914ae1b7c7c8866f0d3e40747f08fb1208e3d1c967876d15aa46d48058d551fa23c2c9258da920be33c466b8d1d238a122c35d8ce523323b9c7ed91cb20ee2b142d38d7f1c8e2b3c56e8c4715ca35bc5808f2305f62b848668acb1efe408c8148a1d1f4a26dc4d789ad18a2047425f811b1d8a1e447378d0518c630746b34fd1a3be104493c8fd11fb64712971d01b20424b8a92ad2550ec61dc40c0877318a63ba46ca876f02ee1ddc3c291df0cde1a7c7678f0f22d20a447c1870f1fb6300475e8db09d9f1d8c3c286310f063b3c9118d111b7545a68b48d950ede1dc43b984ed24aa1a7c7d8876d0cde05dc3bb81810ec6483436f92a518a642f470c8f370f0a10ac8ef8c410f763c3c7e28f0b1996417c67c8de922d6472c66b91c50dee3f6c7238d750f063b3c69d8e7299f31dc43b984ed0d3e33c47f9505f8ee23ec43b687731be641fc01d91f120be1e042448cf919e2427c8d886dc9f8b1dc43b984ed0d3e3ec43b687791dd21e148ef81a71f8a0cb413f8dd9242233f494690a11eba30e46f9905e999732c46ca876f0ee21dcc27692550d3e3ec43b6866f0dbe1b840bb87770ec606049528f3723be31043dd8ccf0e32332c73c8de922d63f6c38191cb23e2335c72390b91d7a36c285cc76f217235241ce8d630f0634ee60e9222a1733f6c6568cb1210642e41e383cb1a76437c6b9860b210a3cec0509222a2d336543b787710ee613b492a869f1f6219bc36f86e102ee1ddc3b18181254a314c70c8f370f0a477c62087bb185645a4617825b24b6488c8d1827f0f063c3c785839d209e321c67c8de922d647c48e286f71c8e35d46588cad199e332c8418f3b2172182c86f83ca9aeb1ddc6ba8d510e62421486b8d7318ee31f48d951698ee21dcc27692550ec636543b787850cde30ac34f8fb10eda06045468177145a265c3bb8f432572247c620919d25fe262c4d089bd258e3cdc50a8a251fea271c7cd8a211cca40347fc8ffb2022405c9528a57203a4b3c56a900b236a1de46298ee90dbe42f470c8f5f1ca62df48ef88ed0f762f4c8b492111a2230c40a992351dba39a47ff8fa51f423f1450e9025204e058418f901b20422f747bf8f9115a2366469192db15ce2c0457e8dad1b763c3c7858e791fb630048218df50f02367401d8c1d189e358c73790ad1a9207bc850811b2439410e38c8ccb1bd22bcc8f88eb11612410c5834e798ee24714670871922d536ee8d1862b1fb633827e2c77902a63ba47e290711e1e39fc2088d4ca42348443c24fc58ef23f143b981531dde41c473f81011b75495685e81770eee06043b8877309da3cdc3c291df0f761e2c3b3866f240a36bc7ef92550ef209fc6ec828304ea069c3c190671cf230ac73f907102a6484670d92109bbf1e2c175827f1bbd36560c08e2e98830604620842f1f6e1dba620c76703021dc427b8db69d431e0c1148ea09c231e2c16b82831c21317e62f9206a08f13dc6d88ca31e8d410e10e821f2085377e3c581a71bbd49563c58fb50aa2495294cc75d25313e0688891949d2b0a0c74a5209a4121dba8dbd1b70ef13a863c182831d4146566c492ff1b2e26ec7cd8a211cca) (q (ReplayFast.packedGroup 6 0x442c3638dfd0ef244bc3c6834522fa36ac74d510b88d21db436986db1bfa36f48f4512f8cde1ddc27f917b1f521d6c24a86d2a3c71db43c291e3050e44bc874910a9b571ddc378878d068a1bdc79692170ef213fc37386ff1b56322497a91f49b57038479452179f6e485c6d5878aa42f038490b8ee5850e1e1290bd2171dca49e43c185d90f0a097c3c0514ba1d2305293cd217036a3cb493c877305ae38a293ccf2d08c21dc2642cc850ef13c7e78f8784a4d713cc7164e439c861dea7b6cca91ed934e63bd855121653b8e3bc8ee30ae1461e6f983809aef1e2c6e78d769ae31ddc3bc81591ae14ad683a92b4990b11f46424f5386963d4a78fc3431e3d449e89391869ceb098473a4e959d2a1e2a63ccc790f1546b68d687749c8713cc721504ba0961dea72ace550f15458e66891629a4f3f6c3054df19be21e128dbd1b70ef144de89b8778a5af4b5c3bd4cf3a17a33ca93ed27d0f153a9675287849edb32b47b64ee59dca401266fcce719bd485e90b92369c4338843bd52bb82f61dea63acd9718ea4aea91bcdab0f15388e3c581a11c454b4e08c92d29b571b8c7964dad8f062c1c88292b49edb3db46ca876e9c6b38d48c252cba01a4b2a968c77109de11848194d3f830234fa8a2c3b5228a1dba7ecce65202a28bc50e8f431fb23e92871d0e315fa4b446d68dab246d486652b8779227a351451290c925fe365c4dd8f9b1442404c7cf8ff911da3fec80f90170eee28bc8d092191cca350c80e8ff125e64b3c81192eb1a4d3fc66c78ff11a714b9e97387829f4f1dcc0258fa6a49349243bd52d382224b4a933d2671c75307e60f926a99c3490c8c04fb99f7228ba717cfe50f1606d47175009a03640248d48a56a44742f43718e709f131e1414882751af537be6f78776999f1bbc2ff870e999333246678dfa9de73bcc4834ddb8f061a4c6ed4faf9b9e0c1c7ad877908023eba745c17925493f86717877a9df30e4c77c519d8912421a8cacf43132e46528a1c78504be450a7ffc8ed23423ffa620c5091a5d3656483915112093bb696c8d7ea5cf016497350759b124bfc4c589a1136e3fdc89e92f320ea1de27f4d01d201e2954814913d1fd14b665698acb15d24b6295ad2b91b124bfc4c589a1137a4b1c5128ff51b4a2884732900d1ff23e9450e9029201e3a3c95a4c5595ce2b949278aca9fcf36b47f34e1fa3be3b1a8dbc1a9236d444672991110f19377e3918e3a98f30a0c7b487dd1ce13a967528fb6999b1de48d4922d19993a8e13c8e70a557432497f8d9713763e6c4c589a1136e3e945118e65202a28b450f8fa123424aaa666ca5521924bfc6cb92bd13763e6c513898b134226dc7d28a2320263e7c7fc8ffb203e405c50e9015203a4b3c56a900b236a1ddc51791a1199a350c75152a58ece4a943b8818109ee36da952c77109ee4a92655cc77196232ac8448cc118f2420a63bcc7718fa420a92ace5b19f94a963b381770eee060470c878d0f0a4a943c5834324aa06e479b91df0ee21eec6b28fdf1dd215443bc866f1bbe387c62a90bd20cd31563c282750ef20d0c0dc8c2b063a48440a98c551ddd387e3c58e1f1dd94a9685e8181151a05dc3bb8763254a295c5168f37142a265c3b88f431b2a247c620876f233a4bfc4c589a11c321e3492a8779227a26dc4768fe10c5e18ac8bc8405120e350c9798e0b1b46287481490231efe18c43c192b9137a4b1c5128ff51f3e3fe472b9011202e36945108e65203a4b3c56a900b236a35947458f5f16fa1e148ef87bb17a63e24911834317ba2efc7c8866f19c2344493c852d229a41943b6914b1be6016456d911323aa380293cc7631cea49e2670c66f0ec633847ed9279a4f21cec6d852239b2a1dbc7f0862f0c5605dc3bb876303024a943bc8e190f1a49543b88e8b0f0a3cdc8ef87bb244634440a98cff20e21be407c8e750eda3f1c8d152239b2a1dbc7f086310f061d8c0bb8777030238643c6878523be488c8a391349fc306040bb87771c323f843c65047822e3bfa975c77914ae44f49754fe182ee1ddc3b181810ee213dc95287791b2a1dbc9028ee924aa3a2c3378fe10f0a10c421591df18821eec8a38db1208e3d1c7878ebd2292453423f852d09163d0438786df1a06341c7ed8cf1180235647858299053a09fc6868efb0f02054c77792fb021a306c8a751498ec61dc427b8fe1228e3d1c6d8866f23be05dc3bb876d229202e46f9803b23e23f5c3c0848b1a1a1b7c94b8d02a29349543b680f90ee23f848a38db11d7a36543b78763030248140bb87771e1e13dc7a38ee91d1619bc79b87850862477c62087bb2292346c76291131cde012c02780590f06431c3c0825f1b3a300460e8bff05320a7485e8efb1e3e1e3c8388d151e160b8c81d8cf123da37a4915870ea29349543b680f90ee21d8c0bb877709ee3a2c0c092a51b2a1dbc9028ee922923af43bc8e190cde3cdc3c2843123be31043dd8fef20f247b438786df217a1b847ed90711ab2391c81d815324463bec3c1827f1eae33c46f4922ba45641928a3cbbf03022a340bb8a2d132e1dc43bb8f432572365448f8c410ede467497f898b134226f49638f37142a28947fa876309ee4a9452b8f9f1ff23fec808901724aa1de489e89b71b4a2884732901d259e2b548058e191ebe3a2c33787851ca62df447687bb17a6) (ReplayFast.packedGroup 6 0x3d2c6b08f711cee02843b68ecb017935263c2834d03661b9c6f08d4905a642548f7817b0eee1bc40e992129a933edc37490bd069a33cc0bd87770de21be466f92a0989b1e1413a8c4d1a92413284acc23063240126a4cebd184547ae3b391eaa1231b8c3c54e3ba46e420c71d90911a9237640ca8e7f21293aa660f80bc9fc31e2c183834320cd3a563af87650f1a1e2c18381a91d2944be91b891e9f6f48dc3b752398f0a0d3491c5237a46e3eda7c3cf870ee148de91b8771225e1e2c7f082870f09310e2ae8c42a3a71dc422c91d29bcf1dc46f38d5a9c5f1dec2798d649d7313cc75c4fe1a25e1e2c7f081b51c5e1dea7f0cfb701c23f848be866f225e42f470b8ea91b7a1e2c7968ebd1dea1e34183817b1ac53cb689790bd1c2e4134796817b1ac54abe94286e71d253cb67ed912f0f16061c3378ea91b7a3cb4183878d250a1d6c373870f1d261d140bd91f29fc344bc3c58fe10fb61e349578d62a22f36f488b8db09d5338a479651d3991e41a2957cd8d1e5a1d6c0da912f037e1ddc8f986f10dce43bc95752858eb63d1a7cbc4991f2d3f966e68eee9ec73d8c3ba4ea18f060b5c750512f8dc63cb2785cec9060e3c2a7dfcde105e21c3a935d26b0ef5434e7cd8da5139248b44db4eed977e335c9148ee71dd93986730878aa32b46543b84c5f98be3d2a735c77909fe15a471d4e339342268c4cc8f4325e533766a68cdd1c654b8e60c8eb29f431b9c3ba4ffb9a8a432497f8d431b1e34dc4dd8f9b144e399c4d189b71f4a288c8098f9f1ff23fec80f90171c163e8450f9015203a4b3c56a900b236a3fc49718e671c163e848128e6b1e8628ba804cd3d25e6382c7d0902520113b8e28f9098a1233cdc8484c7da3ba1e0a7b2c50b1ec943be6e790ee990743dc74b8e93190631f429f8ee321a635c2932d05d24ca3efa66fd27d0f193aae1418dd91d55498e3c2825f24c5495e60f8cfc9947328c92b4ceb8da633ac66f52c981021e347ba80932591485e0408f1ea2db1dc4337916d1fe53f860e281c11ac548de3c2834d246d358e6b180e11fc1358e6b187771e5a485c897878b1fca42f494281bd23a643c47548e16a3a744bc3c587771fca485c6b1877b0ef242f494281bd1e5a13fc8e98f611aa6357471491f5211642647948131231135761438784a3a71dec8e982870f09474e0de8f2d0ef213fc71491f521164264794813102d24622942c773250a1dec0da91d3214613bc3b852858ee638bc27991d32145358e3bb8f2d0ef2358c94287731bf2197c62552858eee1de47f2912f242e358c9428d5d0f1606f45168a551426395c8038f2d09fe1dc44cb8f430cde4ae462589c91b0628947fa8f9f1a424c143ad87670f1a3d7c3bd8a8f1ed61e145be8f291ff20a1c7299243254e414c4dd8f511f361e0c5838a212562399480e92cf15aa46d48058d55217a1ba471487090e1647d437f8e171caa40641698f171bde471c8438f71066e0cd41998bbf22aa33d424691191d8e35ec6bf878115b6350475e92b720da40f424c876d20f6340465f8c5d254240c474f8c3b21d14c16897878b260a0a1c3c25305a25e485c3bb8f2d0f1606f43b8866f0ef23f946b192851aba4c148be8c4b09fe13dc3bd8d8d2486414c7a88cd91a0647cc3c68de92112334c6328f5f1a961be452a8a2d1426265c7a192b91392360c5128ff51f3e2a3c7fc8e57200e348495389bb1f362884732901d259e2b5480591b509f6325c85e86e91c5247d48dd8e1723920b4c9508f17066e2efc864915512422db46bf92ff131626844db8fa5143a40a48118f7f18aa43146cc901b204a3e8470592f31e5634b4029927aa18b2c1c5808d9f1aaa1e0c57e90c5247a44149764cd98ee21e2c0de930522fa33646778cf5233e3d343c58ebd1dca35ec19b92aea60b3cb43b8866f037a40cc67a91ef1dca38a26aecf2d0f1637f43b8866f189641a46ae876d260a1e043c2828704be3d649514d5d9bfa1e2c3b8866f206641a467784c919ea357409690bd1d4935763378053037a42547a392a3222e1d6c75e8ee50f021e346ae8f1b186a3e2487491ff1829312e25c92d0a50b4a1462584f70ee1312e0c0877aa50b4a140c0877aa50b1ddc3bc85511e5a1d9c9424d638dce3cb26f5c6e70ee21ddc81987011bd53cde79b8f60a42f3f84897878b069a1e12692d1451a4944be3718f2c9fcb3cb43b884611fca44bc3c58fb7069a1e126daccd119aa465a62acad118a944be3c587731f6e44bc6da9217037a1e1414391f4a42f3cb4234846b0f16485c3bb8e7f1ac60a1c3c24d638eda022407080530ce61e2c0de87791e5a13fc8c480dd1c76425c6c685691e5245f43c68145028e4a8c8f890651ac6312c604878501c21e2c0de90bd1caa386c05e8bff1e223b1a6dac7731e5a11a43b68053225e19cc2358fb70f1606f490b87790eee13fc1bd80e101121e1414391891b6a38ec6c6917d221536d68fa878aa217419495191f5213144be3c0912f22161dc28cfc78d1d26467a885cf2d08d200ec3b6512f8f023edc3b9878b037a485c79687791cfe1dc4234876d00a644bc3c68345221636d43c291e3050e095c3f08251230a3e248a5510b8f163edc3bc8f2d242e44bc3c683450ee619bc0de910b0da236f497a8e28a2171dcc7db80e1092a3cb490b878b037a19bc234876d00a6))) (q (ReplayFast.packedGroup 6 0xdb42cd907a99931adc9384ddf8ef23d246ef4d498ef613cc6db4c77869a1e127dbd0a309b6440c81f8782a01313bc3b8512fa25e40247db526ba4d63eda7fdd12f1ff546567db912f232938ce8978e329fe344bc7f84ef99df23eda779cef31f6d3f668978fd8a43344bc90c4dad9f6e44bc6d64fffa25e3ffa8a8d1511f6d48de91b8c769f033edc8978f809cc7398c7db5209a46e482295acfb7225e4ad2747cfb7225e3a3a955d12f255541d67db912f20e933368978ccd1f6d36566ca8fb69b2344bc6c85157a25e455a979d12f25e5363e8978d8ea5ff44bc97f4da1a25e36826c5cd8b1f6d4a869508fb6a1cb43947db523fa46e48fa949d12f2525366e8978d9aa0b348dc82c5259a4b23eda76ecedd1f6d41ae8358fb6a3ff47fc7db4cb399663eda8d4d1a91f6d459e91b9166a2e345c47db4c85990a3eda8c7d12f231d399e8978e66a00344bc8004fa39f463eda7d6cfad1f6d39de73b8fb69d2f48dc74b4e919d223eda72fce5f1f6d393691b8e4c9c7338e47db4e479c8e3eda647c3891f6d32ae1c88fb6a1eb0e2c7db4dff9bfe3eda841d237210543ae3148fb6a07f0e747db4cf7872a3eda653c3931f6d372e20b8fb6a2130efc7db513188163eda7cac40d1f6d3ebe2188fb69bf710ac7db4f33885e3eda92ec8051f6d3c161d98fb6a3b30eec7db50f188123eda6abc4011f6d3d261fb8fb6a1b30fbc7db505ba46e416a65ccfb70ee61a8c1ce8d4ca4ef06140c08feda54a1dea650ce530f09382e7d28da3139248b47054e2d9c5a1dd49528e2d030a1dd2716ce2d0dc61e2a716cfb7085e38b43b991eb1f661dc2716cfb71c5a49ac1a687849c5b3edc2178e2d23d63ecc3b84e2d9c5a1dcc23087709c5b38b427b87709c5b1dc43378fb71c5a47ac92c87830ee6451485e8ca10dce1b8c8b68dbd1fda4a3c76b8ce924ee1e140ed92529fdb4a243c24ca19f6e10bc3b881871f653c3633792710da63c346508fed1972178c86c8d26a3d71dc462dc4f718b647ac7db90bd0f0a316c7a48d5721e219c40d98583030e06040bd8d3f0eea1ddc8ec8f051fb639d492e86e90de24a847f0878c9e0b3edc62d8f490f0a42f469f927f0f0606cc6ab8e2704fe4764833817b0eee06043ba8583086210ac8ef90f10ce23c14244848b1e663af46008dfb060e3ebc7ca8779226246026fdc78d0de237ec37491089e6705ec3bb8489090a11fc62d8f490f0a42f469f927f0f0606cc6ab8e271c6e476483381810eea43c42c186711e66125c9594f339f6e1e0c2158faf0f1a3ccc3788dfb1b96329c8728cf69e0b48dc7db8c5b1e921e1485e8d3f0366355c713827f1c6e3c148ec906702f61ddc0c0877521e240fc3b68583085e477c33881dd20d243ac8f890f51956323c68b80ad017a354c84186e9254233fc6a48fe11991323e67e8ecb014202f281fcfb70f0a40fc1b9878104be160c8ef90bd18b63d246ab90f10ce206cc0c0817b1a7e45343ba8e770eee419c3738d49191e47fc8778778a07f43c4338818120c211a43ba4f49869a1e1262dcc5b0eea3ab60c192a498b7355c0d981e102f61ddc7da8f08a383043c8e08c5b1b99355e7db90f10ce206cc6de82d305ae1e0c27b8785069a1d9c8c68d5721ee1e040c392a503a6077c3ba8ead085e163c3738f49207e05ec3bb503f9f6a40fc75f4f49a46e43dc64f8775228a34bc9478f4919053ab60c392a50eea43c40ef81d309ee1d9c8c687810ce20b5c3c190f71b7a355c7568785069a0b4c0d9825f02f63f7484a8777233a3afc8348dd10a5215747b0878d1aa63aa478f4ebf8ef211642358fa91d7e1e3462d8fe51e3d37467db923709ee1d9c2c7842b02f61ddc87886710f0a0d340c382d70f06077c8c6878104be42546de86d11ba24a943ba81d31fd63ab40d99069091212147a090e51f7a3ad41fa852121053ef6878867109ee1e143b3918d0f02097c6de8d57069a3ef413f8187254a1dd47ee817b1a7e077c7b08d531a9202f46248f70a33b3edc3bb877509ee43dc7f58551207e13fc215919d1a2633846f54d139f6e44c43598cf11d22153a8cec777233a12246f086f120d211ac68950f18f0a061c95290f102f61dda878c7750ece19bc1a690f1212606cc77884f71f8240fc94c8d8d1f6a48dc3c68779217a1b9c78486e31d023a0c6de82d305ae47bc6158e3704fe1e0c82c876d1b66344c6308c451b9a3bbc67e4d139a2644b2778c7750ece0d3484981b3222e3c247da8fc0a1e343c40bd8776a1e3424c8788ef11eb61e0c16b8cde9de3424c2be91eaa1e31dd40c392a499bf13dc81f92990ef242f43718cde9eb73d6c3c285d904be1e027adc78518460d3484981b31e123ed47e050939f6e06cc2c1857b0f0a0d340c08775212639d412f86e90f02445c6798f0902f61ddc37886f90f1a0c1c9505093a12605ec3bb50938b061e1433781810eea477c2c0857b1a7e35241a681b30dce424c784817b1b7e3d6c877877921e23bc48de8cef0db93d6e7db857b03021dd48ef85810b0634fc3c2866f1a920d340d990bd22061e0c849817b1b7e3c2467986e7086243bc2ea87791eb6415c7aa50939f6e477c21785810b0615ec69f81810eea1e143378d49069a06cc3738c4d1846445c84a91ef1d7a40143c08c0104fe05ec7ee8dbf21263a4c74281d3187e1e346e48cfd18c2) (q (ReplayFast.packedGroup 6 0x1e2c93b86e30ee935666ac92150ee149668ef9258a42b361c8ef9259a4b21e126acce2d006e37743b88d590eea48548ef878504be13dc3378cc318fa0d0c755876d0f1a1ddc7508cc9260249c46a98fa90d5e1b9c9478d0299871dd4371878aa42b361c3b84d5998664a92924c7750dc61e2a619c7710f0a13dc93b87751bba3d4c3c58e2d04ca00dc6068c0b182208a491d8c33030e49248598ee902fe1ddc2a8855d0ef21e346ac8347242a38dc13e8df11986320c04e876d1c8e47642348c3718321b9c8cd91370d123c2a619c18702fe1dc43bb8c33185a37747a9878b09ee492461e91ae9b0f1d9c6c34e779bba42cc8f58d3f0f153ed67da86e30f1637748f5878516fa39dc54686e724ee284c3b392051c5a36dc8258d390aae15044768faf0f1a295472989971dee11648db4fb58dc61e2c6ee91eb1f6a2f7c37392050aae3d7c7c88c9b08b23b9c5df8d7e99371b8c3c58ddd23d648143b38785247638b429e8c9b0eee1e0433a8f870eda4674373906322c23a246469035260233bc7ed8ce91a0533be6778ff2993715449024ef794aa39dc5be8781151a284c3b890631dee19d46468c9b11da41841bc91b7193213fc2a89033213a355c93351b7a352432497f8d9715b61e0472b8777145e46848038d43202e363c4d089bd21a64b1c5138a211fea39947cf901d1ff24b3c86191b51aaa46dc8118f7f15a2315458092d91efa48a42638d02a36f46a486492ff1b1e26848148a1d1c164bcc6da92a71bf227247f84e779bf6155484e518b89e6462a63ed19d254a37328cad195234f469c3bb4dcd8eea1e148ef84f70cde373463e87831cee1e341a192631f0e1e0273bd1ab17be46745e98ddd217a1e146e691eb240a155c3bc92d118fa1e0c16b8c79228206a4708830d1b9e44f43ba8e771eca3ba48db8a5716121d9c88087771f7219bc27b84690dd21b9c5098a8d1e6623b45be8faf23be265c9008fd323a645346f9878115ba3a4c12f8ea10452450c94293010f823c3485581071bce3b44084868d03ce27247188c0520923b54614805122de441c7078c27182e24146be8d909e1b19bc6f08f0d23f1383e4cb81071bce383c084878f0d1a33b48838c2713922bcc6b68905252608646be90cb1ad131f66e6866f09ee1d9c3ba86e71cee1e147e991d3229a1e0463e834321fa43da6e6cddd23d6481477487751cee3d943b391d90dd21e1471b828304fe1e0c67b90830a7e1de40d491711d660c1c3c6866f09ee1dd43738e7723a63a4c87b4c7d8f0a097c8ef904d24c63af463e4e0b9fee382a8e0cdad177e35fa833cfdf0ee14b8e6de87850da230ac75d9211186e4b8a7efd1011bba47ac27b866f187a48147d98fdf1a723ba48ef87790f0a06a413a8eab04fe1b8c83382d3222e47bc6158781242236e412f8eef1802048c0948113021a47046e6829d1a123d3a880d10124ee1b8c3ba51019c8213dc3b84e419bba47ac6b28e191c824402968c30706863a026eecddd0ee13aae1a1834d187a1e326eecddd0eee3aac3b9869b0d1a19bc93b92d10ee937763b98eab0d461e0c34f878b0f0a0a0c6de8ddd1f4608a434d868d09e6097c3b890d50ece495c91d92631ab248e433791150f1a30f46db8faf1d161dd46dc84612602417483492650dd2354c81a8c8d0dda459479b8edb0b5248dc7868d710a36147486e90e11a4e32b46bb50d58ece38b291bccaf196248dc69390d51d8537763b892770ece284c4e387731d561a6c3469197132e4ae46c18a251cae1dd43c0867325a228bc7fa9011234213cc2308ddd11da362497f898b134226f47cd8a211cca403469090631abe3dec1bc8f030eda2b6c5be87850d461e0c34f8bdf0f16495c5e9817b151a36dc7178ff91bf6430c85e86e9199a0d0c722878d1f26450452b8ccf1f2240746ca92cf1a8646d49798d551fee3e9450e9029239e3dfc5688c551602323c5b691110552024c7284c8f95b61e043b98eed1efa323c9324ccda17a284c3ba87731d561a8c3c1869f0f161e141418b7d0d361a348cb8bdf177e36f44e3922318f2373c3bc85570f1a3d7c7298f91199a35fc5db8bb51dce1b0c6424de38cbe378a755ceab0ee140ae8158e931e7e3a628b6cdcf21313aae3b984f31d561184373916c9f6b2f4c8cec70b24ad3a663c081e9007608a412f8e989d5749dc3ba5129a2521dea92cc28324c531f663e8db09c6b41d47d28a1d20523a3c7bf8bbf1dda35fc68191e52569495e7a9877309e6495c0c390b2a4af495c7a98e3524b21e0c3b987851d5609841a591df209a13cc8ce817f0eee1dc47da924d25a938d67a9877324ee1dd42308770a4af3d4c3b981871a913a8e87c8ea298873ba481c87771f6a310c92b4f53a3d63d4c7d987709ea747ac716919d24ee1dd48ef878506963d4c3b88e350faa13dc8c68d651c423f7c96f87811dd21de46e0876d23b23be473b90bd1d6a44047e18e370192420a6e0c78504c21e3472d87791b823b2c60f4e359ea61dc48f58e3509ee34e271ac7850ee23d4c1a591eb233a1de40d490bd20ce13dc7ef4f5382fe1dda60fc7790f1a0c1c3c28d9d183e3d4c71a51c3a3861b628ced2770dc61dd26e0c78d06960a546e04c838f0a48447ba8f11013a00d405e51af8f1a477c8d74ebf9bfa07746db4ec99d9600d49804dcf9b9e3b243c550ef8f02) (ReplayFast.packedGroup 6 0x3f6c12f91331f7d43e66fe877b1bba49dc3ba90f90f0a09d485e86e31d0143e63bd830521f21e343ae90b2a34f3d0c8d35195a222265c8ca8f809a4b34943ba4da59aa6451405e4ddb8f0646e4230903f1bb5411e6ef854f0352411a8d5d1ab18fa1e2a793cf270ee13fde72b8ff71b4a288480990111f4a287480a92ca9c1b1dc47068c33254a1dd2619cc33014a1ddc371876709ee330c3c54c339c1a1d9c61987810cda37743b884f71cee3ba46078c1918261dd46a98e150e1e1b8c85e85210a4637843c5921520c647ac3bb81091b0e42ac6ab8e470f0a30443c68ccf0aae38e43bc8d191f09304627b8ddd0f161e143c09117217a3a0c1a18e1b02ae1de47da90991b9e487c1538e70a42b1e2c3ba855d2429385670a923b0f09303e7068c330f0200d43b68fd3254a1dd2609c7710ece13dc6ee8c190eea304c6db91eb0dc61e2a609cc13181e30446058c330f0230643ba8fd325ba284c3b88e0d0ece13dc73b8ee9132e320c3368adb0af61e149248777145e300c723825b0dc639d43748bdf1bc244446c4878d2236155c3bc8fff021226048558f931a7a3baa7ffc7711cee265c4c190631f2634f623089c89b1330cc56d87711c1a1d9c27b8e770af62a3460c8a131c5a23b46418d8925fe265c6cb8c13181e304460587810eea3f4c96e8d3d1b1e26844de92c7144a395c9248a2f1fea404480b87851806391c12d82551dba399c7fb8da5144239948068ff921861ba488886e317be39d485e91df1c2a1ddc5be876d0dce3ba45e98ddd1d061d2470d8f5f1a2200347c88fff0212260c8318e7f08b211847398e6f1dce27243c191e70bb2410465e91c119fd3ffe6888a130ece38b44768d8925fe365c69e8d8f134226f49638a25145e3fd47338ff71b4a2884732900d1ff237843ba86e90eee1b9c27b8ddd130242ac7ff81571eca368c3bc8a551a5e3d8c50e91ad1f6a407473f89c920523b9c4d792cf1ce63a3c7fd912f236a1e0c5838f7f1f1e36648ad8c5515a22bf457f8fe6a4931dd43b384f72492386485e8fdf0f19300e6098c0f1822302c619878118321dd47e992dd1c1a320c56d8c03016e1dd43b3877109ee39dc374866d21822f7c3c58981145e1ddc3c28fd30eda024c040915923be1b9c50989971be2378438792550f1a446c7c989c908c23dec94785a71db1495617992549be31dd43b384f71cee3ba4374866d21822f7c3c5857b151a284c71688ed1b124bfc6cb8d3d1b1e26844de92c7144a395c5178ff52022405c6ee898120ea36945108e65201a3fe4861878522b22df48ef86e717a642ac7b28d2f08b2118477389c91f4a3fa450e92cf20523a3c7bf8c551f263bec1a18df11a1a1e0c5838e350e961b4a71acee71ebe38d47c84f938af62a3471688ed1b124bfc6cb8d3d1b1e26844de92c7144a3fd46ee90751b4a2884732900d1ff23fa496791b51f4a28748148e8f1efe315458092f316fa2f4c3c68f93199e155c7c88d950ef2295c975913d1ff636648c790e31f1d4306371877498071dc4706876709ee39dc2bd8a8d1832284c71688ed1906362497f89971b2e304c6078c11181630cc3c087751fa64b7469e8d8f134226f49638a251cae28bc7fa9011202e1ddc3c2876d012602048ac8b7d17a62b6c6ee8c0302122b0c4c19063218241d42308da5139228847d28e65143a40347f490291ff24b3c7478acf1efe2b9496c80b70dc61ddc8ef878b17be45043c28e2b24a930669528e0d9c1a061c6c387709c1b1dc40c3920524ee37743ba85791ea642426acd2b51afd30ce6198d59212133263b884f70cde43dc70c8cc90d5e1b9c3bb8d032602354c9474d599ab21d9c7068e7f18321e1412f8f3323be49dc01b87830ee213dc33790f720d24be46738ebd1b624a5434591211bd24a3c3bb8ec99aa64c02706ce0d0ee1308e6e78cf30fde384a706cd590f0638346118ebd09ee19bc97c90f69c1b306463e876d0f0a097c79991df1bba47ac27b92051c1a1de42ab8d390f1a1ddc72d8ec89c1b35643c1866f09ee43dc97c8ebd1b621a2c94a919718321e147068fc9139237748f5920518fa1db412f8f3323be06a47ec91150aae34e4626878d0eee3b2676487c1186d3f666ee913d19063ccc4768d8925fe304c6078c1118164b7469e8d8f24ee284c69b89bb1f3628847ec92bd144a404c0d48d590f0634147d78dfb09ee43dc64f90e70eda1e1412f8b7d23be47ac5468e57006e30cc5838c0d1e4a295c80f90171f3e40747fc92cf15a646d4567900b15fe367c70e8e4726022ffc3bb8e6f0aba3aac0f6878d24d2310a70ed2771426362497f8d3d1b1e4bcc4d189b71f4a28745ef8ddd1ea62f4c8f58a8d0102024c6619159145e40a44cb9023256a44bc7bf91411d621d2c70e52f9986637748f592050cde13dc60c8c7d0eda49dc97c8d53242e116494752f98f0a097c79991df006e4be27e4c66f1ab21e0c27b90f7186637748f59205183231f43b6878504be3ccc7d78dfb23be00dc6828461207e1a8c7e484db1d7a328c259921725f3391c980809d0eee3c7c97c5217a42e1b9c87e4c199bba47ac6c38770a42f02d490b4c3783fa38aa88fd091217a3f7a650cca1223e1e32641c8d3014e2352661cddd23d6386485e9215a0ce1e32619d2770ee935663b38ddd1ab247ac3c586e318664a943ba4d599ab2)))) (q (q (ReplayFast.packedGroup 6 0x97c3c091ff217a3a0c70d92351bee3dfc62a8b011b3e1b9c688912515f64aa46c08e572022405c8058ad115b62f7c5e992d91702486c6ff8ddb13923bbc7af8f911dda3ac4953912ea4372f4c37c921b0e1e2b2c3ad8ae11ebe2bdc7ce8f90a24b1e0427f8af315e244148f291250b6a33fc819912719c243bc1bc85650ace1e4296ccc5525b23b848f04e7d9c0605ec3bb508b8f16380c1a690bd24fd333e3c58e03069a1e0c85e927ea4871e2c701834d24861e0c85e927ea4871ba4921878b1c060d346678b07217a49fa921d20b0f16380c0d9834d18b607047b582ab217a4b42667ce610f16380c0d9834d18b649dc3738ccf184638a41558f6b0fb636343bb92a109fe47fc37c924321161db473e90531dfd333e3738e0318b63984905878b03660d346de8ccf204a3f6c9278e0318b61ddc27f8c951f5a44a46c691531cb246f465f926f04be1e0483d8499256d32567018c5b1a0636348944d038eee13fc93391bc999f09845e98bdf249e380c62d8e612416333c7af8f910f160b4c3739155177e35fc8d38dc724ee284c52a8e53235206cc1a68a8f02f61ddc51684ff23fe1bdc37c8fad2252363493390a72302340c2588c951a4a27246038b7d11da265c6c94ccf9fb61d6c38786f102f61dda905c78d1c0609847ed924f0eb61c3c378817b0eed40be8a28e969ddf380c1308fdb249e1d6c38786f102f61dda730ce610f1a380c130924f1fb61d6c38786f102f61dda730ce030f160d343bc8c5b217a39840d981c1060e49f496882ab1ed6048c7778e1a98b7377462d86e30f15380e3bd8ddd0dc61e2c12f8781222e380c1a1902f0ef206a41838f08a05f380c3bd8ddd04c2493c371878b205e097c3c09117217a14847f0920b0eba155c6678ddf1c71482e3bd84f70ef637749278fdb0dc61e2c817825f0f02445c70190bd1fc214841a192050ece361c7da920b1aae45b49034fe18f1606a47f04e039c0627243bd8ddd04c2493c7ed86e30f1640bc8a2825f0f02445c12a825b1dba3c148848ca123b21db4476878d0eba14843878ccf0de238e43bb8d19234233f491a8ffb1c8a155c7d687231f02411a7fdca8d0ef6377493b8a13132e1de489e8a5717be2f4c5be8ffb2281380e817825f0f02096c12a877b249e09847ed846109e6380c3c68e1925ae330c3ae87772262355c7ca86e70ef21c3c73b8ccf1bca37843a387411c7234648408cfd2072055c8558d5b19f633b426d4e038ef63774371878b04be1e0488b83431c061de40d483071e11380e85e877b0dc61e2c701876720cd380e3bd84f304c2330c9278fdb0dc61e2c1a184611bba40bc12f8781222e1ddc7018d490dce39dc6748fbf1aae14846fc92071b9e0c1c84c5207a4460a9c9034e038ece1dea817cfdb04c2493c3bd902f24ee097c3c086e70ece13dc2ec870f1e4e380a817c77b1bba493c1308fdb0dc61e2c93b902f23561db412f8adb0f02096c12a86e714262f7c3c18283245a1da41a18e45055a0aa48fc90bd0f1a1de497386e916da440488d9191035213dc3bb8a2f1dd238448d0830d19fa40e491a81571b4e3ffa916d24f04c23f6c3bd86e30f161e0c1418b09205e2df46ee927723561db47d78dfb245a095412d8edd21924bfc12f8781222e2b6c47686e71426395c5ef8a8d17a648143b384f724921c3c85e8777145e1ba4714922318f23a8c8d09111245e43cc3bc8cfd1a86265c7939007181e3ed42ab8d11246a363c6cb89a1202e26bc7af8e6713764af48698e0b1f2228945108a1d1fea39948148f9f203a408c7fc92cf1efe402c62a8bbf1c0635fc75e91e125b24bbc780502f9b0e1dea916c77b0ece38b2927c67504be1e02861ce65202a28b450e91a120ea3e92805d00b2186493c569502582f61dea8bcd17923421dda810d03f24113e0685e8f809bef399c86492ff1e56363c4d08e0b143a40a46fb90211392409491684610dce40fc81791972001403e80e900f14ae40a47058a1c9f031dec7c092a525961e2c3718774a59749dc3ba86e30ee21dec6ee8dfd24ee1dd43c292cb0f1a330c3bc81a922061e0c3ae8e7725ae3ccc8ef8c330eda412c3c0867521ee1d147d48e7522c233226dcc6e92221412e6fe877b1bba49dc965878d19861de43c28c330eda06a4881878304be00ec87cc77b0eea4b5c79991df0eba33247d49270a5974b2c3bb8dfd0ef6377493b87750f0a43e482581a90ece0c1c0e58fe125a238b46db8e771e7a36f48bb827f0f0240e412f8db91c8e1dc4619866f1e8e1db4971874b1d21412e3b892cb0eee1dec7c087671c5a468493b8dfd1b6e3ebc3bc904b23ee3cf45df8bd317be330c7af8f9114aa1e1472990f9186619bc3b689971faa35fc6338e9122c200ec8f887811a1a33ac3684e918cde1e143ba87c12602369476592c9235a3aec36986e71d09319e3bd8c330ece38b447691a91bfa1dd45be8785142643e46ee8a8d04be386c7da9235135e3fec4e4812f08c2494c7db4fd58ece38b43bb866f0eea39dc5db8bb50d6a1b0c35d918122c23f548348c670f823a446078d531b4a367489986e70a42356c60890aa981f1dd48d686e71dcd330e3ae85571ced30ce8d587671d7d4b2e6fe877b1c321e343b390678ef649dc83387749f031dec7c0878b0ece495a7c0d2770dc61dd287cd2770eea43e4371878aa267) (q (ReplayFast.packedGroup 6 0x3c9a775c34b06862f4c8a086e317bd48fe91f92770ee93d867b08eeb0ef63ba490287709dd71f6c7b0cf6102f61dec756c78b1d161b8c3ba4f618f0a05ec3bd92770eea3d847568eeb195a32c46ff8d330eda41648d587709a671dec14192770eea377416b8d330ef206a47144d338ef649dc3ba8d190ece34cc8ef92590f021dc433a85d918b6481427b855725661e346f98e909a671dec3b391d89d5b3ab40bd877b24ee1dd43c283430f1a1dc427b866f18b649cc83f90f89d5b1e2c3718ead0ef63a2c3ba4ead8f161b8c756878b0dc634ca775ceeb24ee1dd2775cf61195a32c46ff91451dd63d2492e902f21061dcc3bd85c50f0a34fc3b4834d1b1534fe3bd8d3f217a49fa775cf611dd61e3474a877b18ee45443b9903f0d463adc3b84c7798ee1e2c3898e62a2a33bac3c687851d2a1dec69f90bd24fd3a563af8e2c9dd71de47758ddd1c5a1da474a87849dd73bac371878a9dd71dec3bc9145195a32c46ff8ca9060e06847758773207e420c8a88f991d6605647b187709dd71dec1a2877903420c1c16b8f089ec33d840bd877a9ec33d8477591df1cee361c3b84f619dd64aec73b8a8d1ec249dc5098e570ee642cc583910519623db486492ff195232843b38e2d11da46846a18d8f204234dc4de8d831f36289451090132022405c5be8771132e48146e281a90ef229542a88f9f145e3fe47328fe920164b3c95a91e1130626046da8f7f0216408c7f889af25a626b26e2ccad196237fc6e292bb1dd639dc3b38e2d0f0a47643b88c7d0eda316c4cb8b7d23221e341a19281151a3d8493b8a1321663db486492ff11da46846a18d8f1a6e360c5128e57204226f47cd8a212026404480b8773160e44146548ca11aae447c3738de5145e0c1c84a8e651fd21de48068d2b1e92402c84192b520d603f48d34d579b8a4aec7758e770ece38b43c291d90ee231f43b68c5b09ee354c980852322c137966e28eeb1cee46443c683430ece2a347b09277142642cc7b690c925fe38b447691a11a86363c69b8d83144a395c81089bd1f3628848099011202e1dcc5839105196232a4650911f0dce28bc7328fe9201a34ac80592b5234e0b4c78451d99f661dc2940cf8106861e128c8d19102f61dea67bccad196237fc7a48cf6a3233d84775927714261dcc8598b07220a3db486492ff1cee1d7c71688ed2342350c6c79021151a3db486492ff1b1e34dc6c18a251cae26f47cd8a212026404480b8cb1195232843b891910aae15745be877914ae28bc89e8f9f1cca3fa47f88ff9250133de67b91d92105371693b87749dd73bac6e281750ee934ce69987749b8b1b8c3c54ead9d5a1dd2775c77b1dd63a2c3ba4eeb8dc61e2a817cf33205d3d867b0817b0ef6377473692770ee93d867b087849fe31dc44cb8ff0a043265c4d04f619ec21dd47458f610eea05d43bd525da07e32b46588dff195249748104f61a07e32b46588dff20b6420c8ef8d53228a1dc462d93011be63d040bd877a9e831dc42798f40a16732b46588dff138e272481f90b31ec213cc91f8e6d20b6420c8ef8d530f0a1dc42308c5b260219bc83f4e6d9e921de46548cad22a239b40d4877909e63bac0e58dc51bc93bae3b8817b09e63bac6ab87671b6d3bae230877909e640fc77590b10d4638227b0c17b0ef5497692e9082a16749dc3ba51eba3d642cc80487db1b1a1dc493b87750eee13fc8b186e71bf21ba469f90bd08c23d846f590a71e9243c466084db23ae1e12853cd8d0a9e429c3909182a16747ac3bd84f31dd21d9c85951eba3d644a28ebcdbd23ae49428f5c7671c5a49dc3ba84f30ee237748bb878b23d636dc69c8e430cde477c8d587770f1a1e147bd876d251237cc72d8e90a2ef49dc37187749cef47ac6ee4cd799ae117466e519d8ece467493b87750dce1b8c85e84f31bba49dc73b92150eee45dc33691eb1a92477c7748e2d0f0a1dd43b88f8d1ef6118462d876d1be6418c68693011aa63c9c7cb878d1cb63f8474887789f2f13cc6ee8cc31d261de47cb81a924a546766ee91eb1a92477c71692770eea1b8c27987850dce467485e87ef0686462c720878d0cda1e0c3bb87711f1a3dec62d876d1be64c046a98f2720563b6476b85a7221d33a693b8a129e8319bc7bd5005934226f2713c34d1c4e36f480286d0a0cb1dc483291270d623d0262dc6e318b54a263718c5a9fb71f6c7b54da1932e368262dd20b0ee61184701878b069a13bc62d8cb90f063f6c0b592889fb7380c7ed875b0f1a1e2c9058ce918b6388c668877309de0d347d092231b9e097c845878119aa46e2668ce0302f61dda62dce0318b605ec3bb4c5ba4161dcc23084ef18b6334466a924f2065316e905877308c213bc6de8d4d207e1e0c7ed875b0f1a380c62d8779217a3a1a62dd20b0ee6118427786e722193f6e3c5920b19d21dcc2778461249e1b9c7ed8dbd2386428a674c773050637643c186a31d6d3f6e1308fdb217a1b9c905877309de1184701878b069a389c91181a11b9e33a4845c77924ee1dcc277846119ba443476b91ad0a0e43c48988dcb22cd482e5be920b1ca6422c5838fdb04c2493c7018c5b151e39848d490c925fe490c4cb8d971cfa3d0c4c589a1137a4b1c8698a2724ee284c510901301764aec5168e65201a3fe4374825b1ece23b46a192f3201e4b3c8da8ccf1bfa) (ReplayFast.packedGroup 6 0x1de43c2878b24d61da4374875b24a61e3493e81c1060e385c71b8dd904fe35347048133215e3dcc8b8905a99731b8c3c58cb923261e0a65cd23f197211843b85193a32611843b851939e961e14141923f0e0e1da437380eb24c605ec3c087772326312c34690a2a26341cc32f86f70e1d375e34692771dae375c66b9131244d33c67a5834d0f09491e7a58735248e06cc3c54f4da0e62f4a66dc6cf19b535267228f4b1a920d1495d87771e9a11643379181224233c43688f3122fa392c9504f4d9e96116433790f71e9a45f424a91210dee454a922cead0eee1bc48f99244a54336349504f359e9636340df8fcd1e6a36fc3738e929cef39145474f4b9c8a1dea68ed29d1a3a3d2a722c7671c894a96141878498db1de452b913d18d939168398e450dc64a943ba4e458ee239143bb878b24ee39dc85e9215240939163c58e450ef249ac6ee92770eea1ba43738e7717be41cc7f691df0f0a3e0467490bd1c5a38348d093011be64a0c3b884f718b648146e69281242a1db43c08adb145e41fc01c8eb91aa6445c4cb8f271cfe47a483789c91f4e3f8477f8ee700421e0c3c6810d1af2176489c91071f261b743459196a60349dc7f693010eda46ac3b853018ee21e2c72287791bba49dc3ba8bdf20e62f4c7f691df0f0a42f471684f70cde316c9808d5301260204741878d21f21fbc8a090bd0f1649dc27b8e77240a48543378e450ef21dd437391eb16fa1e144cb8f271d2647ba87ccddd1c5a42f47f691df1c8a1de427b866f0f0a1e2c93b877518b64c0404980811d061e349358e77220643e43c14e838f161e141a18e831fc230ac9084e459bba1e2c93b87751cee3fb48ef8785217a38b43b884f718b648147228dcd198634e4774876d0f1a1ddc7418e910f1639dc3b884f71a721ddc756907319861e347f68ddd24ee1e1472292050eea316c33786e923be42f46f98fdd20fe1e047da851f222e34347f08f771a22436484c8dcf1d0209fc92a8efb243d354e6a9852320fe4c027f6d0731fda4a943ba4fed9fda39dc7d98770a5033f7493b87749f0341cc7c0866f0ee13e067c08dfd0f0a4a043bc91151fda4a943ba5281a5024a943ba528197a607743718fed17be4a048a081dd1fda4a043c69277217a37f46b286e3242a1ddc3c28f81222a1fbc3738b7d151a3cf475f8e2d0ee2265c6e68c5b0eda47bc7d48e9320fe3b2479351ef9fda49ac3748ce91c5a37748f786d321ee384c75e87831f5643ec97380590f023abc8ce8db91de6272490c4e979f5a3a5a83ad0751b59365e6cb8d83144a3fd48098a2f14423d0c7cd898b2009495e71b8e4ca5d337f479892e90da541ce83981870ef541ce839876724ad41ce93b8fed0ee947ae5468e77151d3e060ee8f80a4d706840d48ddd0ef5427e3b88c5b24ee1dd2725c77b0342392a7b3d1a11ece1dda6fccdf91dae427a91fd23f24d535260d681b31a921dd291fd23f0ed21d9c3b0877b0f1606cc8f5526b8f0a48fc93b87751a9249ac839917703661dec27990bb1b6e48ec6b28cc30eee3ba43c687711e8246ac62d8df30eda396c74851779a9247ac839c34d0ef613cc88a526b8eea352491f926b03660d348f5523f8ee248fc7c087690ef641cc2ab878d250245dc3c5523fa47e49dc3ba523f8dc61e2c91f834d0f0948fe37186e7217a1dc4230866f025e37f43c292531f6e312c0bd877699b7197c3658cdaa57739dc95d4ead9d5a48fc7a9925702fa1dea756cead0ee637fc7a98e6d0ef649dc7b68e8b0f0a3a843b68dcd0ee13a2e91f8e6d1f661dc27b6ce6d0ef63db43bc8e8b0f1a330c27b87709d171e147458e0318b61dc2701ce8b1cda1dec3c08e031fa61db2701c7851ea60d0c6ff87830506380c736877b1c3e3ab43b982d71d16488c6e78f6d0ef23d243c0866d23be48fc7168f750ee24c0427b8fb51dc641fa7b6cf531bfe1e0c3c28e8b1d5a1dcc16b81a91eda0c1c1a18f089edb39b45468f531d5a1dcc3bd9277142627247b690c925fe48fc71691a111da350c6c78d371b06289472b9021137a3e6c51090132022405c89e89b71f4a287480a900d1ff2402c0d48e031f5e37ec6ff87830f0a0a0c5be8adb0f023a2c5e982d7161242f43718c231c52384c8808bdf145e45047f49029259e46d452b8e450ee146d68da8d550f1a38b44768cb1195232847b690231b363dfc5628ac323c216845798af1198a16fc94d903721e63c1a701ce6d0ef648fc6db84f70ee139b63c28f531d5a1dcc0d98dff0f060b5c745834d050638a291fc76702f61dea7a9ce8b1a931b8c3c54fed8dc61e2a756c17b0ef63ab47f6817b0ef61e146ee8dff0ece35243b891ab0eda3a848ce87809d171dd47f6c17502f23fb26ffc7851bfe05ec3bd4dff9bfe3a2c3c54dff995a32c46ff8f53207e48fc6ee8e7724ee1dd4736905b2106477c6a98e0326063d02745cf53195a32c46ff903f247e13cc6ee87651d161dd4736923b2106354c3b88f4118b64c0a7a9c17b0ef63d4c74587749ea73d4c8484e039c061dc27a9c17b0ef63d4c3b391d89ea71dcc0bd877b0ece3d4c5e98f3323be3d8493b87751dd634643b884f71b9a380c902876d1dd21dc433787c10eea43dc6ce869d102a1a645ef92b3228237cc3a58da526024b247938e849b3b1dc433790f70eea3c6436887811d7a3f746ce92171b4a))) (q (q (ReplayFast.packedGroup 6 0x33a465c89c92352432497f8c751b06289472b87730dc61e2c3c2834d0ee2265c6cb9011202e3d0c4c589a1137a434c5108e65201a3fe48058e53217a06cc92f866f24ee47fc27f8cb12416440c583878316fa1ba43738e271c6e09fc91a8f2b25e6488457991e51bd240cc67e92bb2302393489886f71976421267ec5c10b861b4291acf4b0f0a0d3491a8c0719fa345c75d8e5f19fe1b449598e0508b24aec63d91dd210932c67228e771e9646a486492ff19721dcc37190730f0a1e2c1a68771241606cc85e9103160e1e0c5be89c90dd21b9c6748e5724ee32c46568d191d5a3d248828cf719421ddc51680eb09fe31d47a18d83131628947fa9011202e482465590f521d6491c8b08d2f235a2efc9398ee70cde1e347af8e2721ee39ec78b827f1d0a3dac6bf8997134226f48698a211cca40347fc900b24424bcc79592351df633f483c90a91d760c1c93a8de125d24acc6a490970ace42146328c9ca48f3d2c73b90eb19d232e44e491a921924bfc756877718ea360c5128a2d0ee61b8c3c590730f0a0d343b88f43131606cc85e91030f0603ac3748cb1194233dc8828b0716fa1b9c923872318461e347af82d31e2e2efc78c91551b8e35fc3378c2b0f022b744dd8f1f246a3cac71992f3132e3fda875cf4b1cee41cc65c87730f0a1b8c3c5834d036642f488187831d5a28b43bb86e91962328467b91a921924bfc583877116fa27243738ce90e0e1bfc87587230e4e308c3c68f5f1bd246f41698f170a862efc8aa8dc71afe29544cb906922ae460468e8f2aa1d739147a58e770dfe1c1c9048ce9197227248d490c925fe3ab43bb8c751b06289472b8a2d1fea404480b87730dc61e2c8398785069a1dc47a1898b09fe06cc85e91030f0633dc3b690eb01d61ba46588ca1220a3d249058b0716fa1b9c93b8bbf25561d6c8d68c0f0f1a3d7c73d8f171ed635fc0a38145132e26844de90d3144239948068ff9201648849798f2b180e35e4008800f1e223b1c6008ebd1d2e1b5c6de868b2242170c7848e3b1bd2449c84085670aca41f46318ca521c93a5e7228f4b1cee1b8c3c5907319721dcc3c2834d0ee2482c0d990bd22061e0c0758ead0eee3d2467b876d24121d6c3c68e7b1ed605148d48f430dd232c46509105139233a45df92772556303c7af8f171afe265c86492ff18ea360c5128e57145a3fd48089017131626844de90d3144239948068ff920162df4583922125e63cac6bc8c07001e051c0088f111d8e09fc6568e97235a1c1c87a8cab09fe1b9c74290791ece49d495a856711da0fac83252ab9e9639dc65c8ead0eee41cc3b987850dc61e2c1a681b3217a440c3c190eb01d62efc3838ce9139246a486492ff18ea360c5128e57145a3fd480890170ee23d0c3748cb119423d249058b7d0dce451429188ed132e41a4819848b08fe16dc9539081255640347fc900b25624abc773878d1ebe0a7c78b8ec71afe09fc7b39074a5633d2c3b986e30f161e141a681b3217a440c9588782a4133d2c7228ead0eee32e43b986e30f161e141a681b3217a440c3c18cf721d63d246568cb10ee21ba437392092106451429190c322c21c1c83490612066122463785b7210232048e8844121b6461c9588f3aa1873d2c7a48cb90ee61b8c3c58785069a06cc85e91030f0643ac84187710a463ab43bb86e70e4e19bc81951619e9639dc6748cb9139246a486492ff1d5a1ddc63a8d83144a395c5168ff52022405c8a2877311da1b8c83987850f160d343b8920b036642f4881878301d633dc3b6852322c2265c7a1898b134226f48698a21218640347fc900b1b4a1ba46588ca1220a2c1c5be86e71cd63d7c78b8bbf0cde389c834827f08fe3d9c7738d589cd73ab43bb84ff1e9234643c2878b0ad21bc47359203198e09fc9684cb98dce32e4678923f1a9a1e346538cd71d263b6475687231a1e1dda76ccca719e248fc6a6878d19ae1b9c65c8ed919b63a4c87b87831bf241cc376870f0dc61e2c93b8e171e9636146fa4ca79e9633c465392770dd21b8c3c58cb91a9a1e3481f87830f0a0d343bb8ead0ee241cc230866f1e0a37d497b4ca7997235343c686f10f0a40fc3c18ca70eda41cc88e870f0ce219b474c511d9e961b9c65c8cf11a9a13fc3c685690de2331c371878b0f0a0d3493b8e171be9331e3c68ead1e92331c391911d22f535366a684610ee1495e68b925724d935367a5927719e23c146a6910d1d0e1b8c3c58345247e32e43749073217a1a8c3c18c41252233fc6f18cdd1bae3b5c28392271b9643c48b38dcf254a39c2948cc4119e248fc65c86e720e63ab4948877698833d2c371878b068a353435187830d1a33c437392770e1a37d475690330eed37d67828785050637d2782cf05188137d67a58df5244a498c3c04d4d8dc633c465c87851e9648fc6a6903f0f061e2c1a2909f050644d482692251e954436678923f19721b9c6de910d2146197c8e14e879e9633c491f86e3217a385c93e8e871b7a1e0c81f8d4c99e33d2c371878b217a1de49358e1719e20d1493e81c11d0e36f43c1903f1a9a04cc6ec4cf199e21e3465c8f4b20e605ec3bb86f11e5e1c3a678ccf10ef2385c371878b24d632e437390bd0e1a1e1492991c31f6d3766722912899e31b8c678878a9c2f11843b84cb9997211843b84cb99e96391485e86e31972) (ReplayFast.packedGroup 5 0x467c797870ea33f44a43bb86e70dc61e2c65c919f09fe1bc42b48f711966340a8cfcf4b1c8a1ddc2b486f10eb637f43c2834d0ee2392c8f9919f237d340e3bb86f10ad2340c3b851299e9632e4371878b225206cc3b984ef0ee144a665c90091e9639dc3c69129038a1ddc0e087792352432497f8c7509fe28b452a8d8d20e63d7c78b86e30f160d145df8cb90dd21b9c93b8ce9217a1dcc4e487711b061e145be84fb09d23d0c8b18a252206394c9538ff50f062c1c7cf8ff922aa35fc6578fad24ce460469288ed1b4132be73b8a2d0eee46a486492ff18ea360c5128ff51f3e3fe47a18caf195a44ac4768da0a2ab3d2c371878b068a1b9c5da9155066a0b4c78451299e963914371878b0f1a0d1465c8dfd225132e67a58cb902f61dda65ccf4b19721dcc371878b20e61e141a687710cde2efc7138779217a06cc8818b070f06272437486e719d249cc3c68f5f1ca649f49688f1705a609fc8aa8ef31afe395c0bd8a2c9caf39dc4cb87711e86432497f898b1342395c52b8779227a3514512901f202e4ae44dd8f9b1442404c7cf8ff920162df4732901d259e455c7958c6d1efe47848f2915f1a3a45fa939c66f24e6338c9384e279c4e3d2c0bd87769c4f32e43b986e320e61e143b8866f1c4e482c3738bbf21ee1d6c7af8f17181e45142918d53206632c489f4c0f9e9641cc93b877121ee1d6c7af8f17177e303c6bf817b19633d2c73b8cb90ee61e143ad878d1ca61bfc371878b069a1dc43378ce92352432497f8c751e86262c93b86e9036632c485e91030f06389c4cb89a1137a434c51089c91b06289472b8d972022405c9058e5d23fe1db427f9179160e2df43738a2d1cca40347fc900b1fd223b495a8af315e247942da8de9224e46f484291f10ace15946a88c6521ca02f492b8eca9fd3391473b8f4b19d227248d490c925fe31d46c18a251cae1dcc371878b0f0a0d343b892770dd206cc85e91030f06389c4cb8d972022405c7a1898b134226f48698a21145a39948068ff920163fa4967878d1ca647fc3b684ff160e2df43738f151a9e39647b8848b1bd23dac95391e5028e05144db91e124423e947bf92f3143a3cac814929d180e35e48118011001e2954788927d060e317a87bcf4b19721dcc371878b0f0a0d340d990bd22061e0c3b8866f21ee1b9c65d878d24e6338a65dcf4b177e1ba48398cb90ee61e14371878b069a06cc85e91030f06389c658877124ee32ec72f8e3924e64aec6078f5f145a3c5c92f8d7e99773d2c5df90730f0a1dc43378e2709fe1b9c37c870f197605ec7b89085145a15a423f925f1ebe3b9c6854e2781d63d2a92fce771e96)) (q (ReplayFast.packedGroup 2 0x44a43ad8cb91bfa2f7c37486e720e633a485e90090ee627247b4913d0f0a2df43c1834d1fb61dc47258f6b145a19bc79a91411b1a3f343878cf3250e47d48f9924505a63d1413f91791bda23b48ca519f9e9605ec8cf4f699e961e2c0d982d70f0a0d347b4519fa33e1f147a5519f8eee44a4378875b20e6) (ReplayFast.packedGroup 1 0x3d2c3ba8e4519253d2e7a58f4d01d61e127a6ce451e9a3d2c73b86e30f16467c3bc926b14ae))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x222000100000000110000000000000000010000000000000200010002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x222000100000000110000000000000000010000000000000200010002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x222000100000000110000000000000000010000000000000200010002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 40, 57, 112, 184, 188, 224, 241, 245, 249] 0x222000100000000110000000000000000010000000000000200010002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 20 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 19 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 28 ≠ false
    have hv : Q7.OrbitH7.ext p d 28 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 56 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 55 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 92 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 112 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 120 ≠ false
    have hv : Q7.OrbitH7.ext p d 120 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 122 ≠ false
    have hv : Q7.OrbitH7.ext p d 122 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 57) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 124 ≠ false
    have hv : Q7.OrbitH7.ext p d 124 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
