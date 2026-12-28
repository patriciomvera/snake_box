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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0xb956b2d4)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x110e1a268)) (leaf 0x1ee3bc738e3))) (.fork (.fork (.fork (leaf 0xc20840c811) (leaf 0xe5dc4386)) (leaf 0x1822fc5b83f)) (.fork (.fork (leaf 0xd219424829) (leaf 0x143856)) (leaf 0x1fe3dc7787f)))) (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0xd259d338)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xee15c29847) (leaf 0x12964b276)) (leaf 0x400788ee1d83a0680b0))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xfadee3da)) (leaf 0x1ae34c49853)) (.fork (.fork (leaf 0x1021f43c861) (leaf 0x14e8ec)) (leaf 0x1c628c31823))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0xc4581300)) (leaf 0x16a2a452885)) (.fork (.fork (leaf 0xd214424847) (leaf 0x11d633270)) (leaf 0x1fa3c4768cd))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0xf15db3b4)) (leaf 0x3a0680c918c31044048)) (.fork (.fork (leaf 0x1fa1f43d875) (leaf 0x148860)) (leaf 0x7f07e)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0xdb5af35c)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x13365f4bc)) (leaf 0x4007c8f61e83a06c0b8))) (.fork (.fork (.fork (leaf 0xf20e414819) (leaf 0x106e06262)) (leaf 0x1f636c6989b)) (.fork (.fork (leaf 0x1a62cc4a893) (leaf 0x15687c)) (leaf 0x1a2334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(prev h 2 5 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 27 5 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 8, 48] (by decide)),(prev h 15 3 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 127 [123, 119, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(prev h 9 6 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 34 5 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(prev h 21 3 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩,⟨⟨(up h 64 [62, 60, 48] (by decide)),(pinD h 53 1 (by decide))⟩,(cycle h [17, 49, 81, 113] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(prev h 5 6 (by decide))⟩,(up h 82 [84, 90, 66] (by decide))⟩,⟨⟨(up h 36 [35, 40, 52] (by decide)),(inc h 31 2 (by decide))⟩,(up h 118 [120, 126, 102] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(prev h 18 5 (by decide))⟩,(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨⟨(up h 62 [61, 58, 126] (by decide)),(pinD h 47 0 (by decide))⟩,(filled h 62 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(prev h 12 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(prev h 37 4 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩⟩,⟨⟨⟨(up h 28 [20, 12, 60] (by decide)),(inc h 24 6 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩,⟨⟨(up h 73 [74, 89, 105] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [98, 100, 102, 104] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0xbe57523a)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xca12422805) (leaf 0x1368bc)) (leaf 0x1da3ac718cb))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x12a8a4)) (leaf 0x19a32462845)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x14ce9228a)) (leaf 0x2023e478881)))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x124898)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x12de544a6)) (leaf 0x1f23dc6b8b7))) (.fork (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0x1005f925e)) (leaf 0x1f23646b8c9)) (.fork (.fork (leaf 0x3102a04c09011221842008) (leaf 0x1776e72a2)) (leaf 0x1aa34c2a853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x121812)) (leaf 0x34c398570a814e28843026)) (.fork (.fork (leaf 0xc214424811) (leaf 0x12363f272)) (leaf 0x1fe3c4778cf))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x12d82a)) (leaf 0x1da3344684d)) (.fork (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x14b866)) (leaf 0x11e22c0780b)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0xe05b924c)) (leaf 0x1f62fc5d8b3)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x139e6c280)) (leaf 0x1fa3ec7a8ed))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1338b6)) (leaf 0x116a2b)) (.fork (.fork (leaf 0x16e25c49887) (leaf 0x2b7)) (leaf 0x11a884))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(inc h 4 1 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 117 [118, 113, 101] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(inc h 44 6 (by decide))⟩,(up h 128 [124, 120, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(prev h 35 7 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(inc h 22 7 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩,⟨⟨(low h 68 [67, 66, 72, 76, 84, 4] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [41, 42, 105, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 83 [84, 81, 87, 67, 115, 19] (by decide))⟩,⟨⟨(up h 40 [36, 48, 8] (by decide)),(inc h 32 7 (by decide))⟩,(up h 119 [120, 127, 103] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩,⟨⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(pinD h 50 0 (by decide))⟩,(cycle h [5, 7, 69, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(inc h 13 6 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 39 3 (by decide))⟩,(up h 126 [125, 122, 118] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(pinD h 26 1 (by decide))⟩,(conC h 10 (by decide))⟩,⟨⟨(up h 75 [73, 67, 91] (by decide)),(start h 3 (by decide))⟩,(pinD h 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0xbbd702de)) (leaf 0x1ba2844e88d)) (.fork (.fork (leaf 0x18220420831) (leaf 0x113e2026a)) (leaf 0x1e23a4728c9))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x1298a2)) (leaf 0x400608bc1702c050040)) (.fork (.fork (leaf 0x1da1f43682d) (leaf 0x148689288)) (leaf 0x2023fc7e8c1)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0xd4da2246)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0xc216424819) (leaf 0x12be50278)) (leaf 0x1fa3d4728b5))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xfcdf23e2)) (leaf 0x1ea35469895)) (.fork (.fork (leaf 0x18a2944a885) (leaf 0x1706d929e)) (leaf 0xfa1ec1e83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x120810)) (leaf 0x10f1a5)) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x11fe38270)) (leaf 0x1fa3b4668ad))) (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0xf45e1258)) (leaf 0x1d63346584b)) (.fork (.fork (leaf 0x1fa1f43a86d) (leaf 0x15a6ad558)) (leaf 0x10a20c02803)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0xdd5b3364)) (leaf 0x1ee2fc5b897)) (.fork (.fork (leaf 0x10aa13) (leaf 0x13f8ce)) (leaf 0x1fa3ec5d87b))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x10960b414)) (leaf 0x1fa3746689d)) (.fork (.fork (leaf 0x16a2744a893) (leaf 0x18c7112ae)) (leaf 0xb0559232))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(prev h 3 3 (by decide))⟩,(up h 78 [80, 70, 110] (by decide))⟩,⟨⟨(up h 32 [24, 64, 96] (by decide)),(inc h 28 4 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 54 [62, 22, 118] (by decide)),(inc h 43 4 (by decide))⟩,(up h 128 [127, 126, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(inc h 10 4 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(inc h 35 3 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(prev h 21 7 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩,⟨⟨(up h 66 [74, 82, 98] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [29, 30, 61, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(pinD h 7 0 (by decide))⟩,(bitC h 17 1 1 (by decide))⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 31 7 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(inc h 19 4 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩,⟨⟨(up h 62 [58, 54, 126] (by decide)),(prev h 48 5 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(prev h 12 7 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(pinD h 38 1 (by decide))⟩,(up h 125 [126, 93, 61] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 25 4 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩,⟨⟨(up h 74 [73, 78, 90] (by decide)),(inc h 62 7 (by decide))⟩,(inc h 0 1 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x11e88c)) (leaf 0x1c62cc528a3)) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1378be)) (leaf 0x3e8770ec1d63285506a))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x12b826)) (leaf 0x1ce33c648c7)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x14785e)) (leaf 0x43)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0xd95ab248)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0x1ba1f43085d) (leaf 0x130e5a27a)) (leaf 0x1f23dc7a8e9))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x103e00260)) (leaf 0x1151d9)) (.fork (.fork (leaf 0x15a27446885) (leaf 0x17e6f52a6)) (leaf 0x1021f43c875))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x122814)) (leaf 0x1d62b45582b)) (.fork (.fork (leaf 0xea15429845) (leaf 0x126645274)) (leaf 0x1e23b4748b1))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0xf85e93d0)) (leaf 0x1be3446788f)) (.fork (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x1656c3298)) (leaf 0x13a2540e815)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0xe2dbe24e)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x13ee764ea)) (leaf 0x4007e8fa1e83705e07c))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x10de14266)) (leaf 0x1d2394718a5)) (.fork (leaf 0x13e2744d81b) (leaf 0xb6d662ca))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 46 0 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(inc h 11 6 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 46 [48, 62, 110] (by decide)),(inc h 36 6 (by decide))⟩,(up h 124 [123, 122, 116] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(inc h 23 7 (by decide))⟩,(bitC h 43 1 4 (by decide))⟩,⟨⟨(up h 70 [66, 78, 86] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [58, 60, 62, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(pinD h 9 0 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 33 6 (by decide))⟩,(up h 120 [118, 116, 88] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(prev h 20 5 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩,⟨⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 51 6 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(inc h 14 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 40 6 (by decide))⟩,(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 26 6 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 1 7 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x11c888)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0x1822042083f) (leaf 0x1358ba)) (leaf 0x3d8770e81ce31853066))) (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0xe75c738c)) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x145e84286)) (leaf 0x4007f8fa1ec3b85f07e)))) (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x123896)) (leaf 0x1622bc5588f)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x12a64d276)) (leaf 0x1fa3e47a875))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xfbdf03de)) (leaf 0x1ea3646a8d3)) (.fork (.fork (leaf 0x110a1f) (leaf 0x14f86e)) (leaf 0x15229c14827))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0xc6d8630a)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x11e635468)) (leaf 0x1e23b45686d))) (.fork (.fork (.fork (leaf 0xd20e414827) (leaf 0x12c8a8)) (leaf 0x1d636c668cb)) (.fork (.fork (leaf 0x1021f43a83d) (leaf 0x1576a7290)) (leaf 0x790da1ac35061092)))) (.fork (.fork (.fork (.fork (leaf 0x720840c817) (leaf 0xdc5b1360)) (leaf 0x1ee2fc5b8b3)) (.fork (.fork (leaf 0x1be1842f84f) (leaf 0x1346614c0)) (leaf 0x1fe3f47d87b))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x108609264)) (leaf 0x1fa3746d89d)) (.fork (.fork (leaf 0x1a62cc4d893) (leaf 0x188f0a612)) (leaf 0x2023e4788e9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(pinD h 3 1 (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 32 [31, 64, 96] (by decide)),(pinD h 28 1 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(prev h 15 6 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 42 6 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 34 7 (by decide))⟩,(up h 122 [124, 126, 58] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(prev h 21 5 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩,⟨⟨(conC h 7 (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [19, 20, 83, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(prev h 6 4 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(prev h 31 4 (by decide))⟩,(up h 118 [120, 86, 54] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 52] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩,⟨⟨(up h 62 [64, 58, 30] (by decide)),(inc h 47 6 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 28] (by decide)),(prev h 12 5 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩,⟨⟨(up h 47 [48, 39, 111] (by decide)),(prev h 37 6 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 25 2 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩,⟨⟨(up h 73 [77, 89, 105] (by decide)),(prev h 61 7 (by decide))⟩,(cycle h [116, 120, 124, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0xc057923a)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0x18a13422805) (leaf 0x117e2826c)) (leaf 0x1de3ac718ab))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0xed5d3254)) (leaf 0x1ca33462885)) (.fork (.fork (leaf 0x1f21e43a839) (leaf 0x14f69728c)) (leaf 0x5a034)))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0xd85a9248)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x12fe5827a)) (leaf 0x3ec3f87b8f21cc3585b076))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x101dfc260)) (leaf 0x1f236464899)) (.fork (.fork (leaf 0x1962ac4788b) (leaf 0x17aeee2a4)) (leaf 0x1021fc3085f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0xcdd94242)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x124e42274)) (leaf 0x114a27))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0xf75e73cc)) (leaf 0x3b0680cd1943104604c)) (.fork (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x1626bd296)) (leaf 0x15e23c1780f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x12781e)) (leaf 0x1f62ec5983b)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x13be70280)) (leaf 0x1fa3ec6e87d))) (.fork (.fork (.fork (leaf 0xfa1041e82d) (leaf 0x10ce12266)) (leaf 0x1d639c71863)) (.fork (.fork (leaf 0x16e25c43817) (leaf 0x2bf)) (leaf 0xb4d622c2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(inc h 4 5 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 29 5 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(inc h 17 4 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩,⟨⟨(up h 60 [58, 28, 124] (by decide)),(inc h 45 4 (by decide))⟩,(filled h 25 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(inc h 11 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 36 4 (by decide))⟩,(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(inc h 23 3 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩,⟨⟨(up h 69 [71, 85, 101] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [47, 48, 63, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(inc h 8 4 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(inc h 33 3 (by decide))⟩,(conC h 9 (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(prev h 20 3 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 50 7 (by decide))⟩,(cycle h [7, 23, 71, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 39 7 (by decide))⟩,(up h 126 [125, 110, 62] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 62] (by decide)),(inc h 26 4 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩,⟨⟨(up h 75 [67, 91, 11] (by decide)),(start h 7 (by decide))⟩,(prev h 1 3 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c03803) (leaf 0xbd5732e4)) (leaf 0x1ba2744681d)) (.fork (.fork (leaf 0x9a12422805) (leaf 0x114e2226a)) (leaf 0x1f23c474869))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xea5cd252)) (leaf 0x400608be1782e0580a0)) (.fork (.fork (leaf 0x1de1fc3782f) (leaf 0x14585a)) (leaf 0x2023f47c8f1)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xd5da4246)) (leaf 0x1e230458831)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x12ce524a2)) (leaf 0x1fe3e47b8b7))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xfe5f525e)) (leaf 0x1ee3646b8d3)) (.fork (.fork (leaf 0x12e23c44887) (leaf 0x173ee02a0)) (leaf 0xc216428849))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0xca58d240)) (leaf 0x16e29c51827)) (.fork (.fork (leaf 0xc214427849) (leaf 0x12163b272)) (leaf 0x1fe3c4778eb))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0xf55e3258)) (leaf 0x1da374668cb)) (.fork (.fork (leaf 0x1fa1f43685d) (leaf 0x14a8e4)) (leaf 0x9a11406805)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xdedb636a)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0x137e6827e)) (leaf 0x1fe3ec5d87b))) (.fork (.fork (.fork (leaf 0xfa1041e83b) (leaf 0x10a60d418)) (leaf 0x1151dd)) (.fork (.fork (leaf 0x1aa2644a885) (leaf 0x18ff182b0)) (leaf 0xb255d2b8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [3, 9, 17] (by decide)),(prev h 3 6 (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(inc h 28 6 (by decide))⟩,(up h 116 [120, 124, 52] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(inc h 16 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨⟨(up h 55 [63, 23, 119] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 128 [126, 124, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 10 6 (by decide))⟩,(up h 88 [96, 120, 24] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 35 5 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 22 3 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩,⟨⟨(up h 67 [68, 71, 75] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [36, 40, 44, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(inc h 7 4 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 32 3 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(inc h 19 6 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩,⟨⟨(up h 62 [54, 46, 126] (by decide)),(pinD h 49 1 (by decide))⟩,(cycle h [2, 6, 34, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(prev h 13 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(inc h 38 6 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 62] (by decide)),(prev h 25 6 (by decide))⟩,(bitC h 45 1 4 (by decide))⟩,⟨⟨(up h 74 [76, 66, 106] (by decide)),(inc h 63 7 (by decide))⟩,(prev h 0 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0xc357f2fc)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x11b62f26e)) (leaf 0x1fa3b4758cd))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xf05d93b0)) (leaf 0x19231c43847)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x153ea028e)) (leaf 0x70060)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x12581a)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x13e84c)) (leaf 0x4007c8f61d03605c078))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x105603262)) (leaf 0x1be36c698cb)) (.fork (.fork (leaf 0x15a2744680d) (leaf 0x15587a)) (leaf 0x16a2944a885))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c07807) (leaf 0xd159b244)) (leaf 0x1622b4558a5)) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x128649276)) (leaf 0x400788ee1d034058070))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x12e82c)) (leaf 0x1e234464851)) (.fork (.fork (leaf 0x1021fc3e861) (leaf 0x1686c929a)) (leaf 0xc216410819)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x128820)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x14167b284)) (leaf 0x1fe3ec7b8df))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0x1348b8)) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1b62744d88b) (leaf 0xb7d68236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(prev h 5 4 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(inc h 30 5 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(prev h 18 3 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(inc h 46 6 (by decide))⟩,(filled h 47 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(pinD h 37 0 (by decide))⟩,(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 24 3 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩,⟨⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [66, 74, 82, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 15, 71] (by decide)),(inc h 9 4 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 34 3 (by decide))⟩,(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 104 [100, 120, 40] (by decide))⟩,⟨⟨(up h 64 [63, 62, 48] (by decide)),(inc h 52 5 (by decide))⟩,(cycle h [12, 16, 44, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 41 4 (by decide))⟩,(up h 127 [125, 123, 111] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0xba56d2d8)) (leaf 0x1ba2844e89b)) (.fork (.fork (leaf 0x1821041f831) (leaf 0x111e1c268)) (leaf 0x1ee39c718a7))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0xe6dc6250)) (leaf 0x1fe2fc5d83f)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x144e82286)) (leaf 0x4007f8fa1dc3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0xd2d9e33a)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x129e4c276)) (leaf 0x1fa3e47a8d5))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0xfb5ef3dc)) (leaf 0x1ba3646a8d3)) (.fork (.fork (leaf 0x1021e430841) (leaf 0x16c6d129c)) (leaf 0x7a0d416825))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0xc5d84306)) (leaf 0x16a2b452885)) (.fork (.fork (leaf 0x1921a428849) (leaf 0x11de34466)) (leaf 0x1fa3c47686d))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0xf1ddc3b6)) (leaf 0x1d633c668cb)) (.fork (.fork (leaf 0x1fa1f43d86d) (leaf 0x1566a5290)) (leaf 0x670ae13c24045086)))) (.fork (.fork (.fork (.fork (leaf 0x720640b815) (leaf 0xdbdb035e)) (leaf 0x17e2dc598a7)) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x133e604be)) (leaf 0x1fe3f47d8db))) (.fork (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x132834)) (leaf 0x1fa3746d8cd)) (.fork (.fork (leaf 0x1a625c49883) (leaf 0x1887092ac)) (leaf 0x1f23a46c8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(prev h 2 7 (by decide))⟩,(up h 78 [77, 80, 110] (by decide))⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(inc h 27 7 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 42 4 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(prev h 9 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 34 6 (by decide))⟩,(up h 122 [124, 126, 106] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(prev h 21 4 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩,⟨⟨(up h 64 [60, 48, 32] (by decide)),(inc h 53 6 (by decide))⟩,(cycle h [18, 22, 26, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(prev h 6 2 (by decide))⟩,(up h 82 [86, 90, 66] (by decide))⟩,⟨⟨(up h 36 [40, 52, 100] (by decide)),(prev h 31 3 (by decide))⟩,(up h 118 [120, 126, 54] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(prev h 18 6 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨⟨(up h 62 [61, 54, 126] (by decide)),(inc h 47 4 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 28] (by decide)),(prev h 12 4 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(prev h 37 5 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 61] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩,⟨⟨(up h 73 [75, 65, 105] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [100, 108, 116, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0xbf57723a)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xaa13422805) (leaf 0x116e2626c)) (leaf 0x1f63bc758e3))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0xecdd2254)) (leaf 0x19231442845)) (.fork (.fork (leaf 0x1f21e43a869) (leaf 0x14685c)) (leaf 0x42004)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403805409004) (leaf 0xd7da8248)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x13d8ca)) (leaf 0x1fe3dc738b7))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1308b0)) (leaf 0x1f23646a8c9)) (.fork (.fork (leaf 0x115189) (leaf 0x1528f4)) (leaf 0x1b634c2d853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0xccd92242)) (leaf 0x1161a7)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x13a8c4)) (leaf 0x1fe3c47786f))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xf6de625a)) (leaf 0x3b06e0cd1943104604c)) (.fork (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0x1616bb296)) (leaf 0x12223c0880f)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xe0dba24c)) (leaf 0x1f62ec598ab)) (.fork (.fork (leaf 0x1c619c31823) (leaf 0x13ae6e280)) (leaf 0x1fa3ec768dd))) (.fork (.fork (.fork (leaf 0xfa1041e835) (leaf 0x10c611266)) (leaf 0x1d639471863)) (.fork (.fork (leaf 0x16e27c4b817) (leaf 0x2bb)) (leaf 0xb4561234))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(inc h 4 3 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(inc h 29 3 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨⟨(up h 60 [58, 52, 124] (by decide)),(pinD h 45 0 (by decide))⟩,(filled h 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 14, 2, 26, 42, 74] (by decide)),(inc h 11 3 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩,⟨⟨(bitC h 3 1 4 (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [41, 45, 105, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(inc h 8 2 (by decide))⟩,(bitC h 18 1 4 (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(inc h 20 2 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(inc h 50 5 (by decide))⟩,(cycle h [7, 8, 71, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(inc h 13 7 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(inc h 39 5 (by decide))⟩,(up h 126 [125, 118, 110] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 62] (by decide)),(inc h 26 3 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩,⟨⟨(up h 75 [79, 91, 11] (by decide)),(start h 5 (by decide))⟩,(inc h 1 2 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0xbc5712e0)) (leaf 0x1ba2844e81d)) (.fork (.fork (leaf 0xaa13424845) (leaf 0x11462126a)) (leaf 0x1f23c4748c9))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xe95cb252)) (leaf 0x400608be1782e058040)) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x14968b288)) (leaf 0x2023fc7c8c1)))) (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0xd55a3246)) (leaf 0x1e2304588a9)) (.fork (.fork (leaf 0x1b21842c819) (leaf 0x12c6514a0)) (leaf 0x1fe3e47b8e7))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x12f8ae)) (leaf 0x1be3646b8d3)) (.fork (.fork (leaf 0x3105209411821441004) (leaf 0x150870)) (leaf 0xa213424845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0xc958b240)) (leaf 0x1161a5)) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x139842)) (leaf 0x1121ed))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xf4de2258)) (leaf 0x1ba344668cb)) (.fork (.fork (leaf 0x1fa1f43a85d) (leaf 0x15b6af55c)) (leaf 0x11221404805)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xde5b524c)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0x136e6627e)) (leaf 0x1fe3ec758bb))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x109e0c416)) (leaf 0x1fa3744e85d)) (.fork (.fork (leaf 0x16a2744c895) (leaf 0x158880)) (leaf 0xb155b2b4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(prev h 3 4 (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 28 5 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(inc h 16 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(inc h 43 6 (by decide))⟩,(up h 128 [127, 124, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(inc h 10 5 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨⟨(up h 44 [48, 12, 108] (by decide)),(prev h 35 4 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩,⟨⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(pinD h 55 0 (by decide))⟩,(cycle h [34, 36, 38, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 7 2 (by decide))⟩,(bitC h 17 1 4 (by decide))⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(pinD h 32 0 (by decide))⟩,(bitC h 53 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(inc h 19 5 (by decide))⟩,(up h 102 [101, 104, 110] (by decide))⟩,⟨⟨(up h 62 [58, 46, 126] (by decide)),(prev h 48 7 (by decide))⟩,(cycle h [2, 4, 66, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 13 2 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(inc h 38 4 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 25 5 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩,⟨⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 63 0 (by decide))⟩,(prev h 0 3 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0xc257d23c)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x11a62d26e)) (leaf 0x1e23b4758cd))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0xefdd8256)) (leaf 0x1ce32463887)) (.fork (.fork (leaf 0x1f61f43d83b) (leaf 0x152e9e28e)) (leaf 0x64048)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0xd9dac248)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x13165b27a)) (leaf 0x2023e47a8e9))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1318b2)) (leaf 0x1f63746d8d3)) (.fork (.fork (leaf 0x13a2344280d) (leaf 0x1816fb2a8)) (leaf 0x2023fc4087f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0880f) (leaf 0xd0599244)) (leaf 0x1762ac4582b)) (.fork (.fork (leaf 0xea15429815) (leaf 0x13b846)) (leaf 0x1e23a4688b1))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0xf8dea3d2)) (leaf 0x1e2344668c9)) (.fork (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x14d86a)) (leaf 0x13225c0c817)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0xe3dc024e)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x142854)) (leaf 0x4007e8fa1e83b06e0bc))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x10e615266)) (leaf 0x1da394718a5)) (.fork (leaf 0x1762744d893) (leaf 0x11b886))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(inc h 5 2 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(inc h 30 3 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(inc h 18 2 (by decide))⟩,(up h 99 [100, 115, 67] (by decide))⟩,⟨⟨(up h 61 [62, 29, 125] (by decide)),(inc h 46 4 (by decide))⟩,(filled h 35 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(inc h 11 7 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(inc h 36 7 (by decide))⟩,(up h 124 [122, 128, 116] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩,⟨⟨(up h 70 [66, 78, 6] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [63, 64, 127, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 71] (by decide)),(inc h 9 2 (by decide))⟩,(up h 85 [93, 69, 21] (by decide))⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 120 [116, 104, 88] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(prev h 20 6 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(pinD h 52 0 (by decide))⟩,(cycle h [11, 12, 75, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(inc h 14 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(pinD h 41 0 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(inc h 26 7 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 2 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0xbb56f238)) (leaf 0x1ba2844e895)) (.fork (.fork (leaf 0x1821041c831) (leaf 0x11361f26a)) (leaf 0x1f23a4738c9))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0xe7dc838e)) (leaf 0x118a2f)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x144858)) (leaf 0x4007f8fa1ec3b86f0be)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0xd45a1246)) (leaf 0x1de2fc5788f)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x13c848)) (leaf 0x1f23d46a8b5))) (.fork (.fork (.fork (leaf 0x620b414811) (leaf 0xfc5f13e0)) (leaf 0x1ba354698c5)) (.fork (.fork (leaf 0x14a23444885) (leaf 0x16fed829e)) (leaf 0x15a2ac1682b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0xc7d8830e)) (leaf 0x1ca2d452885)) (.fork (.fork (leaf 0x1a02c05009211822008) (leaf 0x11f637270)) (leaf 0x1fa3b4728ad))) (.fork (.fork (.fork (leaf 0xd20e418829) (leaf 0xf3de0258)) (leaf 0x1b63346584b)) (.fork (.fork (leaf 0x1fa2043e86d) (leaf 0x157ea8290)) (leaf 0x790ea1cc390610a2)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c815) (leaf 0xdcdb2362)) (leaf 0x1ee2dc59897)) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x134e624c2)) (leaf 0x1fa3ec758bb))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x108e0a412)) (leaf 0x1ba3546689d)) (.fork (.fork (leaf 0x2c84d09612824c41012) (leaf 0x1578fe)) (leaf 0x119802))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(inc h 3 2 (by decide))⟩,(up h 78 [80, 74, 110] (by decide))⟩,⟨⟨(up h 32 [28, 24, 96] (by decide)),(inc h 28 3 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(prev h 15 7 (by decide))⟩,(conC h 11 (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 43 0 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(inc h 10 3 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 8] (by decide)),(prev h 21 6 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩,⟨⟨(up h 66 [68, 70, 82] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [21, 22, 85, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(prev h 6 6 (by decide))⟩,(up h 82 [90, 66, 114] (by decide))⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 4] (by decide)),(inc h 31 6 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 52] (by decide)),(inc h 19 3 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩,⟨⟨(up h 62 [64, 54, 126] (by decide)),(inc h 47 7 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 28, 44] (by decide)),(prev h 12 6 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(prev h 37 7 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 25 3 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩,⟨⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(pinD h 62 1 (by decide))⟩,(pinD h 0 0 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0xc157b2f4)) (leaf 0x1c629c528a3)) (.fork (.fork (leaf 0xce13c24847) (leaf 0x118e2a26c)) (leaf 0x1f63ac718ab))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0xee5d5254)) (leaf 0x3883906a0c818a30842044)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x15069928c)) (leaf 0x5d03a)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0xd8daa248)) (leaf 0x16a2cc51893)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x13065927a)) (leaf 0x112a23))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x102dfe260)) (leaf 0x3b03806c8d61a83204c058)) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x1538f6)) (leaf 0x1ce38c33863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xced96242)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xea1742a853) (leaf 0x125643274)) (leaf 0x1e23bc748b1))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0xf7de83ce)) (leaf 0x3b06e0d019a3286204c)) (.fork (.fork (leaf 0xfe1ec2f83f) (leaf 0x14c8e8)) (leaf 0x1a624c29813)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xe1dbc24e)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0xea19431845) (leaf 0x13de744e6)) (leaf 0x4007e8f41d83705e07c))) (.fork (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x10d613266)) (leaf 0x1d638c51863)) (.fork (leaf 0x13e2744d893) (leaf 0xb5d642c6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(prev h 4 7 (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 29 7 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(inc h 17 6 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(inc h 45 6 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(inc h 11 5 (by decide))⟩,(up h 89 [90, 81, 73] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 36 5 (by decide))⟩,(conC h 8 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 23 5 (by decide))⟩,(low h 108 [107, 106, 112, 100, 76, 44] (by decide))⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [49, 51, 113, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 8 6 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 33 4 (by decide))⟩,(up h 120 [119, 116, 88] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(prev h 20 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨⟨(up h 63 [61, 47, 31] (by decide)),(pinD h 51 1 (by decide))⟩,(cycle h [9, 41, 73, 105] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 14 2 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(prev h 40 4 (by decide))⟩,(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 26 5 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 1 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x11d80a)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xca15424845) (leaf 0x11562326a)) (leaf 0x1de3b4758e3))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0xeb5cf252)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0x1ea1f43a835) (leaf 0x14be9028a)) (leaf 0x2023f4788c1)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0xd65a5246)) (leaf 0x1101b1)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x12d6534a4)) (leaf 0x1f23dc738d7))) (.fork (.fork (.fork (leaf 0x1660ec19823) (leaf 0xff5f725e)) (leaf 0x1be35c69897)) (.fork (.fork (leaf 0x19226444885) (leaf 0x151872)) (leaf 0xc21742884d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0xcb58f240)) (leaf 0x16e29c43827)) (.fork (.fork (leaf 0xc214426811) (leaf 0x12263d272)) (leaf 0x1fe3c4778e7))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xf5de4258)) (leaf 0x1da3346288d)) (.fork (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0x15e6b5294)) (leaf 0x720a40c809)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0xdfdb824c)) (leaf 0x17e2ec598ab)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x140850)) (leaf 0x110a1f))) (.fork (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x10ae0e41a)) (leaf 0x1fe37c6b85f)) (.fork (.fork (leaf 0x13a25442815) (leaf 0x2b3)) (leaf 0xb355f2bc))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 28 7 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(inc h 16 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(up h 58 [62, 26, 122] (by decide)),(inc h 44 4 (by decide))⟩,(up h 128 [126, 120, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(inc h 10 7 (by decide))⟩,(bitC h 23 1 1 (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 35 6 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 89] (by decide)),(inc h 22 5 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩,⟨⟨(up h 68 [66, 76, 100] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [38, 40, 46, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 7 6 (by decide))⟩,(up h 83 [91, 67, 19] (by decide))⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 32 5 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 19 7 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩,⟨⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(inc h 49 6 (by decide))⟩,(cycle h [4, 12, 20, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(inc h 13 5 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 39 0 (by decide))⟩,(conC h 7 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 62] (by decide)),(prev h 25 7 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩,⟨⟨(up h 74 [78, 66, 10] (by decide)),(start h 1 (by decide))⟩,(prev h 0 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0xc3d802fe)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x18e15c23807) (leaf 0x11c63126e)) (leaf 0x1e23b4728cd))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xf0dda3b2)) (leaf 0x1b234464849)) (.fork (.fork (leaf 0xfa1ec3a86d) (leaf 0x1546a128e)) (leaf 0xf3)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0xdadae24a)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x132e5e27c)) (leaf 0x4007c8f61e83605c078))) (.fork (.fork (.fork (leaf 0x720d414819) (leaf 0x105e04262)) (leaf 0x1f636c698cb)) (.fork (.fork (leaf 0x1622844888f) (leaf 0x184f022aa)) (leaf 0x1e23a4588a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0xd1d9c336)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x128e4a276)) (leaf 0x400788ee1d83a058070))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xfa5ed25c)) (leaf 0x1b635469853)) (.fork (.fork (leaf 0x1021fc3c861) (leaf 0x1696cb29a)) (leaf 0x13a26c0e81b)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0xe55c3250)) (leaf 0x1822fc5b89f)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x14267d284)) (leaf 0x1fe3ec6f8bf))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x10fe18268)) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1762744d81b) (leaf 0xb85692d0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(prev h 5 5 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 35 [43, 3, 99] (by decide)),(inc h 30 7 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(prev h 18 4 (by decide))⟩,(up h 100 [104, 108, 36] (by decide))⟩,⟨⟨(up h 62 [61, 58, 54] (by decide)),(inc h 46 7 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(inc h 12 2 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(inc h 37 3 (by decide))⟩,(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 12] (by decide)),(inc h 24 4 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩,⟨⟨(up h 72 [71, 80, 88] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [84, 88, 116, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(prev h 9 5 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(inc h 34 4 (by decide))⟩,(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 21 2 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩,⟨⟨(up h 64 [63, 60, 48] (by decide)),(inc h 52 7 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(inc h 15 2 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 41 6 (by decide))⟩,(up h 127 [125, 111, 95] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 27 3 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 2 3 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0xb9d6c2d6)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x11161b268)) (leaf 0x1de39c718a7))) (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0xe65c5250)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x1438d6)) (leaf 0x4007f8f61dc3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0xd2d9e244)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xee15c29817) (leaf 0x12964b494)) (leaf 0x1fa3e47a8e5))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xfb5ef25c)) (leaf 0x1b634c49853)) (.fork (.fork (leaf 0x1021f430841) (leaf 0x16bed029c)) (leaf 0x620b414825))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0xc4d82302)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xd214424845) (leaf 0x11de34270)) (leaf 0x1fa3c4768ad))) (.fork (.fork (.fork (leaf 0x14e0a413807) (leaf 0xf1ddc256)) (leaf 0x1b633c668cb)) (.fork (.fork (leaf 0xfa1ec3685d) (leaf 0x1488e0)) (leaf 0x2702e03c04005006)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xdbdb024a)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x133e6027c)) (leaf 0x1fe3f47d8eb))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x107607262)) (leaf 0x3e86f0dc1b63284d05a)) (.fork (.fork (leaf 0x1a626c4b893) (leaf 0x1568fc)) (leaf 0x1e23a4688c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(prev h 2 6 (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(inc h 27 6 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(pinD h 42 1 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(inc h 9 7 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(prev h 34 5 (by decide))⟩,(up h 122 [124, 126, 114] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 21 4 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩,⟨⟨(up h 64 [62, 48, 32] (by decide)),(inc h 53 5 (by decide))⟩,(cycle h [18, 20, 22, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(prev h 5 7 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 36 [34, 40, 52] (by decide)),(inc h 31 3 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 3, 83] (by decide)),(inc h 18 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨⟨(up h 62 [61, 54, 46] (by decide)),(pinD h 47 1 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 12 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 37 5 (by decide))⟩,(up h 125 [126, 127, 117] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(inc h 24 7 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨⟨(up h 73 [75, 77, 105] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [100, 104, 116, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0xbed7623a)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0x18a12422805) (leaf 0x11662526c)) (leaf 0x1da3ac718ab))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0xec5d1254)) (leaf 0x1ca32462885)) (.fork (.fork (leaf 0x106a0b) (leaf 0x14d69328a)) (leaf 0x2023e460881)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0xd75a7248)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x13d84a)) (leaf 0x1f23dc5b877))) (.fork (.fork (.fork (leaf 0x10a133) (leaf 0x130830)) (leaf 0x1f23646b899)) (.fork (.fork (leaf 0x113189) (leaf 0x152874)) (leaf 0x1ae34c2b853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x121892)) (leaf 0x1101a7)) (.fork (.fork (leaf 0x1a218428849) (leaf 0x13a844)) (leaf 0x1fe3c4778af))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x12d8aa)) (leaf 0x3b06e0d019a3104604c)) (.fork (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x14b8e6)) (leaf 0xda1341680d)))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0xe05b9370)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x13a66d280)) (leaf 0x1fa3ec7a87d))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x10be10266)) (leaf 0x1ce39471863)) (.fork (.fork (leaf 0x16e25c49817) (leaf 0x2b9)) (leaf 0xb3d60234))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(inc h 4 2 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 29 2 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(inc h 17 2 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(inc h 44 7 (by decide))⟩,(up h 128 [124, 96, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(inc h 11 2 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 4 (by decide)),(pinD h 23 0 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩,⟨⟨(bitC h 3 1 3 (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [41, 43, 105, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(pinD h 8 1 (by decide))⟩,(bitC h 18 1 1 (by decide))⟩,⟨⟨(up h 40 [36, 48, 104] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 119 [120, 127, 87] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(pinD h 50 1 (by decide))⟩,(cycle h [6, 22, 38, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(prev h 13 6 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 39 4 (by decide))⟩,(up h 126 [125, 122, 62] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 26 2 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩,⟨⟨(up h 75 [73, 91, 11] (by decide)),(start h 4 (by decide))⟩,(inc h 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0xbc571238)) (leaf 0x1422744681d)) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x113e2043e)) (leaf 0x1f23a4728c9))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xe8dca252)) (leaf 0x400608be1782e050040)) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x148e8a288)) (leaf 0x2023fc7c8f1)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0xd4da2342)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xf21842c819) (leaf 0x12c651278)) (leaf 0x1fa3d46a8b5))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x12f82e)) (leaf 0x3d06e0d81aa3104a054)) (.fork (.fork (leaf 0x18a29442805) (leaf 0x1706d95b0)) (leaf 0xfe1ec1f83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x120890)) (leaf 0x1111a5)) (.fork (.fork (leaf 0xde1442780f) (leaf 0x11fe3846e)) (leaf 0x3d83f0768ea1c83305606c))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xf45e13c0)) (leaf 0x19a32c4584b)) (.fork (.fork (leaf 0xfa1d42e83d) (leaf 0x15aeae55a)) (leaf 0x9211404805)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x12681c)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xc217c2e851) (leaf 0x13666527e)) (leaf 0x1fe3ec758db))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x109e0c264)) (leaf 0x1ba3344e85d)) (.fork (.fork (leaf 0x13a2644a885) (leaf 0x18c711620)) (leaf 0xb0d5a2b2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(inc h 3 4 (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(prev h 28 4 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(inc h 16 2 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(inc h 43 5 (by decide))⟩,(up h 128 [127, 124, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(prev h 10 4 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(inc h 35 4 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨⟨(up h 66 [82, 98, 2] (by decide)),(prev h 54 7 (by decide))⟩,(cycle h [29, 31, 61, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(pinD h 7 1 (by decide))⟩,(bitC h 17 1 2 (by decide))⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 31 7 (by decide))⟩,(low h 118 [117, 114, 126, 102, 86, 54] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(prev h 19 4 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩,⟨⟨(up h 62 [58, 46, 30] (by decide)),(prev h 48 6 (by decide))⟩,(cycle h [2, 4, 34, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 48 [47, 46, 40] (by decide)),(inc h 38 3 (by decide))⟩,(up h 125 [127, 117, 109] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 25 5 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩,⟨⟨(up h 74 [76, 78, 66] (by decide)),(prev h 62 7 (by decide))⟩,(prev h 0 2 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0xc1d7c23c)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0xae12423807) (leaf 0x119e2c26e)) (leaf 0x1fa3c4768eb))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x12b8a6)) (leaf 0x19e32463847)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x1478de)) (leaf 0xc3)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0xd95ab354)) (leaf 0x1762cc51893)) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0x130e5a4b2)) (leaf 0x1f23dc7a8d9))) (.fork (.fork (.fork (leaf 0x720dc14819) (leaf 0x131832)) (leaf 0x1ba36c698cb)) (.fork (.fork (leaf 0x19a27446885) (leaf 0x154878)) (leaf 0x1021fc3e87b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e04407807) (leaf 0x122894)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x126e46274)) (leaf 0x1e23b4688b1))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0xf8dea25a)) (leaf 0x1e2344678cd)) (.fork (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x165ec4298)) (leaf 0x720dc0c817)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0xe35bf24e)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x13f6774ec)) (leaf 0x4007e8fa1e83b05e07c))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x10de14426)) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x13a26c4988b) (leaf 0x11b806))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(inc h 5 1 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(up h 35 [36, 43, 3] (by decide)),(inc h 30 2 (by decide))⟩,(up h 118 [117, 120, 126] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 46 1 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(prev h 11 6 (by decide))⟩,(up h 89 [93, 81, 73] (by decide))⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(prev h 36 6 (by decide))⟩,(up h 124 [123, 122, 108] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 12] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩,⟨⟨(up h 70 [66, 78, 102] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [61, 62, 63, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 3, 71] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 33 7 (by decide))⟩,(up h 120 [118, 104, 88] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(inc h 20 6 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 51 7 (by decide))⟩,(cycle h [11, 12, 27, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(prev h 40 7 (by decide))⟩,(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 26 6 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0xbad6e238)) (leaf 0x1422744a88d)) (.fork (.fork (leaf 0x1821041e839) (leaf 0x112e1e26a)) (leaf 0x1f23c4748e7))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xe7dc8250)) (leaf 0x1171bf)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x146685286)) (leaf 0x4007f8fa1ec3b86f07e)))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0xd3da0246)) (leaf 0x17e2c45788f)) (.fork (.fork (leaf 0xb215c24819) (leaf 0x12a64d498)) (leaf 0x1f23d4728b5))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xfc5f125c)) (leaf 0x1b235469895)) (.fork (.fork (leaf 0x14a23442883) (leaf 0x14f8ee)) (leaf 0x7a0ec1682b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0xc758730c)) (leaf 0x15a29442825)) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x11ee36270)) (leaf 0x1fa3b4728cd))) (.fork (.fork (.fork (leaf 0xd20e414825) (leaf 0xf35df258)) (leaf 0x1b63346588b)) (.fork (.fork (leaf 0x1fa2043e875) (leaf 0x1576a754c)) (leaf 0x3906a0cc19021022)))) (.fork (.fork (.fork (.fork (leaf 0x720840c815) (leaf 0xdcdb224a)) (leaf 0x1ee2dc598a7)) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0x134e6227c)) (leaf 0x1fa3ec758db))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x108e0a264)) (leaf 0x1fa3746a8cd)) (.fork (.fork (leaf 0x1a62cc49883) (leaf 0x15787e)) (leaf 0x2023fc7c8f7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(inc h 3 1 (by decide))⟩,(up h 78 [80, 74, 70] (by decide))⟩,⟨⟨(up h 32 [30, 28, 96] (by decide)),(inc h 28 2 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(inc h 15 7 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 42 7 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(inc h 10 2 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(prev h 34 7 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 21 6 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩,⟨⟨(up h 66 [65, 70, 82] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [21, 22, 29, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(prev h 6 5 (by decide))⟩,(up h 82 [86, 66, 18] (by decide))⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(inc h 31 5 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 52] (by decide)),(inc h 19 2 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨⟨(up h 62 [64, 58, 126] (by decide)),(prev h 47 6 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 28] (by decide)),(inc h 12 6 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(inc h 37 7 (by decide))⟩,(up h 125 [126, 117, 109] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 25 3 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩,⟨⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [123, 124, 127, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0xc0d7a2f2)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xae13c24847) (leaf 0x11862926c)) (leaf 0x1f63ac718cb))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0xeddd4254)) (leaf 0x19a31442845)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x14fe9828c)) (leaf 0x5b036)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xd85a9350)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x12fe584ae)) (leaf 0x1111f7))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1025fd260)) (leaf 0x1f236464859)) (.fork (.fork (leaf 0x13a23445885) (leaf 0x153876)) (leaf 0x1ca38c32863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0xce595242)) (leaf 0x15a2ac5182b)) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x124e42482)) (leaf 0x1e23bc768b1))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0xf7de825a)) (leaf 0x370680cd1943104604c)) (.fork (.fork (leaf 0x1fe2043f83f) (leaf 0x14c868)) (leaf 0x19e23c2780f)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x12789e)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0xda19431845) (leaf 0x13be704de)) (leaf 0x1fa3b46e87d))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x10ce12422)) (leaf 0x1ce38c51863)) (.fork (.fork (leaf 0x1ae2dc4b817) (leaf 0x63e)) (leaf 0xb55632c4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(prev h 4 6 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 29 6 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(inc h 45 5 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(prev h 11 4 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(prev h 36 4 (by decide))⟩,(bitC h 58 1 2 (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 23 4 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩,⟨⟨(up h 70 [69, 66, 78] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [49, 50, 113, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(inc h 8 5 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(prev h 33 3 (by decide))⟩,(up h 120 [119, 118, 88] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(inc h 20 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨⟨(up h 63 [64, 31, 127] (by decide)),(pinD h 51 0 (by decide))⟩,(cycle h [7, 39, 71, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(prev h 39 7 (by decide))⟩,(up h 126 [118, 110, 62] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 26 4 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩,⟨⟨(up h 75 [91, 107, 11] (by decide)),(finish h)⟩,(prev h 1 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0xbdd742e6)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0x18a13424845) (leaf 0x114e22442)) (leaf 0x1f23a4648a9))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xeadce252)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x1458da)) (leaf 0x2023f47c8c1)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xd5da4346)) (leaf 0x360300588ae1582a048030)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x12d653278)) (leaf 0x1fe3e47b877))) (.fork (.fork (.fork (leaf 0x760cc11813) (leaf 0xfedf625e)) (leaf 0x1b235c69897)) (.fork (.fork (leaf 0x14e25c47887) (leaf 0x173ee05be)) (leaf 0x19a32c2684b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0xcad8e240)) (leaf 0x1ce2dc53887)) (.fork (.fork (leaf 0xc214426849) (leaf 0x121e3c272)) (leaf 0x1e23bc7586f))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xf55e33c4)) (leaf 0x1ba344668c5)) (.fork (.fork (leaf 0x1fa1f42e83d) (leaf 0x15deb4294)) (leaf 0x11e21c07807)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0xdf5b724c)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0x13866927e)) (leaf 0x3f43f87d8f21d43685d07a))) (.fork (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x10ae0e264)) (leaf 0x1fe37c6d85f)) (.fork (.fork (leaf 0x16a2744a885) (leaf 0x18ff1862e)) (leaf 0xb2d5e2ba))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(prev h 3 7 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(prev h 28 6 (by decide))⟩,(up h 116 [124, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 128 [126, 124, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(prev h 10 6 (by decide))⟩,(low h 88 [87, 86, 84, 96, 72, 24] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 35 6 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 9] (by decide)),(inc h 22 4 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩,⟨⟨(up h 67 [71, 75, 83] (by decide)),(prev h 55 7 (by decide))⟩,(cycle h [37, 38, 101, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 7 5 (by decide))⟩,(up h 83 [91, 67, 115] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 32 4 (by decide))⟩,(up h 119 [120, 117, 55] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(prev h 19 6 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩,⟨⟨(up h 62 [46, 30, 126] (by decide)),(inc h 49 5 (by decide))⟩,(cycle h [3, 7, 67, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(inc h 13 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(inc h 38 7 (by decide))⟩,(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 25 7 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩,⟨⟨(up h 74 [78, 66, 90] (by decide)),(prev h 63 7 (by decide))⟩,(prev h 0 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0xc3d8023c)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0x18e12423807) (leaf 0x11be3026e)) (leaf 0x1fa3c4768e5))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0xf0dda256)) (leaf 0x1ce35c63887)) (.fork (.fork (leaf 0x1fa2043e87b) (leaf 0x153ea053e)) (leaf 0x73)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x12589a)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x13e8cc)) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x105603404)) (leaf 0x1f637c6d8d3)) (.fork (.fork (leaf 0x19e23c4580f) (leaf 0x1558fa)) (leaf 0x1ba3344e88d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc07807) (leaf 0xd1d9c244)) (leaf 0x1622b45582d)) (.fork (.fork (leaf 0xee1642b853) (leaf 0x128649490)) (leaf 0x400788ee1d834058070))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x12e8ac)) (leaf 0x1ae35469853)) (.fork (.fork (leaf 0x1021fc3e841) (leaf 0x168eca29a)) (leaf 0x14226410819)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1288a0)) (leaf 0x1822fc5b8af)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x141e7c284)) (leaf 0x1fe3ec778bf))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x10f617268)) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1b62ec4e89b) (leaf 0xb8569236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(inc h 5 5 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(inc h 30 6 (by decide))⟩,(up h 118 [120, 114, 126] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(inc h 18 4 (by decide))⟩,(up h 99 [107, 115, 67] (by decide))⟩,⟨⟨(up h 62 [61, 64, 126] (by decide)),(prev h 46 6 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 37 1 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 24 3 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩,⟨⟨(up h 71 [69, 103, 7] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [70, 78, 102, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 23, 71] (by decide)),(inc h 9 5 (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(prev h 34 3 (by decide))⟩,(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩,⟨⟨(up h 64 [63, 62, 32] (by decide)),(inc h 52 6 (by decide))⟩,(cycle h [12, 16, 76, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 41 5 (by decide))⟩,(up h 127 [125, 119, 95] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(inc h 27 2 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x11c808)) (leaf 0x1422744d81d)) (.fork (.fork (leaf 0x1821041f821) (leaf 0x13583a)) (leaf 0x1ce38c638a7))) (.fork (.fork (.fork (leaf 0x14218410819) (leaf 0xe75c7250)) (leaf 0x1fe2fc5b83f)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x145683286)) (leaf 0x4007f8fa1ec3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x123816)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x129e4c496)) (leaf 0x1fa3e47a8b5))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0xfbdf025c)) (leaf 0x1b2354698c5)) (.fork (.fork (leaf 0x12621441803) (leaf 0x16ced229c)) (leaf 0x720dc14827))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0xc6585308)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x11e635270)) (leaf 0x1e23b4668ad))) (.fork (.fork (.fork (leaf 0x720c414827) (leaf 0xf25dd3b8)) (leaf 0x19e3346584b)) (.fork (.fork (leaf 0x1fa1f43d85d) (leaf 0x156ea6290)) (leaf 0x3905a0ac15021012)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xdc5b124a)) (leaf 0x17e2dc59897)) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0x13466127c)) (leaf 0x1fe3f47d8bb))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1328b4)) (leaf 0x1ba36c6689d)) (.fork (.fork (leaf 0x1a62cc4b893) (leaf 0x188f0a2ac)) (leaf 0x1e23b4688cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(pinD h 3 0 (by decide))⟩,(up h 78 [77, 80, 14] (by decide))⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 48, 80] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 42 5 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 34 6 (by decide))⟩,(up h 122 [124, 126, 90] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(inc h 21 5 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩,⟨⟨(up h 65 [66, 73, 1] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [19, 20, 27, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(prev h 6 3 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(inc h 31 4 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 28] (by decide)),(prev h 18 7 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩,⟨⟨(up h 62 [61, 46, 126] (by decide)),(inc h 47 5 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 12 5 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(inc h 37 6 (by decide))⟩,(up h 125 [126, 127, 93] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩,⟨⟨(up h 73 [75, 89, 105] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [102, 104, 118, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0xbfd7823a)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xca13422805) (leaf 0x11762726c)) (leaf 0x1de3ac718cb))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0xecdd23a2)) (leaf 0x1aa33462885)) (.fork (.fork (leaf 0x1f21e43a859) (leaf 0x1468dc)) (leaf 0x5602c)))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0xd7da834e)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xfa1842e855) (leaf 0x12f65727a)) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1015fb260)) (leaf 0x1f23646a899)) (.fork (.fork (leaf 0x13623c4688b) (leaf 0x17a6ed2a4)) (leaf 0x1021f43085d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0xcd593242)) (leaf 0x1622a444829)) (.fork (.fork (leaf 0x1a615429813) (leaf 0x124641274)) (leaf 0x1e23bc6786f))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0xf75e725a)) (leaf 0x3b06e0d019a3284604c)) (.fork (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0x161ebc296)) (leaf 0x13e23c0f80f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0xe0dba372)) (leaf 0x1f62ec5989b)) (.fork (.fork (leaf 0xea1a432863) (leaf 0x13b66f280)) (leaf 0x1fa3ec7687d))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x10c611420)) (leaf 0x1ca38c51863)) (.fork (.fork (leaf 0x1ae2dc4b887) (leaf 0x2bd)) (leaf 0xb45612c0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(inc h 4 4 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(inc h 29 4 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(prev h 17 3 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩,⟨⟨(up h 60 [58, 44, 124] (by decide)),(pinD h 45 1 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(prev h 11 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(inc h 36 3 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(inc h 23 2 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩,⟨⟨(up h 69 [70, 71, 77] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [46, 48, 62, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(inc h 8 3 (by decide))⟩,(up h 84 [88, 68, 20] (by decide))⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(inc h 33 2 (by decide))⟩,(up h 119 [120, 103, 55] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(inc h 20 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(inc h 50 6 (by decide))⟩,(cycle h [7, 15, 71, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(prev h 13 7 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 39 6 (by decide))⟩,(up h 126 [125, 118, 62] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(prev h 26 3 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩,⟨⟨(up h 75 [67, 91, 107] (by decide)),(start h 6 (by decide))⟩,(prev h 1 2 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0xbcd722e2)) (leaf 0x1ba2744a81d)) (.fork (.fork (leaf 0xca13424845) (leaf 0x114621440)) (leaf 0x1f23c4748a9))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0xe9dcc252)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0x1de1fc3784f) (leaf 0x149e8c288)) (leaf 0x2023fc788c1)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0xd55a3344)) (leaf 0x1e230458891)) (.fork (.fork (leaf 0xf61742d853) (leaf 0x12ce52278)) (leaf 0x1fe3e47b8d7))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xfddf425e)) (leaf 0x1b235c698c7)) (.fork (.fork (leaf 0x3104a08c11021441004) (leaf 0x1736df2a0)) (leaf 0x19231c24847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0xc9d8c240)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x120e3a272)) (leaf 0x1161ed))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xf4de23c2)) (leaf 0x1ba334658c5)) (.fork (.fork (leaf 0x1fa1f43a83d) (leaf 0x14a864)) (leaf 0x5a09406805)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xdedb624c)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0x13766727e)) (leaf 0x1fe3ec6d8bb))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x10a60d264)) (leaf 0x3b83f0700dd1b43506605c)) (.fork (.fork (leaf 0x16a2644a885) (leaf 0x158900)) (leaf 0xb1d5c2b6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(prev h 3 5 (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 28 5 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(inc h 16 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(up h 55 [63, 39, 119] (by decide)),(inc h 43 7 (by decide))⟩,(up h 128 [127, 120, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(prev h 10 5 (by decide))⟩,(up h 88 [96, 72, 120] (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 35 5 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 22 2 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [35, 36, 99, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(inc h 7 3 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 32 2 (by decide))⟩,(bitC h 53 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(prev h 19 5 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩,⟨⟨(up h 62 [58, 30, 126] (by decide)),(pinD h 49 0 (by decide))⟩,(cycle h [2, 6, 18, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 13 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(inc h 38 5 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 25 6 (by decide))⟩,(low h 110 [109, 112, 106, 102, 126, 46] (by decide))⟩,⟨⟨(up h 74 [76, 66, 90] (by decide)),(pinD h 63 1 (by decide))⟩,(prev h 0 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0xc2d7e23c)) (leaf 0x1c62cc558a3)) (.fork (.fork (leaf 0xce12423807) (leaf 0x11ae2e26e)) (leaf 0x1e23b4758ad))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xf05d9256)) (leaf 0x1ce32463847)) (.fork (.fork (leaf 0xfe1ec2d83b) (leaf 0x15369f28e)) (leaf 0x6604c)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xd9dac356)) (leaf 0x1ea2d4598a5)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x13165b4b4)) (leaf 0x4007c8f41d03605c078))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x104e02262)) (leaf 0x1ba36c6989b)) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x181efc2a8)) (leaf 0x19a31446885))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0xd0d9a244)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x13b8c6)) (leaf 0x400788ec1d034058070))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xf95eb3d4)) (leaf 0x1e234466851)) (.fork (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x14d8ea)) (leaf 0x820e410819)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0xe45c124e)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x1428d4)) (leaf 0x1fe3ec7b8ef))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x10e615428)) (leaf 0x1ea394718a5)) (.fork (leaf 0x13a26c4981b) (leaf 0xb7567236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(inc h 5 3 (by decide))⟩,(up h 81 [85, 89, 113] (by decide))⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(inc h 30 4 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 18 3 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩,⟨⟨(up h 61 [63, 45, 29] (by decide)),(inc h 46 5 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(prev h 11 7 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 36 7 (by decide))⟩,(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(inc h 24 2 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [66, 70, 98, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(inc h 9 3 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 34 1 (by decide))⟩,(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(prev h 20 7 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(pinD h 52 1 (by decide))⟩,(cycle h [12, 16, 28, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 127 [125, 123, 119] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(prev h 26 7 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 2 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0xbbd70238)) (leaf 0x1422744a81d)) (.fork (.fork (leaf 0x18210418821) (leaf 0x11361f43c)) (leaf 0x1f23c4748e5))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x129822)) (leaf 0x1822fc588a1)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x1448d8)) (leaf 0x2023fc7e8f9)))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0xd45a1340)) (leaf 0x1e2304588af)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x13c8c8)) (leaf 0x1f23d45a875))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xfcdf225c)) (leaf 0x1ba35469895)) (.fork (.fork (leaf 0x18a29446885) (leaf 0x16fed85ae)) (leaf 0xfa1b41e82d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0xc8589310)) (leaf 0x348390560a814a28842024)) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x11f63746c)) (leaf 0x1da394668ad))) (.fork (.fork (.fork (leaf 0x1520e418829) (leaf 0xf3de03be)) (leaf 0x1d63346588b)) (.fork (.fork (leaf 0xfa1d43685d) (leaf 0x157ea854e)) (leaf 0x1201c02803)))) (.fork (.fork (.fork (.fork (leaf 0x1320e40c815) (leaf 0xdd5b324a)) (leaf 0x1ee2dc59837)) (.fork (.fork (leaf 0x1be1842f81f) (leaf 0x13f84e)) (leaf 0x1fa3ec6d8bb))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x10960b264)) (leaf 0x1fa3746a89d)) (.fork (.fork (leaf 0x16a2644a893) (leaf 0x18bf102ae)) (leaf 0x119882))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(inc h 3 3 (by decide))⟩,(up h 78 [80, 74, 14] (by decide))⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(prev h 28 3 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 128 [127, 126, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(prev h 10 3 (by decide))⟩,(up h 88 [87, 96, 120] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 122 [124, 90, 58] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 21 7 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩,⟨⟨(up h 66 [70, 82, 98] (by decide)),(prev h 54 6 (by decide))⟩,(cycle h [22, 30, 54, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(prev h 6 7 (by decide))⟩,(low h 82 [81, 84, 86, 66, 114, 18] (by decide))⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 31 6 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 84] (by decide)),(prev h 19 3 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨⟨(up h 62 [58, 54, 46] (by decide)),(prev h 47 7 (by decide))⟩,(cycle h [1, 2, 3, 4] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 28, 76] (by decide)),(inc h 12 7 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩,⟨⟨(up h 47 [48, 15, 111] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 25 4 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩,⟨⟨(up h 74 [73, 76, 90] (by decide)),(inc h 62 6 (by decide))⟩,(pinD h 0 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x11e80c)) (leaf 0x1c62ac528a3)) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x13783e)) (leaf 0x1d638c658ab))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xeedd63aa)) (leaf 0x10f1c5)) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0x150e9a28c)) (leaf 0x60040)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xd8daa352)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x1306594b0)) (leaf 0x1181f7))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1035ff260)) (leaf 0x1141d9)) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x17def42a6)) (leaf 0x1d638c35863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0xcf597242)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xba15429815) (leaf 0x125e44274)) (leaf 0x1e23bc688b1))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0xf85e925a)) (leaf 0x3b06e0d019a3286208c)) (.fork (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x164ec2298)) (leaf 0x1322540c815)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0xe25bd24e)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0xea19431825) (leaf 0x13e6754e8)) (leaf 0x4007e8fa1d83705e07c))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x10d613424)) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1b627c4e89b) (leaf 0xb65652c8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 81 [82, 85, 113] (by decide))⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(prev h 17 7 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(inc h 45 7 (by decide))⟩,(filled h 31 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(prev h 11 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(prev h 36 5 (by decide))⟩,(bitC h 58 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 23 6 (by decide))⟩,(bitC h 43 1 3 (by decide))⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [49, 53, 113, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(inc h 8 7 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 33 5 (by decide))⟩,(up h 120 [119, 104, 88] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(inc h 20 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 51 5 (by decide))⟩,(cycle h [10, 12, 74, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(inc h 14 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(prev h 40 5 (by decide))⟩,(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 26 5 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 1 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x11d88a)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xaa12422805) (leaf 0x115623444)) (leaf 0x1f63b4758e3))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x12a824)) (leaf 0x19a32462885)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x14c69128a)) (leaf 0x2023e4788c1)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0xd65a5348)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x12de54278)) (leaf 0x1f23dc738b7))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0xffdf825e)) (leaf 0x1ee35c69897)) (.fork (.fork (leaf 0x3103205409812022443008) (leaf 0x176ee62a2)) (leaf 0xfa1b42e84d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a04406805) (leaf 0xcbd90240)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x122e3e272)) (leaf 0x1e23bc7386f))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xf5de43c6)) (leaf 0x1da3746684d)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x15eeb6294)) (leaf 0x1322240c809)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0xdfdb836e)) (leaf 0x17e2ec5989b)) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0x1408d0)) (leaf 0x1121fb))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x133836)) (leaf 0x1fe37c6785f)) (.fork (.fork (leaf 0x1aa2d44e895) (leaf 0x2b5)) (leaf 0x11a804))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(prev h 28 7 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(inc h 44 5 (by decide))⟩,(up h 128 [124, 120, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(prev h 10 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 35 7 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(inc h 22 6 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩,⟨⟨(low h 68 [67, 72, 76, 84, 100, 4] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [38, 46, 54, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 22] (by decide)),(inc h 7 7 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 32 6 (by decide))⟩,(up h 119 [120, 115, 55] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(prev h 19 7 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 49 7 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(prev h 13 5 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(pinD h 39 1 (by decide))⟩,(bitC h 60 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 111 [103, 127, 47] (by decide))⟩,⟨⟨(up h 74 [78, 90, 106] (by decide)),(start h 2 (by decide))⟩,(pinD h 1 0 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0xc458123c)) (leaf 0x16a29451885)) (.fork (.fork (leaf 0xd212423845) (leaf 0x138840)) (leaf 0x1e23b4728ad))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0xf15db256)) (leaf 0x3a06c0d019231044048)) (.fork (.fork (leaf 0xfa1ec3a85d) (leaf 0x1546a1540)) (leaf 0x7e07c)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0xdb5af24a)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x13365f27c)) (leaf 0x4007c8f61e83a05c078))) (.fork (.fork (.fork (leaf 0x820e414819) (leaf 0x106605262)) (leaf 0x1b634c6589b)) (.fork (.fork (leaf 0x1a625c4a893) (leaf 0x1857032aa)) (leaf 0x2023fc608bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20440780d) (leaf 0xd259d244)) (leaf 0x1da2b45282d)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x128e4a492)) (leaf 0x400788ee1d83a068070))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xfadee25c)) (leaf 0x1aa34c49853)) (.fork (.fork (leaf 0x1021fc30841) (leaf 0x14e86c)) (leaf 0x1422741081d)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xe5dc4250)) (leaf 0x1fe3045f8b7)) (.fork (.fork (leaf 0xd219c24829) (leaf 0x142e7e284)) (leaf 0x1fe3dc778bf))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x110619268)) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1b62744d81b) (leaf 0xb8d6a2d2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(inc h 5 6 (by decide))⟩,(up h 82 [81, 90, 66] (by decide))⟩,⟨⟨(up h 36 [35, 34, 52] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(inc h 18 5 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 62 [61, 58, 46] (by decide)),(prev h 46 7 (by decide))⟩,(filled h 61 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(inc h 12 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 37 4 (by decide))⟩,(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 28 [32, 20, 12] (by decide)),(inc h 24 5 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩,⟨⟨(up h 73 [74, 75, 105] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [95, 96, 127, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 40] (by decide)),(inc h 9 6 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(prev h 34 4 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 21 3 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩,⟨⟨(up h 64 [63, 48, 32] (by decide)),(pinD h 53 0 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(inc h 41 7 (by decide))⟩,(up h 127 [123, 119, 95] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 27 4 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 2 4 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x242c6ba890d11ea35cc47088cb1ada20dc4248d7110b221a443e4d7591f623e43bd88a09ae723ec47c877f11a535c66ae8d611802356c47d88cb119a22ec45688971ada20dc424885910d221e420088729adb22ec47d8403106135ae6998d6b11ed34ce4748d3311d535ae6b58d651ad2239447388d31ada21ec44d8bf9119635be45c877d11752fe65fc88b09adb234c438877110e535a66b28d69110135966b28d5b10d535966b28c0110b535966b08d65109535ae6ae8d6a9ac335746b088389abb357469788249abb35746b38d59101e204440388090ff21f943ef87550fc135ae6b58d611aca35a46ad8c0111a22fe445888cf117620e4425885b10d6220444d887b10fa21cc4348859109220dc204883097f335a46ae8d2f1ac235946008d5b1abe2fe46b1887f101e226441288b310722254425887b10b621aa6b4cd691ab621b26b4cd69180221726b4cd651ad221326b2cd611aca20f26b0cd611a5e209a6b0cd5d1ac220526aecd671aba1fea6b3c7f31a5a1fd26b1cd63114135ae6b58d5b180235a46b28d2f1ac222d445b88a11abe22645fc887f10da2174426883d104e204c6b1c8070ebe20225fcc8a110e21dbc4394d5f9142221c3ba88889ad735ac6b28d691ab630046978d5d113a227c44388891abe209c41e884d10ba21b443f888110e221ac42d884b107220945fc87fb101e030c4034bf98fe62fe43fa4d5f9ac23574409881510121fec64487f49ad735ac6ad8c011ad235946978d611aba3564441888510e221b442e884d107620f441788271026205440387fd00361f7c3f24d659a5e35944144d2f903a34bc40f4d6b9ab635ac4374d5b90c234e44314d6b980235ac42f4c0190a234c44294d6b9ad235ac4274d699ad2359441f8841105e20a440e8c01103d35ae6b58d69108535ae6b58d5b105935ae6b58d5f103535ae6b58d63100935ae6b58d670fe135ae5f48be70fb935a66ad8d651055356e6af8d5b1031357e6b18d5f1005358e6b38d630fdd359e5f38be50fb535966ad8d61102d356e6af8d5b1001357e6b18d5f0fd9358e5f28be30fb135866ad8d5d0ffd356e6af8d5b0fd5357e5f18be10fad35766ad8d590fd1356e5f08bdf0fa935665ef8bdd0fa535566aa8ba09aaf2e7c6aac73b173935266a48a609aa7352452f4d519a9229726a7cd4914b535366a48a589a97295c6a4c73114a9351e00487af0015351600487ad0015350e00487ab0015350600287a5000d34fe00287a3000d34f600287a1000d34ee0048781001534e6002876d000d34de000876b000534d60008769000534ce0008767000534c60008765000534be0008761000534b6000875b000534ae39e87330e9934a639d87310e95349e399873d0e913496398873b0e8d348e317800a9a4318b40054d1f8c56002a68ec6290015346e313800a9a3318940054d178c46002a68ac6210015344e30f800a9a2318740054d0f8c0e002a686c6050015342e301800a9a1318040054d078bfe002a682c5fd0015340e2fc800a9a0317dc0054cff8bea002a67ec5f3001533ee2f8800a99f317bc0054cf7801617b40044cf5801617ac0044cf3801617a40044cf18016179c0044cef801617940044ced8016178c0044ceb8b82001a674c5bf000d339e2de800699cb16ec0034ce38b72001a670c5b7000d337e2da800699bb16cc0034cdb8b3e001a66cc59d000d335e2cd800699ab16640034cd38b2e001a668c595000d333e2c88006999b163c0034ccb8b1a001a664c58b000d331e2c48006998b161c0034cc38b0a001a660c0070b06001265fc0070b02001265ec0070afe001265dc0070afa001265cc0070af6001265bc571000532d624680029967122c0014cb18912000a657c439001532b621b800a995710d40054ca98866002a653c43100153296217800a994710b40054ca18796001a64fc3c9000d32761e3800699370f140034c998786001a64bc3c1000d32561df800699270ef40014c9180060eec0004c8f8752000a646c3a70005322e1cd800299130e640014c87860a0022642c2fd0011320e17d800899030be40044c7f85ee002263ec2f5001131ee179800898f30bbc0044c7785da002263ac2eb001131ce174800898e30b9c0044c6f80120b940054c6d80120b8c0054c6b80120b840054c69853a0012633c29b0009319614c800498c70a5c0024c618506001262fc2810009317613f800498b709f40024c5984f6001262bc2790009315613a800498a709cc0024c5184e20012627c26f000931361368004989700141358006989300141348006988f00141338006988b00141328006988709540004c4184a6000261fc251000130f60c38000987706140004c39822a002261bc113001130d608880089867043c0044c31821a0022617c10b001130b60798000985703c40004c2981de0002613c0ed0001309604880049847023c0024c21811a001260fc08b0009307604480049837021c0024c19810a001260bc0830009305603f80009827000403e80029823000403d8002981f000403c8002981b000403b80029817000403a8002981300040398002980f015c0004c0580aa0002601c05300013006028800097ff013c0004bfd809a00025fdc03500012fe6019800097ef00c40004bf5805e00025f9c02d00012fc6015800097df00a40004bed804e) (ReplayFast.packedGroup 6 0x3c5c33d4f0f9e1e3c2278bc2631dc21cd278acd7100da3c22789c287051a3bfa788c70b0e813c3e39b87b70ad93c3623b815f0e593c2e377873e9e13159c39b4eed8e0a1d02779cef31dd93c1e378873e9e0b1c9c3ab817a9e0713dc27f872d03221caa780c2b90582349274ec4411d3939f61bc8e7c9dff035406c8d249dfb1cac27984d8984b1cb40e68c2503a13bee09e81311a513be624184811a3a37ea77bc3610e7d3bd62a2854f0e893bce0fe84f90e593bc639784270a253bbe0fd82030e5e3bb6280872a9dd71cfc363870f1bf13ba638e86430dd93b9e06e8e5b1a493b9609b813b0e853b8e12787369dc319f43e1867a9dbf0b2c3a14edd812a027c6924edb9db60ce43a04edb8d921b6439f83350e593b6639f86c30c661bca76bc6171c061afa76ac2db0e713b4e76987531b113b4e3928c171846007a768cceb1a4d31966278c65182e3492767c5ab1d713b367568ea51bd13b2639c82c117f23b24765c5770e6d3b2639c825f17f13b1e24f84a51d8b073c3964ec389221264393811d02ed3b0674d87369d7f1d0438a869909fe1c2275ec73704b63aee10c824e990f1c9c0bb8181185e321c6944eb98c2a1ada75bc09b0126349275ac43f094e130a759c2470e693ac621087bb08453abe18783609d5b197432c8d2a9d5712442884ea98e7e0dec0ec832d1d4f0d943cf83629d4b197c32d8d2a9cdf1cfc150832b06f239bc751c78f06c53a7e08d8e9e9d43398424f872c9d3f047409087251d3b0f6c25d4e9b8e4e191c24884809d33069c34784ba9d2f0f6c22084c09d2b1c943ac8e909d270d9c39f4e9180421c92747c73f0d0e38ae2e88e2a9d073a0c5834e8d9d062c12740ce8116c93a2e7408b669d133a0c5844e879d062c2a742ce8116d13a0e5808d3f16053a065b08d4516c539fe72f8d2709461302710c46d1c4139f615c82a105b539ee39584f3093e0fec72f8cd719aa135a717ce2f163d39e67178b1c9cef38bc5904e759c5e2c8a739cb31059a2cca738c2a704ed39be39f82a106f20cac1b34e6d9cbe349c1fa841c9cab380c34c8e550e8139ae6a182f09c03380421380d09cd30ffc2e3841e9ccf13dc28a4e6586f21d02731c4950ced3986276872c9cbf0f441ef8d269cbb17542e9873f056a1cda72acd3f1ca9396e1fe80df0e59396639784270a21395e69f831f1cab0b041424e538d0e1a3c728c35d0e7d393e19683609c9b092c39a4e4b89e61452724c2910e69391e6eb86b71a0e183c6954e45851e0a246924e438e5e1c54720c4ff0a2931663a08c5718b20dca6c0c71b1b0138fe35d86b90d0e1a3c3918e3d86c61cfa71dc5ab0b52034271cc6870d1e38de1af873e9c6b120c3934d8f8e5a1cac2588d8e9c67109c2884e3182ba0c240bc4e2f9632350458d4de788e6379a716c6790cee34246888d2a9c5719443764ded9bda069c25d4e278d0e1c6c71386bd0992144a714c5c70b9a349a713c7290d0e12f2712c6850b96164a711c7070e8138862348d2a9c3f1ca470ec49f097d386e35d87cb0d6d38466a1863d1c2138663a0870319ca1c2270bc3b30ac538562d285a11a4d384e131863b0ced384629485fa9c1f0b6c3ce8bf8992b32546934e0d8e56136426984a319b2349a705c72b0942116426c4e0987c6135a703c1f303fa362a702c3970e49380e351869b0e560c843a04e01820e1ce26ffc2ab1bfb0edc39b4dfb888e10f46954df98e7e1a1c3794df78de61cfa6fac727025605da6f9c32f0db21d026f8c72702fe37be0ab815d1a5137b609084490e4d37ae03687369bd30dd43a04de788ee05646958de59a8a34a26f1c65d0c1619f26f0c3730e81377e18886490e4d377639780fb0a21376e07e80ff1bb314443974dd78d7a1f2435d4dd58d1e0c743944dd397b62faa6e8cbd917d534de69b8ada9b9f34dc56c4dcd9a6e2b5a6e5cd3715a9372669b8ad29a6b34d44d04dc79a6a267a6e2cd351339370e69a899a9b8334d44cc4dbf9a6a265a6b5cd6b125d35b66b6891a9b7b35b448c4dbb9ada245a6dccd6d122936de6b689129a6734cc47a4db59a6623ca6d9cd3311e136c669988ee9b5f34cc4764d699ad2238a6d6cd6911c135966b288c89b5735944634d619ac2224a6d4cd61112135f66be88769b4f35f443a4d5b9ab6219a6d2cd5b10c9300660088569b47300442a4d5d9aba211a6bbcd77106936866bb88329a5f34bc4114d9f9a5e20826b3cd670ff136766b387f69ab335643f34d9b9ab21f926cccbdd0fa1365e39e86da9b2b1cf43544d938e6614b26c8c73b0341363e39d819e9b1b1c9400e874f003d362e28a872e9b1300943924d878e5a0cb40ab819d03a1361639481f903ea1cac396849f0979360e34386be9b031a1c35b4d7f8e6a086412d82469a6f2b3c69b8ad09a6b264c69a899497f30b5c39c4d699aca23346b48bf89af302e405d872b1a4a0fac69e8d269acb35846b28d789ad335946b4889a9ac335f46b088789acb35846b2887c9afb21c44398d7b87ba02843924d79912e22b44578d5f112135866b08d5b10d135866b08c0110b135866ae8d61109135766bb8d5d106d35de41788311ae30ed41dc872500d61c9a6b5cd6d1ad624726b6c90f1a7624426b5cd6b1ad2359448588f91aea35b445888991136221c43d80c110e135b66998d6b1aba35846008d651ab6)) (q (ReplayFast.packedGroup 6 0x40f626c872aa07713543955039897e1ca281bc4bd0e5140d6376873ea06715ac39b50319a82170a817c5650e6d40b66a38630a05734e41e64d79815a35e2814cd450c11409e69f8284a04b0dc43a0502383961cb2810c3770e81407e2b48736a03b15b439b501b9a8617ea80cc3950e4936567018d949a6334c4040501782fe1c9a80ac17d0e4d404e0c08726a02305dc393500f85be1ce2806c3650e7d402e25d8728a0130b5439c50079a7a09da802c2dd0e71400e00e8724a003150439a4fff8a7e1cd2654cd1d1951379e0b08de69ffb064c258872a9ff71a2c7fcc60f0d7d3fde2b187369be73b6c6f9872c9feb02ac05b8d249fe734f42c94ff18cc2198c3a24ca99a1632a27c5c41b0846330c6708f8a9acf359c4064f879f0e269a7f7cf8713513fb67c389aa9fd727e44fe4fe993f227fa7f3c9f913f53f965108a249fc728845134fe19442288a7c2cf8514693f7e7c28a369fbb3e145194f839f062bea7edcf8315f13e067c08b2a9fb33e045944f7f9efe2d6a7ebcf7f16b93df67be8b6e9fab3df45b84f7b9ef62de27e9cf7b16f53d567aa8ba69eeb3dd45d74f779eee2ef27e8cf8713593f3e7c389ae9f9b27e45004fcb93f2280a7e4c9f914093f1e5108a289f8b28845154fc3944228b27e0cf8514713efe7c28a3a9f7b3e0c57e4fbb9f062bfa7dccf8116593ede7c08b2e9f6b3dfc5af4fb39efa2dca7d8cf7b16f93ebe7c389b09f5b3e1451e4fab9eee2efa6b6cd6d12593ea67aa8ba89f4f3dd45d84d6b9ad6251a7d2c47108d634aa7d1c313062a34a26f5c7270c8a19046f581789f431c9c32286411bd605da7cfc72700da0c3c0bb4f9d9dfe073a7cdc4910ced3e663a08cd119aa1c1a7cbc44d087e34aa7cac2950e71398e30b8e629f271a6435f4d698e4e35cc2418ca51ad13e4613187270cee3c5c3058ef89f1317447c44f8f9d3a1ca27c6c17b0e4d3e2e64f8d269f13190437a4ca9995234aa6d6c6410e6d35a668e8d2a9b371d04196872c9ebb1ca42518f5c9ab3127c2604d7587ea0fec6934d3385b21ce2697c4c10e5135de39484c1097612843458eac9ae712043934d639ac622a26b5cd6b1adb35b46b98d611afa356c6008d5d1aee34bc6b3880d100e34cc48388f91b52031c4434d739ae6359469989071aea22a26b9cd33121236d44838d7311b9358e6b18d5f1b5222aa6b1cd631ace20346978d771aba30046ad8d7d1abe22326b3cd671ab236643e787cd1b361f7c3a887e09a6734cc6b48dab117622e46d6877d11a53e1e7c38727134a124c4d14f879346063c4d24f859f0a1cb47c3872f146207dc5174f859f0a1d045188505145d3e1e5188ef3145d3e165188eef145d3e0e57a8d3d15ed3e065938e5d16493dfe5ab8d4316b13df65b6861916d53dee5ba8d4716ed3dde7bb872d1ef61cfc5dd8df317713dee5dc8bbb1eee3de6368872c9eef2eec76d8bb89eab2e8c5d28f550d121cfa7bacbab1c062eb27b9c2af05663c2a7b8c6150cfd3dbe70186991bc13db60a081390e853dae531852114c93da653a8a770a7214cc3a24f678d0e1af27b2c0af01621d0a7b1c6990d793d8604a809f1e013d7e205840d1e11316e3958c5d18b606aa7aec3cf09793d6e26b872a9d43084c3974f598e6e15b4208856899631cb42798cb09b2735046934f0d894a06643954f31880610147844f5189821ca27abcbcd17a13d4e7a98d1d1a2e3b2c33f867b1a4634847ab872f1ea207640f4872d08da1c9a7a8cd1d1a2e3b2c33f8d211ea21cdc12d86150e693d5e248850f0e4e3d5c7a8873704b6185439a4f579d9607b40f087290e5a06cc395849f0c2a398439a8403080a096c7844f539a3a345c765867b0cfe348c69086150e6a1e6412d825904c21cdc7a88f531cba17442028411081a17342b48f5707060de43978ebf03661caa7abcd1d1a2e19ec7ab8f310e4e063c6908f5105b63c341b18d930e5e084c0d8836d1eb1364e0c7850f036606f439587291b260cb47504cb1893e3982786cf5705b6347468b867b0cfe3cc4393818f1e1a34847a886150e6a1ef430c8d471baa012474f817f0302054419e8c73196206cc0de852b0e561ca425e824b1b26127c2528c8505961cb469481cb17fa3d2a74fc11b1d3e1ca27accd930e553d5e084842b0e5d3d565d18dd51749364e3a08ebf1e5e1cbc28382129963063c23d87351962324c68e8d211a8e33bc3928045044601640a8824b1b261e1c642852f0e5634a41c48f4b093a03dc24d82db05963afa7a9c7371a2e348c7848f0f1ae20edc3928727023a3c340c781809ea31cfc2e88f0a9dfb127c77e4f4f83a21cb27a6c1b30e553cc668b8d1d1a4211b424984910e5a1cbc798821303720e0c6fc87289e9704cc09787429e9308dc3a14f47882a104c7844f45897a0e4425f4f43826a05146944ecb84be3b2a7a0c30b1a513cbe79787409e7f1c9c094806503013cf62ba867e9e7706043b1817e9e7324c422b89329e0b1c9c782817e9e6f186433e4f358e6e159c3e085649e670a8c1548d249e6307d40f981f70e821cac797c6991e513cb63588f289e5734bc6bb4f298e121d02712c5271c493c9e0d687289e4b1d0c01f81509e47298c2958a649e4329d453b822f04761d0a78fc2c5050e0b7278ecf1905420a9c7808d251e370a1c5fc4f1985b20b541468f009e2f) (q (ReplayFast.packedGroup 6 0x3fb45a48fae9b3713cc27f8d9aa11b182c33e8d090d71422e3a084f70e5942266298d24a10f11f48084d5d893e410266ecff7203e330c66e8d269eab0cb43a08ead1e513ec602287249fff15d47ff4db98e5640fc821849f0d32366a7d9c5a31a4d34568198d151fed3dee1d787449b9337245704fd595222aaa740ca91154d352e5348a789a9f29a453f4fdd9fba353a73bce771a953ede7ee8d4a9fd3272c7f44fe793963f9a7c3cf8713713ee64a689669d1325344b64da3924a24da6dbc925127936be6d78db69f5b3eb46d18e891cef39dc7dc8fb71d023f547bd8fb29c4f389c3944f7b9ef63f4e7e98db91f62358c7aa4ee99dd21cfa6b3cd671ab936a66b38da89ac3359c6b04f799ace3de27d6cd671f59368e6b38da29d13359c7444e779ace39da7dccd671f713ede6b38fb69d03359c7404fd59ace3f527d9cd671f653dee6b38f7a9fa7359c7e94db99ace36e27d8cd671f613d566b38f549e57359c7954fa99ace3ea26b1cd671ac5421628686aea10717842ec50818bc216c283fc5e1074941f633483a2a0f71ab435550798d5a114a83bc6dd08a141d616880e2a0e70b4405f4d658646029a6b0cd611ac93de66b088c29b5336a47bc4f2b9e5622fa7d4cfa9117d35766ae88be9ef335744624d639aba358a7d5cfab179136667d58bc69aab2e4c6aa4d9f972235527e7cb931f9d3fbe5c88fce9f6b3ed45c34faf9f5e2e1a7ddcfbb1fdd3f867f08fee9b433eec59e4d37956e34da7c2cab71f09300655a8f849b4b2a2c54f4d5b95122a7a7e1ca8b154135266a48a729d1b3a345394fc99f923f0a743cfc91d0d39d673a8e869b4f270c4ed4db19386277269ac9771a693a2e4bb8e8a9ad735ac4af4db59ad625726d5cdab1b6935966b28db09e573cac4524d5d9aba22927d4cd5d1f5135f65e58bd09b3b1f7c6ce4dbf8fc236727d3c7df1f4d3f463f08fa69faf3f5c5c24f7f9efe2e0a7decfbd1fa13fbe7de8b3e9fdb3ef459c4f839f062cda7e8cf8316753f6e7ed8b349abb35744464d619aba3582795cd5d1e553eae5db8faa9eef2ed47bb4d55973635527e7cb991aa9355e5cb8d569f6b2d3c7da4faf969a3ed27ddcaeb1f753f865748fba9a6f2b3469b4f85959634da6e7cac91b9d3f7e5638dce9b9b2b146e64fc1958637326e5cac11b953efe55f8dca9b932af46e44fad9f5a29ea6d1cda314d53eb66d18a669a93294c6a44e8d94a235226a9ca4f1aa53a0e5268d529aa3292c6a84d4f9492353a6a6ca471a9d3a267448d4c9a97290c6a64da39b46352a744cda314893f0e50f8fc29d0f28747e14fc594363f1273cca191f893f1e50b8fc69c5f28547e34fe394263f8a7f2ca111fc539de73b8fe49fbb28347f24da39b463f7273bcda3141d3f264fb8fc89ceb27d47e44fcb93e63f2a7ecc9f11f953f364f78fcc9f0327b47e64fe993d63fa27f5c9e91fd13ee67dc8fea9fcf27947f54da39b463f9a7dcc9e71b47368c4e44fb7939a368e6d189b69d03368c4dd4d35931e34d2745c9911a69371e4c68dc69d0b262c6e34dc5931237127bec9871b89370e4c28dc29b83260c6e14fd59faa37027c3c97f1b81368e6d18f869fab26046d1cda312c93ece4b48da39b46252a7bdc94f1b47368c49a4fd39272368e6d189229b73368c4934dbd920a36f26ddc9031b753ec67d88db89b6f23fc6dc4da39b4636da7d8cda3120136d646f8db49b6323746da4db391b636ca7aacf551b6136be46b8db09b47368c6d74f5591b2368e6d188bc9ac7368c4604d619ac2358a6d4cda91ac5368e6d188a29f53229c6d1cda311153cae6d1888e9acf359c7954dd197aa37427bacbd71ba136763e68d9c9f4f1f3c6ce4d559aaa3e9a6abcd571ee935566aa8fa89aaf355c7aa4fb59f6a3ec27ebcfd71fa53dfe7bf8f7a9f6b3ed47d94fd79fae3f527bfcf7f1ef93ed67da8e849faf3f5c7454f7f9efe3a027dacb551f693f5e5a98fd69eff2d447bf4fbb9f763eda7decfbd1f713e0e7c18f809fb73f6c7ec4fbb9f7639d27decfbd1ced3e0e7c18e2e9fb73f6c73c4fbb9f762c5a7decfbd16293e0e7c18b129fb73f6c5884fbb9f763a1a7decfbd1d113e0e7c18e829fb73f6c7464fbb95e63eea7decaf11f793e0e5778f829fb72bb47ed4d4b9482352a7e1cfc31f593f167e28fbe9f8f3f1c7e04fe39fc63f7a7f2cfe51f093f767ee8a0b1fc13f9e4f18fe69a6b34d47d74dc79b8e3f3a6e2cdc51fa1370e6e18fec9b8337047f74f879f0e25f46df4db791fa36da6d7c8d51b5d35766ae8d7c9b47368c6d34d5d9aba356a6d1cda31b4935766ae8c009b47368c4228da11016367a6cecd9d1b321f8a76dcedb1ef141c63448dd50e7d374e5e98dd3179e2f345e58dd117ae1ed45ea4e7f9cfe1ca277ccef90e4d3c6678c87389f43190c7d04f1f9e3e1ce2712cd3d1c493d167a287289d3b3a743944e979d2e1ca2837ce4b0e5d39c669e8e709c6338c4393506d9af60292835cd7100dd41a628a872e9d2b3a546c44e7d9cfa1ce2833cd2d006d41960e9872ca0c7073439650619a76045a82fc1c90e5941760d5872aa0b70dbc3a0505989e21cb282bc5130e5d41562428726a0a7120c39350518a2e1cba827c4eb0e5941360bc8726a097092439a50498e061d02823c0230e49411600f8724a087134c395504189de1cb281fc4db0e55) (ReplayFast.packedGroup 6 0x258c4b091b388de059439651b1894e40e2818c5c50a9240c28d7c72b093e40fa8d6c3830e7142b618790aca3573c045fc51a98d0e186c2d486b69e830c1c7a04ecb9d961ce28d3c291008603426dec619064a1ada69ac7370aea3cd47fb8ce90a36349a7d6c57920113a8e39f8ea31d25368639f84f31b361cb40f08e3ca3131ce415c8ed49cb73b2c80450eda1da396a8c3d187231236827ded1891f793f6e8c48fdaa28b45148768fac9fa745148768fd29b6b36d469a4e8b9b6a3a2a6b3d0ed1acd36a68768da89e5743b47954fa9a1da3ea26b1d0ed1ac536de8a28db69ac335846de4f79a1da3de27f0d1891fc13eee8c48fba9f6b461c7da4da3a28a368a7d7d1871f5d3f5e8c38fd69eff461c7bf4feda3123fb27c1d1891f0539de87691451ced46968a28928a34745144954d6d9ada25126d6c2ad1b5a468615982af206930f6187873ea26715e42ba91332011381e777874109fe13dc3958e070e5937566ea86e31be638f2704ce090e552ffe808901717fe30f43a1519f862219f28cec5a323371a846eb51999c061a646f451978a96150c3a251958e821a64824519398b2317e62f8e4ca32335c41db9010a31f088c2908734a31b2a942a88aa2a317127c3944dab8232047c6944ff38a363fca6b7c7290e7e40dc805849f210e1cb420d832d1cba3bda6b5d1491d013ff60cb8ffd0e5936d66b68db5129235ac4988789126535868768d6111a635bc6d551499572452455d5189961a3e5458751879702377c5bf4d6d9ada45168a287251242049c48f5145a28a1c9c490844b123d451648f8121124135ae4a18d6a9b573de46d55107a20e451439a518599be349a665cccb1a4d38c68828e310e59460e39f8df320194606531822314c93e767ce872ca2ff058c396517d864e1ada8bdcc211a4945e639282192005377e6ef86450e7d45de39c825b055a40228bac6430e4e046c7d05173a23240f28b8c6bf0f8a1af287bc72702363e7a67cccf921ed45be2038de720b145b634f86b8a2d712a481b5169876211146b951678942451a672cce50df21bf47065165998e335c6ba51639f4637a28b0c3f11171457e0548d24a29f17448a78736a2bb09643a1515b82ba3d3a8acca770f2e29d28abca63045229928aac43b1ea1454e39486871f1d396e7bc88bb11720ffc72d515191760ff445c4e3192c6379c4b0504da09a38c40ab8d28a29f453412d8738a29b3974804514b910e02e44444e5b914236a472d8886a2932a943cd8aa29cb722846d48f79111222e472d8d78a28f1d046958ead0d4a3ca27c6c15b00ba3e327d3cfa7070e36728a2ca630a4a29928a1c6110a46406a8a0d04b0f2a39326c8c7291e1a364289fca77046a29d27d2c4a11a5535e61f18d789bcb37947d2513d888610ec695513b815a349289ac575226944e62818699207944de44383e3111144b61ff912ca26b1ce4899c2ad0e6d44c62228724a25f1ce412d9110a25b3b9c1fb8d3f1a4d44ae305867e991332241cf51298c161a7c35f512780ba018c3a1512581763492891cee71d8942ee34f903c9b270fac6c98d24a233117c88c5117a22e1cfa842c50b210a3652654c72d1a1632a469584b320b1413e3a08e61209e32b485d51218d8634aa88fc69d1a5544764998f431261446e5988b33057a0b14692511988b234aa88bc6c71e0d44565c58fa31711444e0df872ea2231ce41488f1f200a0af4692510f87fe0fdc693510387da440a886c25b200932768218c9d20793d267a4904aa2173fbc6cc510987de0fe43a2510794c6086c532510592c6057c4b0510387e61d12750c7771d41440610c8069200543fe36686391bed43f60c78726a1f735ec6c450f988ee11cc69550f799fa1ada87ac3d3083543ce0228d7ea1cf185c87350f1841e3762877cb8b17120c6418b8742a1db201c0258808a1d726cc78689b4a1b72a9455190db0a8e1d12874cb8b1d4a2e22873c6190c2a438c0248734a1cb24cc09f8930a01f0b1c12c900ea1c71e1c0a850e18236048408e900b07ae1c9286fc31b043a39aa7a4c22d1e91422639a904b1d6608c484450d18e4e056c86850dd9d9619da75dc73700d23aea86dcaa50aa62a8a86cca77047229d275dcebb0e6d435e3a0871f0d323afc33686bea083329c6529040a1ab329c651903ca16342c433e50d39d96096c33b86150e6932ae6559042a1a3016c82650cf9eda0542866c6991eb5432e837872aa10f35c484350c98d321caa863cd9b1b15431634586130a3a406a861cead0cfd3cb63368f2ca18318d469550bf9662427459950bd82364042683c6b71a0e1af285dcd2b1d5a42ea62dc5a91d713b9639582c31dca316a85dc6951e5142762ee909ca1730c0417f8d28a16f2e2c3328b88a16b182c69550b39a523bec17f81509c231a2c3078e10a1631f1c33c50af8e723b543cc8d32a1530de41c190a90e8142b62ba8736a15313dc85450ab8e2e3ab433d50a98e2a362a853c24302a13ffe39a85a90e6a147c30a839d1ffd3db67a58f6d1a5138b671686bea14b00fc3a150a38a6a428629887449abb1cb46f98d9b1ab9427e10f8d24a13b176c693509b9806003c3a1509985920b3c3a15097954a15345514da1950e2a0c6008da0a12b18640a850938a92349a848c60b211f1a5435f4da195362a5c5588aad1fbe3f045738ae51b42)))) (q (q (ReplayFast.packedGroup 6 0x4ae65ca8fee9da71c946118ed2a56f087c77f4ef98cf619dc6828ef898e738f46398ef6a50735c46c450c7a18e1cba8c3c7290d0e4a82715ce2b0e7d46ee9458a8715062a745588fdf1a6e46ec8c38ae524724a0a95ace191a4d4ace54991e9a51647a2958ce1d0e5146fe8df8728a3d32abc8f44f238e5a06548abc72d01aa3b12799cf1b1e663c6278dc2c11e3536d68e78d66a283450439a51a38cfa4a347564e8b9ada3a2c8d1872d1b6a47144bd51a39ada3a2c6da910512f135b66b08d6d127e468c872872aa34735846b6893f23463ff679c8948a1d743ac7fe87289ed73dac39a91571e461cda745c9731d154abe22392ad8d16402a955c73906f23c048574ff98e321a0c7fc52a988ce012c8714e4f8e7e0de47274d8d9dc63634953c25704ba1d0a952cddf061e37e26fac727244647d4034878b1be935866b0918191f6488447c509fa13e400a93bd28b151e2a1c54d87350e5243ac4e28c01230e29b45588d4d1fbe3f948dd8feb15ca273c7e089bd155a370454b896b1502258c4b090d924ed3c8e79191810e4944068808724a23f425c8c6911f1a4d4a8e15780eaa543128c81b529fa0e21a1c806529da31a34aa8c1c6e323053ca668f8d1b1e514a6e396849f1aea398294ccdbf002e3f4294bc979220a25aa8acca8715362a74546915915014a564e98f80a39b3fb47c18b4923994a4e8e58dd31aae3ddc5e2510b972a442a948cd191a55450e348844d22854a3e2ba86410ced458e8b18740a38f14948e3528d9ae63294829528b95be3b2c56e4d558766355439352238242488c3935289a06a344c78350ffa1fe1cfa943c5751f5a1cdc1558738a50b18540248734a50729f47e08a9915594a0672e8ecb23c549fe36a9172a4fb37cc1968e609f633ec48bc527b860e0cc477b4f938e263e4a93cc72d225a408a93bc1591a5149d639c8289245549ce60e8ec4a4e30cac1508ef6a4df1cb4279849f1962348482c526d8c9e4312822cd890ea64112935d22102063762934d1910e6d499e7cb84c2a4cb377c3208ef6a4c739741579200a4c339742e88ef6a3ab31a462e91d4a1e3488487e90f0a4bf096c804522b8e720de41608ed4a44b3fd4912922aa4bb1a6438a86bca4b7381c5ff5247a48e3d0a703c20521fa381c6c5525987b601043925257a442081c82b52558d421ae2929c7391a6640241478f00a4a3109c28c524f8c2a489a926d0dd2011492e39f86431bed49263a08d7d216e442a7bdc3ad1ef5489e6ef9226a48f351c88c52459df63d0c81e523f9ae248fa921c4f30e5545ce8b9872aa48343f40c58dd8a47f3974074841aa47b37bc809523b9bfe0abc20d5239951e456454650bda1fa1244393806d217948de39f830f055639426eac73f1baa1e7c8c1523583ca07b439784910e4d48ce2958724a4630cb4797522fa45e1caa845c32b0666422a917c3eb1eb548b668c8e22a45734947fa80bb219939967328738a1fb124c87e52298c2a19da913d0ad0ced35561878736a44b02b48664f7f9efe48927ebcfd71aa93f3e7eb8fcea44b3f5c5c74d6d9ada256a8d1cd6d12b135866b091a2a447112c392812d08921ca2910c42b020a1cba90ed21d0e71413682687269dcb0afc77251ed9a0247b2796c6b51e59363e6ac8728a26302648984eab9d561cba87bc1ef21ed44e689c872a9f1b3e343935169a2d21c9a86ecddf21b9403e80787389bd7190c6f550318d9640c26ded0711b7936466c88d8ea10f04848434e11889a384290fcf0d1e9d48761508ef718ce3b52860c63d2181486e3209034a42b48540f0872d0f0a1ca4090811d0e4a0f6c7a8849f03661caa8f7ca93152a47bc547521997661a1c5e18d989c370a4c7ca8e1aa42f1cbc24a871f20d148563c287290e7e1a1c74f52138c8248462ba8e16a41f335435f520d8e5613cc24f8cdaa4171cbc24a8dd8a4130f6c903c3b30835481608e87249ed7455c7b58736a407077c3965201884e0f5420d4e8f8e363a3a8ffcc8718e640428fed07106823b6c6fb51fb8e5e13cc82b4eef8e823bbc6f051f98e5e47de27f9056a3eb1c9c03490149ffb26cc7fe89b4a3e73bbc6c54c9599b6325481f51f19f2a0a4c35b4cdf9bf2337c81a51318e5235ec04b9131201547be54691591a9547b669591d3194e40fa85dd119217547ae163874299571cac34c8cab219947a66e791bb15ca479e7e08dcd22922aa28f2c69d0d71478e39c90050f5240228f0c6970b461af28efcd730f1a121a8eec2c523b94336866872aa3bb0af484e8d391a49476e76d8f4ea3b31c940918067008a086405190029d571c7c75550f3a1e61cd28ebc2b105561cdc1d98d149c2f1cdc28f8e16a26b19dc89a8faca3ab307469251d39a02328c6954cdba07a336c81f504fa09e1c4c3a04c81990632046f451d19cb61ce27ddcc0115623f7c5738aad1f822b947dd8aa91f7e2b8c7de8fb516922d2c5a08e731f05473e45d88b922a23b9c39651cd968e472e7eb8b8ca3931c946df80151fa1469644380ad111136ee6dd91a4a38f08a439251c592c611bc4b051bb95ce3eec7f691baa387470c53b51bda37a1ce28e1c53714e9470634f872aa37f129c69751bd853e0ae469951078e5211141ed900aa2af455c8838724a3772d247d751b99266446449850eb936626d487584ab0e5946de2509038a36b) (q (ReplayFast.packedGroup 6 0x24ec6b04dcd9faa3732742c30706620da26e3cf291e1d44964438889234a4492630cc5d18c23bba966cde118ff31fc812505b9a4a0c7c82d51ef9f7636626a7cd4f23dd372e24a8dd8a2eb190c8ba87269f473e8c7704faf8f26408a6e6cdcd1f5e2d247de8d6ba35e35ac6e54fb5a3ce355a7edd1fd1e9d37266e48fda9fc33f847da4faf9fc23eba6e5cdcb25994b2e9658dc69adb35b474252cfa5963a126b0cd6112ad36de6b08954a57b4af44aa4daf9b5e36da7eecfdd259d373e6e792be9b9b37349604d539aa64b0a6e3cdc7258d3a1674292c69b8b37149644f7d9efa4b226c6cd8d0e6d389e713872e9e673ccc39c521da43a1cfa7d4cfa90e5d4b46968872ea2f312448bc4dbb892236ea8d8d1b10e514abe95787289e373c6c39c5271a4e21cfa93dd27b0e7d3a3e747873e9d33488c74c5337a446113a99acddf0ca537b68388deca66739742eb4e2587b2389298ed31d0e594c7e390931ea5cf4b9c39f52f1a5e21cfa8a1c63b22854aa687e92a89da7305c76952579de6495a6ead0711ba94cc6307863d0ced486e39f85d124354cbe4b1816112c13ea62798d8aa5671cd4547913f25654b4e27b8d8aa3bb2cc48ee8b32a65b397499653298c82398a712c5a71c493b8e39b82ad0e6e01b412d8ee2a5a3109c82b5159953645645474dc39b864b4289dd13b05164ca26a6d1e71aae3dda916c7410d3248b48ca4dc18e720ab412d91e2a58b1cdc55c918d23cd3f7e7ef92be9d073a0c9614d519c5e35449628e891b824b444e78feb1fca35349678a831d1639d47468a871f864b4c7dd8fef1f6e2e2c5c48fe70cbe3e1c9708fb8a3d32a4c8f44fa79f4e1c926afcecb1d653cae7958d5f1f513cbe3a086d50e82140c7974ddd837e37728a4c72500ce3ec26eec7270e421cbc2488ddc9a6f335c8214f859f0a34dc8a48ab0a26f44dc69391cd910e0fac4444e419c821cba7dfcead1dc1479e6a791ef15322abc55491e71f7e4b0496691cc9bbb377499581b30e554cb68ee9004a6573904397532981760342688cd111a263afa6eec7411bba0df439c53278e521114988c687201537760de87410e5e1c9c3948ddd0e720de439f86430d0e40d420c93111df23e5494053259fde4c8e88a8d3b21d1368e6d292d29b7f1cb450392e11fca36fa8c0cc85209536ce6b68e85258e275c7458fd91f923a3495e8f791b66460449d895712de3df496489d31f0238bc6a892c5150e3f0c4a8896b1b824b444e78feb1fca35349678a8323762a746188fb71fce3e1c7dc8da31b5e359c443888907ca0fa486d52f99ace4be2990c6390c9634aa98fcedb067637da98ec1df01ae056c832531b844237ba98ccbf50e854bde6d792f6a10b421428453178ee6034298ac933248e24c2989cdb3230145b6306916ca51f18549475305a60a06f439453118e7e1c6c774924b0c86106494690531a42391a987c7b31c6d4c163909304a5bb4b746d1530d92d64b7c4e7530b89221c9c0328ec2a61306fc6ec530789fe1d026c9c887111202ec6c9517ba2f63e728adc33122b54c1698281bf0e5d4c1698293070e720e0c2079056a2f345e43935307a60a1ce41bc874109fe06cc395517980ca36ea8bac1eb22e9480e6d5923ca60b1cfc34393050c82190c39b872700da480c0249178a40706fc0e087350e7e1a1c75c85a1260a190439b86430e4e01b46ef872f07b6105c2078e5f0e4a3c1c6ec86cf24063b0a982c73f0d0e105c81a51799af60f6c74f9178a60735ec91187b92201471e8e39002a6031cbc27f9056a5ff1a648b84eed8e823bb482486c50d4e349a6c9c887111244dc8d28d92a5f336bc97c52fd82a6075297dc739054646228a2d1451f6d4be67db92f79b4645168a28fe6a5eb45446b34fc19f824b02979cdaf1b45487e90f872ca5e338dc3d88ef69ccf1cbc3888e66a5df089c8014dbf9f7235347c392cf1fce2a0c7db8dbea5db314480152eb98ee400a6e9cbc51ba530d68318c351d894ba69688dc11b8625e48828fb8a5cf0abc0f18e4ea5cb1cac24f90cc9b7f2a7461851b79a5637ec8db526d888e49b27e8c7251fa236fc00880130e8530c66a78a9923de47a655991e8a5334a6439251e99a6e47a2828c7bf20a130be6178c311e9d46be7df92cc9a1b3d6c68691aea5c7354496252e192c643e44b051eb859647aa96fcdc125a14b566a88d4d258a4b5296ecd671b5d46c621d91b0a41b3d0c90652db9a9a4b3a96ccce71e694b5e7658ff6a5ab4b3c8dd52d39d12370496889cf1fd63f1c6a892c523764b3c6a68da79fca3f8c5038fe7220a45167dc8f86a08b411461b9012a08b411439252b9a22a4ae27ddcd4f153247bc55691e715524b047df8fed259a2d247c18b471f9f2e547e74dbb8e4e43f408e9012a4ef1c940228d89186e42ca7b5cf6b24ed47be7b591eea30346046dd528ba5163eea875d0eb23023dac8a24fd3a3023f4a6e4d28b1b9136be8c08dae9a933dac6a44d4b9ed6352a7f0d28b1fc1353e7b58d4e9cef43ac8c08e769d1b3dac7464f87a1d63e1a745ce8b21d6369a6d8d0eb1d1636c2968d0eb13794b3e7b58a6ca59b4a2c5714d6d9ada25ca6b0cd6112814b2e6b68974a59343ac4df52c7a1d62702962cf6b14dd4b0e7b58a70a5834a2c57252bfa5162b9a95ecd61127d4aee5ca9248a5672a5c53e8ab32565) (ReplayFast.packedGroup 6 0x1cd4393936726921ce48ec92c10d0e43847198307061606b4395919d21ee0d1485781eb07aa1c6c37a8ccd1f2a169c80491d104b209849a7872500ca011479f80eb2006301c6148243219d4d3e39b8e111e1e347c6738d27269e128c3059266999b42bc39c81eb25821a1c870925d0e820ae41608ccd0e4a01940228ed3213d3336960868724ba1d0438d8d070d7a360437a873707aa38946668f0f1d9619d47998f2324a1333668f8ce71f2e4d4c26151d99c2e1cd49b38727226a4d2438d92c11bf21a1c81a91d90ba21cda8ecd0af0e7207ac8ec91772586315e2e78c6918ad385e89a92c10d0e1c6c62d53638e4e07ac9a6913526ce4d2471992c10d0e438438d901100da1cdc2e89364a69f1afc33f8d191a123e5c9a78d2a98af4b041ea8687051a315c7898d250e5a34e475a936aa6cb40d49b286f49c671c6c87e818b1c654d2638d93490e6a4d8c39c5349a58244d438d868718b54d9e38d92c10d0e36b439c5135a26a4d9c7ca93491c2e4cfc7659008a6bf347c7875349a6ce3e5489a93490e364b04343872726be07c48a79034a6bf1c9c9608687037a1c6c9a493671f2a4d7c3958049037e385c9b4872d269a44d46668e852696034439c90af22ee4024765825904c230ac8a78f44985730ac393935101d60c2c74f80d723aa3db48539006999b4b04343871b229e40d29a5c71b25821a1c87e8e0724823ea439681df2696431c1b4816717ef487c2079036a6974b0438d86872695385e89a871b25821a1c8d08738a6cf4b046c0861726ce06f489a9349269a1c9c70b80492582360430c86870e36341c3078bf703e2077c81a8cdf1bf21cb43668d2b094e40dc81c8ccd2446328c871924319292fde5fb87390522453a5fbc71b25821a1c5fb80491b02186437a8df306d20c3c183830b03661cac92e87410e7242bc1488e5b05960b1c80481bf1e8a09849b480eb0e5a3a7c06b90ce97ef1c6c9608687206a1ce4148914e9c2f4b04343871b226a468439c5367837a4d2439390fd0e364b0434386bd031649046c5873905224d7c39584c926cd4d6e63080d0a69f12b42615135a6921ce438d9362a6934d2438d92c10d0e1cd40de8727226a07c40ef8cdf0e5a4b0499e8e1509520f4481b5135a6921c6c96086870e6a06f439c91a122e2380c3938ecf0c2a44cc89a867f269e1cdc9ad8065008204748bc930b01d64c5c0df8e1724363e243958d89068a0c2c37b9369186e1cb48fec1c322c54d6e96086870e363b3c8998e170e494d26393934903be079c0de871b26b54d260de92c10d0e1c6c39a8ecf26921ce29b2cdf306d14d369a681bf0e5d31760df872ea68f185c8048f950d6d4d3638c8739269a1cd414892c10e4e4d1c38c934d0e6a31741ea8687206e402c653936522ee1cdc8fe81f103be1cb42548bf6a3fb1ce49a38719269a1cd4960872718ba0f5474c868726ca4d5c804826104b24ca476591770e6e42bc81b900b194e47f439692d31f660d448689017202205740a9815721721744960873700ca1c9470886870dea3c547a28d1f0e5644ac8718741007e3b7a7d9d2c10e321a1c9a6873522ee486c39b4dd79b7a1af48719031a6a61caa969d0fd031638ca8fec739268e1c649a6873525821c9c62e83d51d321a1c9b29357201245dc39b90af206e402c65391fd26c22fdc1a892d3202201943928e251f124dae36686cf26d54b4e765868721fa062c70392d31e2e4cc433b8d8b0e82341476684e109be0b346958e030dea40c46eb85cb1f652fde343903519be43fc2e5936b9f66391a62ec719269a1cd439c829126be012406892c10d0e1c9c8bb873718ba07c490d4c5d8e724d1c38c934d0e6a0a44960868726ca4d5c804826104b23b2c8578c5d185645dc39b872b037e01248fe872726d24dac1a88bf726a217447a2c0650e4a35c439b92c10d0e1bd478a8ff719ce347c29485271e8a4d4c25090b51b052fde396872721fa381c0c48783029a4cac86887410e864bec5fb917b18a239329b5d2c10d0e486a9b4d2c1093e47ec9b3c40f206d4d9639c8719269a1cd49b1d2c10d0e36b4320873704b60a44804536187a245aa9afc049262d4d469a88726a6bb1ee481b534d8e4e4d340f381df268e4d6e960872d0d0e06cc395849f23f6103c81b534d837e4d329acc49f206d4d5e72e835520694d56393806d26a33a7c808534da5821a1c767934d268e1cbc9608687269e4d429a9c6a10946349a9a8c7370e724b04343928f2266486c70b835126161c929a7d2c10e4e3a7c9a78f9f206a337c99e84171c2a40dc2518f4ca69f43f430a9134a69b4b043438ecf268e1ce49a4d3490c821cda9a4cddf25821a1c393806d1d3e404487e9241081e1854899863b20164d2481b534b882a40d29a4cca71c594d1e0d292c0a68b4cac3a0524b8e3a492a949cb47252532ae27f8caaa687258c4b0815902aa4b1a9a0c71525fd4cfe38f8e629e473bcc2798f22a67b1c7c75c4ed39da603aa6d1ce831b454cee7f793399b323d5a964ce670e81374687e928ea5774aec6e85249a49237427abcf571ba135f66be8dd0a58f42e4792cf6d1e4931d63a1803f02a23db45fd8c751c994ca612d87371d961c6c99452c3855a01b40754e178e6e174470b52c1837a1ca27bac69f21f144ae6958ead225537466e887211ee94afe4b792ca9ac3))) (q (ReplayFast.packedGroup 6 0x3cf67568f3ca63f491c8214f0d837a070439c8ddb1e1a03e49b34f0d8e7203e4960872d260a40dc786900b194e488c98f81c10e721c746d68ddb0e4e077c95b8c5b0e6a47843a0837906fe40d466f933121fa12548ed93491de2487c762815d02ae054c0698f13217237048d4873704c209642e5874321fe00fc2d190e31b0a349a778c71d1de63bc28edc71d18b61cd4960872d1e1a1ce46ed872703be476c98e921f1d8a05740ab815301a63c4c07290b923524044130825918e9476e38e91daa6631c7439c83791bee40d498f8ddb0e4e1cb40ef8f731d8a3c4c6e091a925021cdc78b867726624d1a8f0c71d0382316c39a8ca724464c146ed87270e5a077c39c92c123c242448ab90fd211e4c2c80b9011210e1c940ae815702be01b42268f9721721cdc75686c31c4a37dc37a902d06f217142ab92911a4e1cac65092a91c09423e24a90fd0e3a42449118ddb0e4e077c1a68df70d86423c8d090c91ff1455e38e81c118b61cd4960872d1e1a329c98f8ddb0e4e077c7b9921f02ba057c8ab92d326aa488c9608d431ff2110c22686990e4a1cac0329276a2af1cd439687391bb61c9c0ef92c1263e1c747b98ec51e2603640af9157244644840ae873502ae42e46a18cfb089a37bc7098725008a4222890cddb0e4e1cb40ef931f0e3a3dcc76280e50e723c4c98e8dad1d5a448477290ab1dc6314c7ce52b7a5821cb47868ca724464c7c0e087390e3a36b46ed872703be4adc87e84951cb64d2470d874106f240d46fb8cdf26b6487c8ab8ec502a603640698e4523524a0498c866d1a32360435f8d971986335468486df26a641ec6ca53199ee219fc39a8619250a098412c80d1263205429adc73906fe1c74779841520ad386e87e92231bb61c9c0ef871d2582386c8488d2b0d8637dc37a8f9f0ba21cda70dcff919f6113434c8e1b0e4a1cac02093169cb74adc87e92c10e5a3c346539223263e07046ed872703be1ce438e809701361c942268e5b1d8a3e740728d3f051240441a690351bee337c847874125024d6c89484a31f2e349c68c85cb1ee21cdc6e08734a6b706cc395508f8d8644ac6958675211d396e04b87250e72070438e8ef30412415c72d874106f2105481a4e5ba5820dac94881b30e554a4638e912921ae1b0c7cb4d058aea3dc295bd2c10e5a3c34653931f0382376c39381df0e721c747b9921f1d8a057c06c91571c8a4adc3a08379235237dc76586770cf6341467d9290a56f1c7495b8211265606cc39552b7a6aa3fe434c81b30e554d566ed871d1d5a448485593550e6d37768b88734a157378c8558d2b0d8640b42aa86f49dcb1ce4393871d22424044108818d21564cac7658ee5200944861a68df71bc644827b9cef30412362a9a4c1df00b6035c0754eeda13a3bb2616ced5201230fc61687429bf33b6c1968df6a3b73bcc7784ddb837e1c742488ddb1f5206cc3954ddb837e4b040e086870e3a1ce46d684911bb61cb48ed84450e4a488c6fc86431bb2362c9a48f731bba03ac2078415206a06cc02081bd0e56400c81b932b09921d048b89275256e1cd27b9cecf05221cd26eed2c1088a1c940328ddd1ae238d439c8ddb1ee6396c6fd860b26b54d26960868722614d6e35f8d090d01476e0df92c10d0e190c248871d1bb2362c8ed92c10826103c24384dd0985476e38e84912582362c7798dd90d0e37e432191da98b331649ad51db8e5a4b0420791db1e1a130a8edc413082a477c8ed86f4a68f341494851c1983e3a4277ecefd0e5537e696081c10d0e190c248871d1bf2077c865872c9bf312446fc872d219706cc0df90ca9bf34b040f18df9206a106471a8d731a4237ec30586bf036647027b9c7391a423d4c7b99008a3531ce46d691e2a3b343f433b4c5d83824d9e9b38c5ca3434b046958f971a861c94022917921c60bfc6f751339e1a1cb289ad0e30e554d9e9b392c1226a35ec34380992016025c392844d206e329c04d80930e3644cc39a873923420a448048ed51d963c043a08ead22561b0c75f81b30e5544ce9608725089a329c7678739234244cc76a8f010e823ab47b85367a26a4b046bd86870132402c04b87250e3618cc7cb860b0d7e1a7c0d9872aa26b44d40df872ea26b4b04343871b226a4d9c8ec91a90e6a1c6c39c9329268d4766960913507aa1a1c8ec900b206e329c9a4871b0e4e4dac393913526ce4d2487b934d0e36452439b85d10e4e4d3489a936726924b041ea868723b2402c81b90f70e36452439b92a506160c1c8578739194e38cc87086f521ce3e542d385a320124744818860f0c1634ac68f86cb1e2a3c3c693901324ee36167ae872aa063329c96086bf21ba19fc68c8d091a563e5c6818725203a01948bc8ce724ee40c2873c34525820f54343900b206e329c870871b1b021af472386c30d9a1b2c3a0872d05823c34873872b09924d4c69e8f9d1b0a3bc2952d2c10e361a1c90d5149a15e1ce4960868721c2452418792a522ee4b0c62b9034a69b4b0489a83d50d0e47648059037194e1c9c9a4871b269a4dae0f881df1bf21cb436684a91c8e169c9b5534d8e4e4d3489a9367269238cc96086870e364d949aa85d10e6d43fe38d86871b021af4723861926a643fc395872d21c6054c85250f7a58244d4343871b18b61cd28ecc727226a38cc8ec90f70e6e174489a93631c2e) (q (ReplayFast.packedGroup 6 0x1d0427f872725821c9404b80650082047420981c1081e10540de81b3247a400c7fd92c91a8a3ca469584a121aa3d42775d0fd0e8213fc34c87272582376c39f8739055e03e4396849f22ce38f498283811dd647547fd916f0e4a46fc7718ead0e6a3cbc8ca8e19052201247cb912b036642446868ecb084e1a3466c8f1fa00a3c7c69382bd1d6e394a8b7c72d22de45e2978c7271bb61cfc3a087391be63afc97892a30e4a4b0432e86591f2e06f41ed8d76a54703e46ed873f012e01949519178a5e34b042038cb09ca73824068530b987e1d046e084ff0d321c9c75e92c11bb61cfc39c82af265643f498587251ca63bdc9788e371c724c1435e81a521223e4c8d490371f4219c433686751f2e421c2518f9f2022465470c8f2919a23c54665901e9ca74c2c39287412582376c39f8739055e37cc75f866d0cb219747cb92c1038206f47c98d77260a394a97dcead246146fe21f81bd237d37060d9872aa54707149514c3f9bb61cfc39c82af01f20de461f86191b824bec6de8f9520123b2c7768ddf1f353bb677692c11bb61cfc97d81a520e2370439c83791d7a0abc77b92e7218e4bdc396847925613bb60d9872a9b83376c39f873901f20abc1bc92c1187e37046de8f9520123b2c3938eed029641c40d28ebd064a31c430c86bf067a41349b48ddf0cfe1c04684867721fa0c3c7018c351de6415c209840f082a3d1c8d490371fee346c65392b79a0634aa61ac72d1bd2458c63d8c3501ce48f2826c1b30e553bb66ed87392582370483881a525ce1cb49b481b30e5537066ed873f0e720abc1bc8ebd1c7a37040d9872a987f30fc75e8ddb0e7e1ce41578eed0e5a393c1bc80f9209a402495b9071226249d43ae8eff1bbe3b2c9608eab0922104c77c4effa5820694838817502e64a8c88392ed1dfd3bb677692c1187e47ec2078c5a9ddb06cc395504d987e41c439c8f9505260a4435b86150e6930fe6ed873f0e720abc75e83791c7a06cc6e0872aa5f7376c39f8739055e3af41bc8e3d1b8206cc39552b79bb61cfc39c82af01f249d41bc8ebd25824adc76a900925f630fc1658eb7209a41c40d28eed26d21cb4727832d26934b040d2907106521d746ed873f0e4e3b2c731830b1bbe03e4157872d269249ec5fb8e9f02a23db413080610e6a4a8c91e90131ee24bfc6378c8323f92fde960924102ce381c5fb4eed83661caa731cddf1cc541366ed873f0e720abc1bc8ebd1c7a37040d9872aa56f376c39f873906f23af414982910e6a4adc6e081b30e554ade39f82af1c7a41c47674dc19bb61cfc9608df3065a32c4396840723f53af638f8ddb0e7e07c439384911bb61cfc0f190cb0e59459e960840f18b54ad63a084a109463ab495a4fa58e4a04740a851d5837a35628d4d071034a402a6c6c735051a096c10a8eb2a0a341446ec52319be648c2961cd0319b938b66628cdc98b741c40d29358a17b056c80950d1834a40da96ed2dd1f7148a62ba9228a527132435f50d9972a2d0c39c8735151e436454b8a7d155a2a4c7e08aa9235e3ef45a48fe125763fbc7398d991f064a4a6f5cffb1a554bbe392812525dd4b2679a92c9205d3e86911811b201541067a18d4322314d769ae9038a2eb3b6c6cd8f06a593088c39a52f7865a357267dc6871b02341c67d8d2a9a933e541498d809aa735b44eb8fd91cf236dc4b78f7d13a63e047178d531d1639d46a492e3150e3f0c6d7895112d64b7c4e78feb1fca4b6c54191bb153a30c48c68fb723724bda8aac4a722a93176250843f1ea14d9e24784f51b1548f639381df247945de911811b1ea13bae911811b1ab1376e39c80f91bb63bac960917726ce127c0d9872aa6cf4d9c98292c10d0e06f481b4ee386f23e7c3a087371d5a3412775ceeb1dc631748bb84f30c821cdc31d86331bbe1ce46ed871d25824c141be92c90e8243f43639175228e356421f90411bea1c92771c1b50e553bae7758c5d9bb63172775d1770e724b041c0837d1dd61d02786cecd1a76458a964c38506fa4b228bbc73901f21ce496091771f2a0a4c6c0861505221cd28bbcddb18ba45dc39a87391e1a190439b82ad1bb61c9c036863b0c66377c39681df0e3a4b0477192231f4237ac86890fd02a642f4343861518b645c47168725012e4b0c0698d8d2352362411280d117de47549539004a3534b0438e8f0d0c6618ec7718ddb0e4e1cb40ef92231f4243f485e91770e6a185434391711c5a01043924e2da5821a1c21f8f971c5a1a5476591a90e8142f638e8f0d1bb61c9c39681df1dc6488c7d0821121fa362c39c837d0e8213fc0da872a9dc74c14786863b0c66376c393872d03be1ce438e92c11dc642f434384c322523e9285ed3050c821cdc31d86331bbe1c74960838506fa1d0427f932b217a402c7a886e122cd3b8e98292c10e561a1c0d7900aa2ef1ce478686410e6e0ab46ed872700da18cc6ef872d03be4b048bb8ee31d7a096c6e082170e4a401495b92231f2e351482652b78e824c146ed87270e5a077c38e92c1256e13fc7768d8b03764c42776c74109fe190439b8ddf0e3a4b0433590bd20163d4434984a31dd94ade6ed87270c821cdc03682ad1bbe3af4771821b260a18ec319872d03be1c7496092b70d0e402c2619091037642f46958dd9195e104c80c52b7836e1caa786d2c10d0e3c326d6c32d06d1) (ReplayFast.packedGroup 6 0x3bcc6cd84ff185e3e42868d07121a147c639790fd21a643c48f1861523e1407e39c873f203e1a1c6a486fb1dd6320e8f18740a477397491d517da0e245f2899c4ab22653d566f98f549d830aac6ff8ec0a4bf1ce4148925e98df49cc6924ea79d4e1cfa7c8cefb1a521cac6cd8c809ad31ce438f8ef91d9635a48044dfd8e4e434c6fe8f90a2f346f48bc4d699f2a0a4484687351ad23b8282dc0950e823d8404f905aa5ff31c47b8c6cd0de93c2e31986770cfa3b2c68c914d1e152fde04a8f1ca2fb3e548be4eff8e5e124472151319a563e5c9564c3586020bfc0a5814d1be14da60de8f5099333d6c64c8e150d714c2e0df930aa09b24c409a8932a56333b467991b8a5cf2a0c6974f9b8e823ab47974eed9d7245b43458d2aa64f4c9c3944f1d9e3a1ce29acd3590e5136f62488e589ab33564394501f8e7e1a1c6fb4ccb8e5e13cc8344eeb9cba0aac81a53438e4a01041d052d5a5ea4b52642cc850e4d375e8388dd6a36b46d49a14dc19b823bac39c5361a6c21ca28dbd1b70e513c761bc8f1c996b1bfc65a51f7a3ee1cba771cee30e5d3c7e78f873e9d5f3abc39f530da61a1c928aad1550e51317662e8728a6cf4d9c3974d619f2a16b2707ce0f0e71456e8ad872c987f30fc3964faf9f5e1cb27d4cfa90e5d4146828872ea497492c39f4f738e423dca8c1d0712305387670e87289a17342c8e94e4b9c961cba7fecdb71ffa3582827cd75209d3c5614890f29f3f402c65390369f433c0469283371edd4a8e39b8ab9212e4b528b0c06924361cda8c2cdf7206a330c8c24c718c6631c2768c5c908421bd464f8ed098e318ec6954c7b8e4e31ec7a08df118e20da28f4ca090e5a44146b689d71fb239e474192bd12de3df497a92df13aa3e0471792e322b2273c7f58fe525b62a0c6978ab314fa2a4c5578dcf1b623a1c7468a871f8647a439b8ab91f823fb45a48fcf168e3e0c8d78aa91faa436c6a5914525e6359c8b088baa2f33c6c6924d659aca01c285ec72700b242f275ecebd0e5d4bc639c80f525e149ce61092729ca7363c724c3db0e513b3e7678e48a41b3bec9064e779f6e39dc8a88a089a1b41c43438e92a54316843948e151cbe4a82771c7152601336666c86f49a671ce415c82a11a654c9e1ed9326a123424445d51bf9be60cb4658872d080247528b7c68724794cbe9978d55876235529a4d03d19164332997cd7107624042886c739052244328dad1b5265e1c9a75bc9c7034a2712887c8bb221e22e278fc6850b9e40d271fd1e91fdd4c36112809f20054bd66d49313127625444b58e89220a4bcc97a872c9f8f38bc7e38a071fd6441498651e9950a29f454d91e8a5ab4af46d49313127625444b892cb13ae3f646e289d31f023f1474192df139e3fac7e3906525a93d1e0238101031a018c12e8d30a00b1e2c80a4d2f95322a5c91c8a7ca5f3488476a515b83c2456a7edc0691d85477673991dd0e81398636b8e60a3674644902c3b7076648143934ff38d1a3fca96ecf79262636dc4b78f7d127625444b592df13aa3e047e689df13a23e1c8a592dc992f325c64f841ca10b0f9c82151458e5a28248829144a3571ce472291aaa61f1cfc9878e509d771cdc12d8eba9a131cfc18782ab1c6d46068c0815098ff31fc7774cb5996a342484251678e4a1cdc2b986410a863c2480e8d71231e400a884d10922cd45fe8bf91b2990b1cd43968f3b02ba055c85c81511d66450463b8c851fb5473e8ee92b29d5f0aac7574fdb8e5a37c46f78ddf1fb5456e8ad872c9d771cdc1558ebaa56736a49898db712de3df44e98f811c5e4b8c49d895112d64b7c4e78feb1fca4b6c5418d6d13ae3f6473c8e831d163a1c7468a871f8645647c292b31862473c97c52c18e3a4902848d12d117130de61b8d889d7b125475e53058c8e48a2832cfe51b4e282497a92f2a40f174490352138e6e17449094faf9f5e419266ccceb083d448e891872ca24f0b2c8934f3b9e761c9a87ac3b321e9459e7bd841ea37346e4872872aa24f0b1c8934de58d42410a8d9d1b31bc933566688cd50e1948f639f871d24353bae3ce92a725e30b2c76a517f88de45fa6e0c73917f20b2c6e05159950e45627d4c71b1f513af638e8dd89b834a9c3a182c717f130fe762878b20bd48469088736a6af41c49ab530ba6161cba6d1ce8d1b45427684e8ed4a6171c7c9858c3f0e82124472181b30e554c2e3938ddb0e7e4c2c18787370616377c61f87411b8213fc34c8ebd0e720abc980932b21fa4bc4775923d22ce33649829091232a341439a8291258206f480552c18e6e4b047088ddf0e821a6439c80f90d1a06f462e8d2f094642748028ecb22563ca47a35091837a35da66cd2c11bb61cfc39c82af1c7a0f6c8d451678e4e376c39f830f0e6e4b0439c87410d32377c18590fd060e4bc4775923d1c2213fc15780f9087e3ab48ca8d051c321cd4148804922ce0e040d98cd9084e33cc848860b22561a3425b8e3f1d96334478f4cd98e821a6427f8f971e521cd4024873905221cdc708843f1d5a465475f87b9091e125487e81bd0366109c66c90371f261af433a8cd11e1e330c95a4cd9a4461a3425b8ce5248a3d6c645815119b2118430c84651c7e42042d651678e720a446ed873f1bbe0abc07c8e3d20123b548e8916704b20b1416782bd0cfe3adc30c9348a47b))))) (q (q (q (ReplayFast.packedGroup 6 0x396421090f509be18648a1501b87aa406c0de900aa0370f5480d81bd1ea1406e98583d5084e406c39b8eb10d1a3eb42488727264e06fc82b8ef323524d5c89992d109be1cb439c923724c60a9c9029191225a0d0c61f52379b4206cc39550f5a6160f542138eb109221c9c0df905709be1cb4779913322b64b4424a81c126ae480487a8d71240a46443928dbb061601040ab8efb02a242e439a85a90d7213247a6501b9f5a1244393932707aa46a480d92370e71406e7d684910e4e109c0df905703c21cb427981b30e554c9e3438dda9f5b06fc72c51439df605429abd0fd041a3962934d30b1cba0aac934841ca2af41c47c951d9a4aa4a6a835d30b0836421c8054d659a4a3b7405680d098fb055c8b18c7d1bdd41166b883b7208941b62d09254984f3abc39b521d8e720a8490e90091d96398a605c1e103da302a91ac4910e4e078491a8c0ba6b21cb25face5d1bbe0d6481a4c1585263b3a8b7d16f0e7d301e0de935903661caa883c7290e4a0f6c9ac872d03c21ce481b9133220e3a7c1488741065a0de46c38c3f243e42e4603815302a232046f78f4121be404460a8bf518164bc4613906d1c0248fa60ad30b084e376c6b74bf58e5a0cb45fa8c151e3a305c93980d097eb1ce41bc872d065a41b4068927317ea457478e506da6161ce460b8f1920da359483552418e520f6c6778ced226149b602f82611a61426e396832d1bd206f40f08e9f1a860bfc85c8c35029237bc18790130e6e3844392805f2136308c7a7509ba266066c61c90371e3a35ec1218e9098471cb410081ff065a1ce481190611846426c12c8f1c9bd31cb439a81bf0e5e07046f48ddf19fa49b439f81e10e7218f439b82ab1c9e1d049a081b30e5549b66768cf118e137a66f481bd0e5137a60e081bf0e5e37a438d86830e6a184c6c0926d19be06f495081b30e5549b60e08de90d061cd430981bf0e5e1ce46c08f950e36483c6c1872d0eba06f493690fd248247648788e071b1619f42129287268e32d2936d30b0d063a7c93681e10c261c6c6c08f9522ae06cc1a8834b26ae1cac80892a11ae2172466c86f52442450c7d68ce70e4a01a4784526d8d06184c9369327088e4abc39b8725203635ec03491c6a2af078434186130e721c6c74f8d8103661cac9a3934125421d042e4832d0dea339c8ab901106d235c41558f34a2af0c3c39b851d22ad37a639c8de9037a1ca26f4cc75151a06fc51f8a090e5a44146a1911d12924af495f8db112de1cbc6f4849112f63df44ec8e871d1a1cfc8478eb713a63f2c73c8e831b4a07040f08fa317861cd43098bb319da33bc0d2871f0d6e483c5a185a90b4a443c4508f7925ba06cc9898e2f0e56277c49d92e3268e4d04950895122b21d047ab896b065a39cc6cc92df1d5e273c39b8ab91fd6431484b8fe51f2e2ac496d8fdf150646ec7dd914525e63cac94c92b8a11f31d40df8a3f14121cb48828d43223a252495e92bf1b6225bc3978de9092225ec7be89d91d0e3a340e0873f03c2423c7d18bc30e6a184c5d98a8d0e3e1adc9078e9f168616a42d2910f11423de496e93131c5e24ec971895112d64b7c4ea8fcb1cf23a0c6d281bd138a273c0d9872b13be4d1c9a092a11fd648dc3a08f5719823f9439b8ab91ce630bc6cc92db0a3a425c5ca90ad19ba46ec6b88fef2026055c88a4de983823e8c39a8613037e37a49134fa38d1606f439452278e5a1cbc38f9226985f30bc39f52278e7e078491386bf20d23e8c3a08c2f865a0de48064de98e7e1cd40e08613037e1cbc6a190710e3e489c35f90691c063bcc6f48fa38dfe3b826f4c72d0e7e07843a0832d06f2393c6f48c4d1f46055c617508f8e5a1cfc0f087350382184c0df872f21fa1c7c33e9229244e1cdc1558e4f0e82423c9a0872b1e4e1cbc38f8d8b0dfe3fea847c68b037a1ca2617cc2f0e8132fe65f8cc11cfd455e856901ca68f0e041bc93410e8131d698588d2a63b351c8984d85a182430a6afcf351abd43fe752867e9e2731dc8c94c6189fe3182975c72f0922362a63ccc7925d53bc63458f92a55b110c956533f9bbe42b499f51db99e233bc3458e469b8f1cdc8608dc71a554cc60ae8f049abf3c249648d5e985f30bc6f051e18e6e0c3c75d52979efa4a5c6e24dbd9b7a1cba96bc687037a1ca2917c72b0d4248ba726c7371c9a4b5c82551799efa37144bd91c512d538fe5ca8cf5238643a471f4ed19af602749ac519d995e1cd2827d04f0e59389e8838724a2d745ac3944f5da00a40426edc1b3037a1ca41ea90371f3e109c38e8ddb0e563d740df81c11c4e44a48ce85a718e23b4469352d183c207a439684df25a13c6612d8f19054a45e280cce5d229e1e6478c52d78a564b5a97fc2a70542349279cc95112a6252479c92f29d6b48c48064e778e52488c0b4921f1ea1306e60d8ec49ac7358c9798fb91f0e3f9c73b503b9fde2e2c3338b889ca7488c08e811b1ca61c927b8ceeb20113c56907860b0c1e3c542538c711ee234aa78ad20f0c1e182c30c87391e2a1cdc7c486cd1a5606cc39586a10d7a335c7ad903b09e6328c39781bb20713c5639a804905223c546bf84c30e4a3ad497f8f969e2b1cd41ed8f150e49483e90786b6995f385475c51fd89221c9c87e8fdb0f1647d27c8c7290d0e360c2649038a6234c443944c2f984a3c0277dcefb0e56) (q (ReplayFast.packedGroup 6 0x281c34c8f930dae275c8a8849f1ca63a1c35c8ffb0d1a44dc7468f9519a246e46b392f51aea349c73f893b1e724b7c82c8971139e32947be8d2b13a63f2c7e68e791c5e3a0c9719159150e3f0c7c2928d0e6e2ae483f8e6d0ab22a945588fdf1f4e343c0d991389f4f4b4424a8949114246e497a92df139e34e43358b8b172a19c42478a7720522a0422d81b30eba277c7048feb25aa03448328b3122364b6c2ef809f25ce1d147d38aad08ea3f044b08c752103353c7de507f994a34ac6b883b3075a157480a8725266e379c020845520fe42046b090a32052446422d815126860c04800528d9a56334472f8d271aea127c94693350cae1954840908320f2358499993371dee0eac1c5902b07c2428474d528d8ac2157c7364e9ba66a195c32a908320f24ccc99b8ef707560e341c787452002177c8864d01a5a206fc82b91fb1b361cb40f08e36a36f124471a8738a5a31c9c24892d11bbe190c323873f0e6e1ce415581b30e5646dc38f81bf1c6b38d439f51b7a0e21c7c0d9872b25a21c9c31f8637038206f489491b69c6b390c863874106f23a4a8b4c379070639043a051e58c164792760cec10e5134ce39c90091a66034415383531fe9394639f8e511d2637cc3c88cb09d8311141ed900aa5a34b4439c5229836648a2968d2d11d821c7c3458727092249ac8b48725008238d46808737076e3a6c9468ef924463b2c2ba873505223a3c3a091a31d5a1864759821f0e821cdc1db868d1bc61ac46fd8d211a463c4499692c89d1f15d439a82911d96124493592010e4a01048f18e8f06f20a8478e8f1b03663b740df90cb0e56469c6c590c7183e30746108ef31d22417c110917e9a03070438f8e351a021d049688ec10d161c9c248926b22d21c9402090710d0e434c39f8379055646f492f8d69201249d476e87351ae23e549778ee10c2a423435c8d1d1c42380c695872d1a763aa419691f322c534069688ec10d161c9c24881bd22d21c946808fbf1ae632b47a8840b26113406680843d1f7d38d639384910e3e49ac9688ec11c6a4154680843d1bfe407c0d9872a9f7f3efc7568f371ee137fe0df92eaa03f0edc39b849109fe1d040e08687203e1cfc39a83791bfe497a80fd0d309fe1d047798ee11d4a185480f837919064bdc7ca91990d7148a639581bf1c853dc639a82190086096c1488eb29d831c9c2488ec103823dc4390917124523b8439b8739182a3bac869926b23c61d0437b86ff1bee46b49754f718e4e070476084911ee137f672f8f9e9ee34cf438f86151f2a48a433b87390e6e3b2c9358f709d83070439a872709224b448b487250e720a440d981bf0e56390c3a08ec1012a032c38f8dfd23c63c7472e90349d831cd43938491037e06cc3958e430e821ce414892d122d21c94022871f1d5644a46fe926b2196362c70091e31de6397481a8ec11e3a37fc8638dfb18423074829847120bd4b460de872899071ce41558fbf19053eb693c8ef69d433a843974eb18556497a8a1c1ed03ba0794393872d0e5e13cc2488d8a9e1b06fc1ad8d8b19963fd2637c72d03c20574198927898c3102c84391a8a0371cfc2e4901a9a9b436c96a4e3fa5ea4b7c4e78feb20ca4b6c5ca8e3f1fde34ac8c692d49f7b2aa48d78fbd16923f847f78d991afa374c7398d4ca27744ec7004ff59de63fd43958d9b18c231ba822c3db0e4931b6636872d22b607846f891331c9245da87ac66b246148de05d8d649baf1cb49ab91faa0230d5c1a890109f17121c8ef84dd0e5a0cb40f0921ea6af1ca43968cb108024d6280dc6cf1e0d336687e820d1bb13b6e76e8039262d37ce6f98edb0e7d398639683fb1cc1358e39784911bb131d663a8d629e7331d479c51e998ea47a2985d30b19b14a8e63a92a2992f4c2c64b5207a616481a8e7cc75239d44269859108a5ab31d496a506598ea419296ecc7525b94bd663a92f4a56731d49594d5398ea354a979cc7525e536be63a8daea62731d49894db398ea36ca904d30b241135be9858d6ea1d731d48754fd398ea3f4a736d30b1cd939a69858e689cb34c2c2104ef7a61610727ffd30b01c14c9e9858422a4774c2c20d4e49823a046c7248724986f35c461b8dbd9ae20edc8094e278306405c0348e26a38b39cc39c4dc3a5be370c4bd91c51f71480690081bd0e5147e690081bd0e51376e9878740a403480439f8ddb24021a1c39f50059ae2488c8029086a4031ce40df920106f21d0421391f903661caa900d201084e082c6de90570e4e078439684f303661caa900c427240248ec0df932720ae3ffc39b830f1dee366c0d9872a9fff109c91d81bf20ae4c9c90083d51ffe1eec72c90d11b4206cc3954fffa6160704213923b037e482c7ff9057264e480480d922326ae0f5420d85c70b9a3e2c6eb8da103661caa6ebcdd721a13e2e98583d5084e168c7c590d1246d3ffe020872500923ffa91dc727037e36f2900c3d5084e4804393923b0e71480698593572036488c72e9201265e1c9421383d5247e07040df847d210e415c9058ddf06160c1c18783431de61cdc02081bd1cb240dc34590f502a2411430c85a91a0a1ae470186ff1e1943d67798787190e3bec7a191391901411639a87250082488c0a890b9019e411272cd30b084e0f549ab901b244648049978725037e482c0209087061e1cdc183830b20ae) (ReplayFast.packedGroup 6 0xda28ccc3790e713fe63ae81b325a21a1c74f8741245213fc34c8f9321fa435c7fc86190d8646629a3d3470e7138d6732868725a206fc71a86f51bae07841b4917521ea431a71ac1c11cca1a1c9688df306d20784605872d07be0f443678e351a4d35863ae81b303824b4473286871d3e44a418787371f1235849158741245213fc34c8f930d8643f47fc8619233334ac70581509ac34b4418787370ba20d14183830b0f1e0d346ef875d038206f43438e9f037e488492b90f10196415c6b191fb2412358477d872d02a218646c184c9233240dc63d8e5f186e4c2a915d2011cca0d340e086870e72305497892d1061e1cdc2e88f890f1e377c3ae81bd1d3e44a40df922b23123b5480491d1058e4d849af87251dba034473890fd02de37446c590030e6a087c7fa4e71a4021d740e086870e7230540689129037a377c968830f0e6e3e242e8935f0e4a1cb4183830b0f1e0d3474f81bf1ac239c49759057217a32c2738c7370ba21d740e081bd25a21a1c74f8ff51df639c40a8918f043e186480e8735261e3602658c7390eba07040de92d11d3e44a46588f6d02a2186484d867f1a3234ac7cf8f5f19ce397a658c7250e6e4b4402f826120061cd48c7933d1eb24c3e67392a0a6bf0f6c62e935f22613586968830706161e3c1a6875d03663a7c0e086a1241e466c7fc861919ae05449238efb20854d8634393590d9e4d8472f8e35995e3c52732c1c125a206fc680830b060e399487e84951c6a1cb48fd84f31ca61ce46b083791d4637cc987849f196210040d9875d180e1a3494d86a1241a3d6c0a88cd70c324762987c1bd0e5135860e092d11a0206fc73284951c6a1cb48fd830b060e0c3c6ef8d61037a1ca26b0c7410d3212549688e5309e643f47fd849f248a06f40d9875d02a2358430c8f929c6b340471a930f240243b49898ffd25a2441495f8db112de3994248897b21fa0c2c183911d12760c3c55c87370f1e377c5e181c1176606fc51f894912a225ac94b89d91c4606f49118e49023a3a7c6d58e53138a4b7c8bb87250d1a3514504873913a6273c5a184a1094644c47438ef11f963f348c68e8d0a1e39e47178e8325c62a1c7e18f990e824aec34c8d77217e3d546828f6b1cee06a44ef4e65a5a206fc6c58e431cca3682711c7390eba06cc0de8d011c6a4c3c968830b061e377c0e08ef10a1e388c1bc87410d32358486b8f9324ba1864336867502a246549238e0b19ca44ac6628d1f1eb135863a0850f0d1a32dc30c866d1e5a05448ca924719c932de3a086990a1e1094910848f092e1cdc90086b91f2a32ac8ca8e190cfe341465b8cd11a4e3b2c39a8d61256a397c69c8e09222216bc9a490cd01a2027c83e8f7b2206326c6448ef70ab63812655c6990a1e109424784970e6e19bc7568cab0942435466b934926d239fc8cb8f5e9c47143c9108e35261e07049688ea31be60cb491890d71e5a1d04756868d0d321ae486a8e231f2a32fc84e4f99865a0de47514ef1a5a206fc82b91f70e820de46d0530f837a1ca271ace35037a1ca271ac1c10c1e4b443458f930e820cb475183790e7134060e092d11a02183c71a81e1261e1d047788f989c6b0704680860f0e721cb471a868b23b6483c7c98cc90e8235d41bc8e509c6b06f43944d019a024b440df87391c6a143c6888cf71c6e1cb47cd930f03da1ca468087391a2233dc0e092d1037e38d42878e370e5a3e6c1bc8e9324424bec201840507f635747a990091f2a0a4439a861524aa450c7364e3783c24c3c71b52fb9a2233dc68092d1037e1ce471a850f24de39440f083791c6f38dc97d87409a2334440e092d1037e340439c8e350a1e46dc39681e1261e38dc3a08df324621a64711914721ae19bc33686b919a2331c7cc81bd1fb612846714fdb83664352671d2d126d239fc1ed840b081a338c3928fdb1e113e660de8728a36f4b440df8d010e7238d424a850f21fa394c8db86190c164a14695815121c606f425791190e5245cc89c86b10e82301c1bc84011ca146de68081c1037e1ce471a850f236e1ae492a91430d3e1a646ba8d2b0e8212bc1bc927d1d2546de0d98d0103824b440df87391c6a143c66491b706f24c3c74981ed03c237cc3948dd72536127c3598cd71eb546de0e08cc925a206fc51f920121da4c4c7fe91b712f64b3c68087391c6a12544a491b9127625444b88f7d13b236c40d989df1fb23f247468e5322a23444287848f21fa2d0c214842517862ecc45087410d323e4c7cc81ed03c21ca44e28a07093e4b9477e89d31cf24d24730916519ae3e0474191371a4e39fc82c8fc71ace4bd465491d325c64bcc96f867f2092343c95d9159150e273c65b8a771f863fac3a28f8520ca323c23a92db154a25849738ab11f722ab47c38dcf1fce3edc6a78d4b1b9a2a3c29e8a8c9f3338dc80b8df3038e3e648274cc9a5a233246638c0b1f26376a8a1c6b90d6e1a6434687410e52450c9874d1183824b440df8d010e7238d428786710cd634446f992311d7e1cb498781ed0e52375c97b8cb1237e127c67e868d1a2e32946ba91d91a56335c34e81b31eb534460e092d1037e340439c8e350cd619cc33884951292143c24790fd168610a42129221240243b49898ffd236e25ec9678db117862ecc4508a3f1d4638dc1bc81ed03c21d0468892bb1d7e465439489c50e5a))) (q (ReplayFast.packedGroup 6 0x4b4477b8ce919d644fc7578c710de944fe39b92651e1d446e248897b0a1e06f439483db18ba490438f89c51d2e25240e08bb30e7248849688e5d05560a8415387a70e6e2ae48928e451a4a446c1d98d3f1dee06cc4ef8eed0e6a2a3c89f8eb52256367c3948739206e3e4c35f84cd09961d047018db91e023b2487f90209b3f34ac8c6842721da4c4c6db92cf13ae3f6469f90e90e3e4b440df8a3f11422d0c91086870d1a2f0c8878d751ace1cb45048daf220a39e44a8896f1aa63a0c4b59297150a4b7c4e98a9b139e3e045588feb1f8e3f7c7f292e325b64b9c53e8aad15263f045548fed235e2d247c18b472396367c6cc8d7d1eae3b246c2512b9a7e12444bd90e90e3e2ecc96881bf147e109c4508b43244233cc95891290d0e1a345e18d750e5a282488292b3172a4aec7f78ec91b3244ac7ab4eb59bbe190433590c1225241c43468d750e5a078475a4eed87b61cdc1d98ef724224a1c28f8635218240cc776869f19d2385464b8c98a60b12449824e97837a3e3c38f90711d2e35840d9872a9d2f4b440df92171de612543948e9722663e3c1ed868d0e72397415582a70e6e0ecc77b84df0e5a07848968ec5065a48a43a051c18e4a02548e091a6a413397415592090e6d3fce1ef8ff2a4fb42ec9688d4306160c0439a81b3200b3e940e0906d172a271490090ed26263ff473b849112f64b3c4eb88a122a2358496881bf23f61ce415382a1224a359c6d78f3912e23df44e98fcb05562ae439b87a71ce62d0c212849f09e6123c24b90fd178639044a48e5d176628fc4ef8f811f8a3f1c74192e322b240142008e5f24fa425c8068ab103c23f7c503926f1cc246e47ab92f31aa23662802d06d0aea127c9688e5309e648049ac8d8f0d1a35d477b8d71200a40549379059194a43e4776869f1dfa342c83f8d04a177358496881bf23f61ce415382a1224a0aac55c87370f4e39cc5a19221093e390472984f322a23e9473b849112f643f45e189491cba070451f815121c6277c85d8ecb0cde15d48d58b9517161cd454782911d66384489c830b04421c941ed83b326b23dd477b86a124aa45947ad4e11938a480487693131ffa4b3c4eb88a11ace36bc79c89711efa274c7e58f811f8a3a2c7e48bb325a23fec3458e110d321a8481b91c91eae397c7e98d99212e368c7f750bb9ac24b440df91fb0e720aac39b87a7093e394c7d28e771cba070485d91390c7a3fec34591db0d4240dc70e83d108164b0a89cd2d1037e28fc4e2920121da4c4c7fe8e77092225ec96789d7114245446b091fb0e720a9c15091251ace36bc79c89711efa274c7e589df1f023f147418e8b1f923a347e392e3150e3f0c1558ab90e6e39cc5a18425093e3904279848f092e2f0c4a481c1176638c49919315248e25ac89c8cdb207e3d5c6cc929b1cbe4d643468d27172a0f846a68feea5374a8c5ca8feea1771cdc24f84f325a206fc8fd81c11a860c2c73590bb0e4a08848c7873520da3dd41ef840b0802397c819927d19ce40340f0929a9eeb127c279849121fa4b449ac8d8f0d1a35d477b8d71200a405493790591eea45ca85dc73707b631741d9852b1a2a42ec8984fa5938a480487693131ffa39dc248897b259e275c87e8bc31d1639044a48d611cba07045d988a125a206fc51f86190c1e19b430a860b250a19c433a8b9517161cd45478fa50e722d0c15582a11ce60a9c1488737224a3d0c8a88e53093e4b846b381b302a225bc6d78f3913be3df44b58fd913a63f247c08e8d1f8a3a0c6d29245227639ac110872507b63174898852b23ad44ee4ef849f138a4b4498a92472272336c81e8f570d62366481b8fef2546397a922d2d1037e415c910920106160c1c92292470d6240fc81b8d7b22753d0e900912515721cdc39a92d1037e070439c82911ce62d0c82b9221151e2e5487693131ffa25ec96789d717863a2c4a48bb3114228fc3968a09220a07841968e8712de30bc7468f7d06160c1c0d989d3223a277c7e592f51f024acc73c92df1c5e3fbc74189cf25c636646d28feb22b23d5c6e98fe51f0a1a647bb92db1aae2a0c9738ab31fbe48140a88f431c1649148218d2b2266463486c91e71a5237bc6438c751b0e04bc6198dbd20464a641008d9d1c9a2ff46b2926d04563c92902d2d11c923a7c0b4920522ee1a3477b913324f13e9630c90fd1cba143c6cd84f31d4e1e9c39c4ea7a5a21cb40f08ea7201a1cdc185830724123bec7d24e779786271472089491ac207045d9920111424b440df8a3f1b16431c6ec8ccb1c863bcc910872d14121ce45a18f57220a07841508e730f4e0a9c6cc8c2f172a44947fa830b060e493c88e8efb0e6a012414880d1036635ec4ef8e77183618643078151264605c47f7897b2565306e6ef87390cee437476491ab18ca306a720cd611cba070496881bf092a185c7209217241606f48638ccb1de64884396873903c20aac1509169054e1cdc89e900d06164cfc8cf90dd0e6a46ac0248291184a2fe40b3816b02b6054c63e8def059634c47a4513d8c2e1a1c6c18f910c8244a490786f5099244f481b86cb1cbd358696881bf1cca358424a86171c823af40de8ccb0e824884394872d0e720de46d68d49249935866b081bd0e5136b60f08dac9ac34b440e08e650d0e44a40df81bd1ac23fe48cc8e350dd21bac6eb8df903c2) (q (ReplayFast.packedGroup 6 0x1cdc9308291084e48840de92f924ca393c8e8927b26bf4d7c7c4524f9a021cdc6969207085210940d9872b25a206fc83484fb21b62ae451f8ccb1412277c0de89c52282109c4508da9262636dc3969105257e275c7ec8e791d063a2c73a8e8d181a30246078c111e422a147e18c0112de1ce491487411ce63d5c8638b9503822ecc5a1830b060e493c88e8a8f25ea2a6c6e28ab113a63f7c7c08e2f25c62a0454b8aad1f823fb45a48fe121ba183c9918fef1b322f0c1ac83511ac14376968872d03c21ce414892211cfa0de40df90691de6437498391e3189e306a74bce971cc63b2c7b94e97a40e3a5c39287390522109c91081bf092a485c994872d09ee332c3a0872b1cfa3b6a994c617092a3dcc903873926524b440df92171d2e1c941488427244207847c790a909ee332c90e87410e563b6e76d87731cad3e3e968842703c2125439287390522488401e91571f1e380498b8bef0e563a4427f9169043e1d049388ff49f1f07046bd925f03661caa7b9c1bf242e12549038e970e4a4c1c5fb92290e814c1e39c8291084e488401e8e01262e02a43958f1d260d481e0df92070e823b8c7b94e9982ae42e293dc2910e4a4b4439681e1007a0ae47b080d117de3fd45f8c21f1d21481e0df8739240e1c945f88ee31ee5481e1bc90bf0e5a0cb496881e1037e06f48ab8d010e6e304c6078c0d181230441ed920724123e6493d871f18e641c474c90d120ae33647c78ef3258d2fc67ab8739052200f48ab8bf119662fdc9808f1d23c602a400692092506498a659c739052239f47398379168642fc396832d25a207840df8a3f037a27148a0803d22ae340439b8c0d1812303c6088f211a5a304c38f8dcb1d5648040e08dd920ae33644a4897b114232cc24b8ef3036604744ef92571a1a3bec792911d217209141208243001e361c547906723d2031490c935d1d2134369688c6d860e31b292bd2d1037e047438f8cd920ae480439681e106160c0486f9261253e3fd48358d7b234d2fc61bc90bf0e5a0cb496881e1037a455c68087371826303c6068c0918224c045f883db240e482438f8f9918e649ec66c925720e243447c792c79b0e4b1a5f8d0bf06f24c0406480cb25a21cb40f081bf007a304c6078c0d1812304438f8dcb1d56415c66c8bf106160c1c77d8f252172003c748823f20cd2fc66098c0f181a30246088f05186a05740a88f2517e208847485301823a4b42931c73923c6498c0684bf781962fda72bc2331cad42fe0df81b30e561c7c8fd51c5a38a42fc3a05141910e02d4444525f837a06fc7d28e4325263d9e73b8740a2af06f43944d018e3e06fc68081c1007a455c39f8f672442497c39c81bd0e521a1c775923d837a1ca434392d103663c643958f9f225231c27b3cf671ee54b5e39f92d724793d9e0e08dcb22ae00f49688cd920ae06f43948f190e7e1ca434391852622186430a9223206e05442648bfb1ece3e548a051579a02070401e91571d62415c6b18f73260247ec3a0873925a21cb40f08d9b1de606f43948eb119b23c64187825b05220aac6b08d0d1bda43449498d6f226618546424f7383661caa758d2211d61455e6e592211d633ac439c4d019a0206f48ab92210e720a4424a92171ee6454c8b481b30e55454e0e086170e52480401e92d1182630346048c110e7e454c34387251dae086403493030e563d9498b8d7b262240dc9119133208e2fc482e53038e7e1ca4968918526063e428abcdcb1a0300f49688d011e3206f43944d019a0206f43944d019a0243f40e090f10e72096c0de873905224c7639c81b324521cac3a0837923c61cfc8c28e5d0d0e182c81a8f9f18e134060e0803d25a2340430c931d037a1ca478c8739230a0de4155874122ae35828c2c7290e7e1a1c8c38d811f3e483c8948c7123094c760d9872a9a0334040d9872a9a034b4401e81bd0e523c640e08c13181e30346048d010d0e3e7c74f815117f61ce412d8291228209348b88219042e1a7c392931d1ed93c666bd83db1c924402680d2d10e7e0c3c0de8729007a340483883491bda316c0a88e270e5a05045fd8def042e1ce412d8291049934066808738a46344b461f4d01a5a21cfc18782ab1a01372e38f8dca9b8f0b4c7774fa5837e41a2640c1bf0e3e47ec0d9872aa2371c7c0de872907b61ce462e92412236182c64090710d0e1ac46b08fa51cba0aac3a0922909fe19d46e34c81837a1ca41ed8c5d2482446c3058d2b0c2a1cd474b81b3250a18640a8871f03821ce4214842524424b4481b93591816128c396932f1902143c24786750cda19c49188f190e82435c8ca925d1a3e1b4c6688d271a7a3314661903323ae44ba78cc4a30e720de478c87371a2a3974714901918e6466c35092471a6d345639b84a307b63bdc68a8f090a4e33a477a8d2726a611748424c81a5a206f439483db18164d6481b900b18ba49046958d470e3e3a5c0df873924424cac6c590c70e823bcc1bc8f1d1e32361c64091071d961cdc7a0839324c243047fb511b8e3e06f439483db038206fc88d932b1b161d049498e770d0e360c2649036a52741c494990d0a23706f439483db18ba1c7c0e0873924424b44287911b1ac241c4868917d22523e4c35f920f1816133426584a30e82133c9978db906f239f493a92531a4a3b2c69e9353227e38a42e48c26a27f) (ReplayFast.packedGroup 6 0x1cd430a925f092a25242148d2d0e6e109424790db092225ec28790fd0e721e9c6098c0f182230247e88ab920da169488789df25a206fc51f914117662a34606868b0d6647547a5814117f6050c7058f4114ea3bf46cf872d03c249a28eac68b1686277c38f9201114236a49898ffd1ace36bc79c89712596275c7ec897b1efa274c7c08fc51d064b447e392e322b22ac47ef89491fa63a2496f89cf1fd6369c96d92e7155a3f047f68b4915063a2c7e48e8d1b4a30046d18bc30e722ecc49891d50e5a28248a2910521d6353c7408fd51ad63e0c6e48b47168a3dfc7eb92191eae42dc5ca8fbca3ab475477e90d508c24cdc83b8462a67b070438f92010076481c21284290e723b0c8ab87351a72380430a91850366277c96881bf147e2714745872920da22848a08da926263ff45a18bb3151a34b46098c0f1812304499e86b922da36048ed90710d1a380c34c8bc31cca497c88787411eae397415582a10922123c24a8d671ce6366439b8ab9242225ec4a48daf1e72436c3928fd1259e25c47b08edd1fa6275c7be90271fb2274c5fd823d1f923e044988a771f8a47a46d18b9524fa4c9269cc1c10e3e455c39a8615230a1ca4836803b25a234b47ca8289019a45f460a828f1a9245b46b0868d24be397415582a1091e1cdc69285751a72349c8cb92110e4a04740068d891d2235c48c79032a4231cdc62e90c124213b0e0d9872aa40f481c0d9872aa40f070401d91570e6a34b49038c8d8e3e336430a92d1037e06f48fb8dcb1bb2415c8fd87290e82123c24b8ef309fa366c396929303c2358472e923f1cb248ec39c8c8d06f2482415587450e4a1cdc2b98ec31b76377c18583590cfe31f47535207a2ae1cd40e0871f0c2a06f48c24d01a5aa3fba8abd1571a021cdc8b791571a02481c38f8e97237e4852796c741038206f40d98f2d245148563a092d1242a488c0e08739037a1cdc0d98e9f1c9248a439590711e5a47546b08df3240a460a8dfd2d11a021c7c74b9215240e455c39b873906f2488c96881b31d3e39243959071237e47546b0929f240b397415392049d2f3a5c0d989df0e5645049038427114236a498989491b6e4b4439c82910852109491081bf147e06f44e28e8b007a455c6808737181a30246078c111e4234b4609924f21fa1244247897b21b64b3c4eb8fd91f923a3491a8ddf0f1e0c2c18391b5223a3c947b690b912de24ec97a86191a763df44a892df13a6273c7c08feb1f8a3f1c8328e8325c64b6c5428fc31afa39f45f8915f26b240dc39691331b0e055c8308c230032446c392515f837a2714903842711422d0c96881bf147e45046808ab91b524c4c6db92cf13ae3f644b78f7d13a63e047e28e831d163f247468c0d1812303c6088f21150a3f0c39c8e7325aa0a449108e7d127625447e392e322b22ac47ef8a8125ea4b7c4e78feb20ca4b6c5ca81c1176600f48ab90710d161a1c6b090e917860a9c7f7915f1b3238047ab8dd321863ddc7658d571e3a2fdc8f38c191b3a31d26becb950e5607045a1873915721d046be90b70d323e4c7fd868d243232dc7f782a723ba46ea91ad2d1037e28fc0de89c52282481c21388a11b524c4c74b89491b6e493c248897b259e275c74581b313be3f647e48e8d1a021cdc6968429084a1ce424790db0a1e2e5439581c117660a445a1803d22ae2ae46068c09181e304479092350e821a647fd8f2d24ba07843968a0725ca1b1c36a8e79016a2f0c8dc8e831c0249245428d7b1f86302c62d92d50d1a358415391dca4bb34048ab81bd240e070474b81b30e723cb439587410d32143c87e803d0e6e46448c1925d1f26186433886750cda05448ca8e19028633447068c9d1c59460e6f991830f4e38e2796c72b0e821a647fd850f21ae3cb475f868d0d7219ac6555235a5a2481c39c924f091e43f40d9872b03820a4491081bd22ae340469683791cfa48d46b091d120e244a45f891a91816421c9304bf18e720a4401e91571af60f6c700872517de2fc48af5261a0e21ce41bc8429084a1cdc62d91a91f3e1cb4860832d24c24adc77b5235a40e1ce414892211cfa39cc1bc8d010e6e34b4214842525a23a5c927848f21b6124487e81b30e56252421388a1168606fc0de9141007a455c55c8c0d1812303c6088f21054e457c7008d7b246a405c61a8df3068e0cb419f8d5d0e5a375c93e868b1bcd48d64ef89c51b524c4c6db849112f64b3c4eb8fd9172a1cac96881c1176606fc51f835b246a07841a98bc30d161cb4503900524fa38c48a88e79151e4c8c98a8d6725ba3a0c97a92b325e638bc5428dc31fde3ee49718a9b139e36647c38a8115623fac6e98fe71fbe3f947bb8fb71fba3ed261ace5d240e1ce474b848f092243f40d9872b03820a442148425244206f401e91571a021cdc6969191253e44a48058f9f180e49a4860872d186a054495b8bfb1d964a1c82552b78e6e3cc47fb8ef5256d457e059915ea49f3a5c0d9872b25a2481c39c894903820a442148425244206fc0de803d22ae340439b8d2d20d248a48638ccb1de613ec3a0872d06f239f40f0924f24c24a7c8949265054e3fd47008d7b206e3e7c76384c9182e31947808233204e3b2435f87372182186430786151a563bd48c98f0f203a463c3925265a5a2481c39c915703661cac0e0872d03c20de494f91291a02)))) (q (q (ReplayFast.packedGroup 6 0x1c7c73bc72f037a39dc3944f0d8e5e1c6c6b0872f25a243f47d4872d03c206f439487390e361a1c60a8e0721e2431c72187412116455c72e82a705563c3439b8d411876056c6fe872507b60ecc81b8ef7031a37447638ee701b61cd48ae8f1a9bfb1cbc96890fd03823ea439687290e7237f438d8e0721e23e94721874121164a3c81b84c91b0645c430c87350086469c76e8f611bc24b3498d9192a51f1cbc38d90f11bfa43f439c8d7b234e4a3c39a4d418e52487c81b83db1e6a0104392508ba1161cbc6a087390e7e1c6c95081bd0e5135066a08c6718c6422c39f872f21fa4be438d8dd89a831ce4845873f1a821cbc96890fd037a1ca496082b918d21d0482887112656399c91084271c0e1cac61f9133254206dc3948687206e35ec72f83db262e1a5c39280431bb94b06397908b0e7e43f438e92c1265606cc39552a18d0e3052960c72f21161cfc968871d037a1ca496092210e724a84707916f0e6d4a867ca829105264a8439a508ba1fa1cbc96881bd0e52422c39c82a1189641446228d8b09ee1cb40f08f0125f2305483886871d453c063968e070e72455c9688c69056e0aec8318c3b02b606343a14c458e5e1c54625c72f18961c7c66c4c4b8e72312c62287411e020a8487e872f2116488497c92ab1f2a0a4c39a871f254343f46c58eef1c06185435c508b8e5e0cac84587410e2a41a26fec71b24013cd66bd83d501a14a566d4931312764bd44a889711f8e371494a4e1f8ba2387c394868722e21a8481a86f523223cd46738dfd2541464696881bf1ae20edc8c88f5d18161cb420591faa5431ca43438ce71a3e4a8467d4e1f8e521a1c8b886a10d3e4b449888e1f20720f6c72f872d0942132439285c91f4a12447ae8d7100d21cdc99092d90de9455e8ab873525a234b40e0871f0c2a3b0c0588bef17da02cc054872b1c823a7c676921b0e6e06f475cc71f0e5246146bd83db1d2933b667686150e723e4c3a0871f1d7244a40df81bd25fe1ca495083551a82349462a8c511d220f6c62e9213191a31c48f8911a99db185439c871f1d721cfc0de92ff0e524a846a08d2518aa314474883db24be33b46464e41a0e21c7c76180b10e5602a405987391c821cdc96b92ffa5fe3582720c73920e21c7c76180b10e56390439f82ab1ac1390634381bd0e514cfe38f84951f4a13cc39684ff0e82480430a92d10e7e06fc6cd933f24be39040f08dcb1af641c48be92210e723b5c9a38d331b8e393a7b3c73f0e5213fc7b34d498e521c7c24a8fa5230a390c9498e410e813b0e0e0871f22ae1cd47618d49197a32ec6678cae9a933b0c0de872907a2455c39a81c10e3e35240de87290c2a06cc395906d221e349c6a0914125a23b0c7248d7b03821c7c01d91570e6a18541ed87390e4a3a54034800d17e606fc984930d1c8a34948fd8e550e5a360c61e91fca283070438f9201114245046d493131ffa359c6d78f3912e24b2c6d892d11d8639246bd803b1766455c54687351a5a304c6078c0918221cdc55c85c7212e06fc0de8a3f23ee372c7558dd920ae47ec39489c50e823d5c4a4897b091e125c27e872d14120f6c4eb81b31efa44248828e871fa2277c4e98c9122ce25ac7468fd3228a3f647c08f6917864b7c5ca8e791c5e356c6cc89cf1d064b8c7f5915915023f9454b92db1a9e4a2c81d4d49a5a23b0c7248d7b03821c7c01d91570e6a18546969221084a10a4206840b1c0238ec39c917d0d7206f40d987290e5635241ed83d120da1a6439f8e650e4a349c3a082ab054239dc39b8e45091e15d48cb800d2066463c7484ec3837a3b0c90387390852109491081c10e3e00ec8ab87350c2a4b443949185036634e4700933d210e0aac1878d611b4641c48d48c5b0e4a3e4c9508c0b1f3e44a47cb872d0e82393c3658c710b921bd2843c42508521ce469c81c10e3e455c39a8615230a1ca49108737210e1c949098c5d24be143c7448d6120e24d1c95085c71dd93a2630a8e5d0f4e3bb2843c42508521ce469c81c10e3e455c39a8615230a48846d18e5d22ae1cd40e092210e3e18548c2842508521ce469c8da3012a4b4408e872920da421c744925f19db43f488d4da38e721c7c30a8d6120e23e4c9a387411ec23b52744c1c10e3e48048a091570e6a185483685a5221e22846098c0f182230247e88fd30e72027c8ee92d1023a2ae439b9185037e28fc4e28da926263ff46b38daf1e7225c496589d71d16277c7ec8fc91d1a1ca45a18429084a2ecc5468d2d05423b748438bc324be1244247849512f6436c4a48f7d1d12368c4e992df19ea33b4958912923863e044e790e91ab63f147e38feb25aa3a0c9718da722b22a0496d8ab1152e29f47ef8aad15263f045548fed235e2d247c18b4723963f5c90c8dd31eee2e546ab4da383821c7c8ab87350c2a461439492d10e7241b48438425085234e44e28da2a10f1cdc1ac835b0c8237449889187210e34d49344da383821c7c900914122ae1cd430a906d0b4a443c4508c13181e30446048fd11fa62ae439b8da926263ff46b38daf1e7225c496589d71d16277c7ec8fc925a206fc51f8b43085210945d98a8d1a5a2f0c92f8491091e12544bd90db12923df474489d325be3e044e78fc51f8e3fac7418da325c6369c8ac92db15622a0c7ef8c0d180e3e4c8a291ef1ead30360e0871f22ae) (q (ReplayFast.packedGroup 6 0x1244854533fa1fa062c6c1872120de06cc3954d819b021cfa91dc73f0d0e1c6c90d4ce199c248ea998c727060e4cc26c0c6872435432e6c183790e7141a61d983db1ded3a860df872f09223a84779871f20d13a86750871f0922432a65dccbb19721ca472f9036996b06f44e24ce199c24c9a7d6d13309723eb26a4c1bf1a921cbc1498cb51f2a3604148873507b61c9402081b3267e1caa617c73f03c230ba6a4ccb505261cbc0de8d4903661caa65ac61b05221cd290dc1c12435376639790691bb213242128cb4a437486c87881bd0e5206fc3978da520361cb477487271d3e06cc7ae872b22c241148c2521ba4361cdc39c92391d9e06f44e28729176606fc51f872f11423ba4393901b0e5a4414504897b17821cfc30c86170c2a4a14307860b12921cd48798d8d0366096c91e8f190e4a277c7598cdf1e3e402c7cf8f97042e2d0c89b91dd21d2351c76c911d1eae4acc88550f1a4361cdc39c8ecf037a1ca40df872f1dd21c9c87e8d8321e2336430a92850e6a096c78c931c99b306fc5ca873f0e5e2d0c87e906919b2486c55d8737147e406c5048ee912f61c9c39691051ada36c491c81bd138a275c7438e8d0e522ecc450873917821afc907814f129248a40d9875d028e1d047ab872b13be24c47398d99230a13447ec8d7b07b6397c20688891cf21c9466f8f071d06458431d8ce71f864bbc9918aa51a0136966d2911307b60f446ef90351af63ba4393873f0ba21cdc3b185c91d3e3ec439a81c1195d444e0de87289b4b36948898bf503661caa889cee90e4e1cfc6ef90350ba21cdc184830d20361cb488981d70e5e125488e894903b63e7c51f89c50b9e172489b8b43172a48e4450910514121ce44bd8bc1038206cc3ae8bb30e56277c8949187230a32bc8e286190cda183c6c68b8b1a564acc76c933aa2273ba4393873f1bbe40d42e88737061a172480d872d0e72444c6d281bd2016488c0e090d321fa125479d8def03661d743959187230a32bc30c873504b64602869c7390e7e377c81a85d10e6e444c6d281bd03821ca4869926b263a45325fac73f1bbe40d42e8873717ea1ce467c81bf268933e6869926b23c548e690081bf0e5d406e0de901a9b4b305439c4fc39f86369491c8a84a037406c0df872ea037406c39c873f19f248840e08e4b0e564a2472e85d10b9e103439b900b22d6488c6938f4d21fa35fc61d874123c6096c8ce5289a402392c395914b13c21cfc0e081bf147e2ecc5a188a10e52271480d87391dd225ec5e08f07206a4a2488b87411eae39cc6cc8f0d201640dc7cf916b19fe138427284e919f646e47d28963140e385487e8d071a4e34f424a90e912922e549598fee9e1b392c3958cf9038248849008729203635ec72f920f1afe4a1498b4e4b99f207040df872920364d647258e5f081a43f46834cf999b2406c39f8cf90b9e3c34805916b26b2488c693872b036e3d369078617241e186494290e29e1b1cfc67c85d10e6e1ca480d873907b6397c3928f0d241e18647b891710d423d32786c72907b61c9439f8cf90ba21cdc80d873905263c3472f83d11c2a185436086a1036e1caa67cc72919b2406c7838cf91cbe0704683c7290e7e341c2d08f1499f3396427390369a0f4a2481a872920363ba4393873f1b021af46838cf90c3234ac8d88f9f1cbe496474f86a122693ba60df872f1dd21cbc9258d63081a4abc80584110e5e124439c8e2b0e6e1cfc37290d31dd54abe6b1840d1cba4abc39784910e7248849688e2b0e6e11fc86981bd1d823e7c39291df23c63efc3a051df982a1ce2957cd630e7e193481a840d037a4aba775cdf30e723bac397849120d23bcc6b1922125a2477c24384e30e5a076c7a78f030e8230548f15137a26e452c3954f0d8e6a0c0c879518fa31e48ca6c1cd8303661caa82dc72b2402185c90786bf1f4a19e437f8cb50082416c3a04d838e5e43f40e087391c861d046c18f0d20e2455c9688783031a062438f912921e2381c665872d229e06f486381e10e52422c1ed91a921a23e7c226921f02b647ac6e0902517f21cdc75290c11e2d422e39792d121fa070478690711b061e0c0c681890e3e43c4703914f037a1ca4665872d03c2431c7d28dd90e72390c3a0908b22ae1c9402092ed0c32185460191eb25f23bbc63f8c4d1fea35047008def1e263b72601c7250e5a078402c815b20c6487c60190fb21a14bb639292d1037a1ca439681e120e2455c35f92931ede35ec79a91eb1fea0164976514f8e5e1c7c7d291290e7e486c39b914f0d7e3c2c2648fa90e4a06f4020916f1f213ea67d483db1f2e4da27d4c1bd0e51360e78690710e5e1c7c6bf4ff38b9a3fca6bfcc150e713c360de81c10e5e3c3439f871b25a243f4394868721e2381c39c8c150f0606246bf875d22df1cfc397871b0e521a1c8b78737229e3c2c397873f0e361ca4343916f0e6e453c6c18e0f0e72455c96881b324521cac3a08fa92252461475c82c1224e1cb47cb8f35183e4c347d0514f8e7e1c6c94286150e6a453c91e90349aff3c340e0872f0e5245bc39b90fd0e721cfc38d8687182a362c988875d07b606cc0a687250e5635fc30a8f909e1b3c340d9872aa0b7185c39c87290ee64c5c79a8edd20b645547648679255a3a92929c739188e0a9c9294c3b8e2a13dc7d24f0da1fa1cbc72187411e1a) (ReplayFast.packedGroup 6 0x24ec4a8896b25be273c7f58fe525b646ec7f78d991eae374c7b18f7721b2355a826cd47084a4b44757873f1266413488e814508ba3d046398ef51e6249a286cca8f231a2ae454192e721b22ab48ff8fc11ae23fb45a491cb168e3e0c8d78aa9152629f453b8cd31c5233747848cc5212534065d98b9512921afc7c984cb099a3d5c49988891a023662723c73f037e070489492d1037a40dc7cf90a9138a3a2c9ac8a091cea3a344a491f921da4c4c6db872d220a4afc4eb8fd91cf23a0c7e18e731c7a0de46058df31d5e2ae44bd8b43201a415c91090cb2182128c8058e9f178622848ab8e471a56350c3078de91ff6340c88e90ef241e133466e88891d9615d492992b2a01b07040de90a917864034949529d8e7e07040de90a917863e9492f900da01a183c94e4ea1837a1ca425081c1225243041bc8ea123161cb46c981bf07b612d43928f8b266237aa7c5d2d1037a1ca424892eb076e3bcc7c54deba3160de496881bd0e5247e460a81c1225238f45a183db0e4a12841ef8deb096a49643968d93065a3abc55c8bc3037e28fc4e28e8b141244144a490ed262636dc95f89d71d0e3a347ec8e791d063f0c8608e49114239cc5d98b9512f640346c59057091e125c91084250802102c20688bb1be241046d98fef1b323d5c7b186991f263fec30c866d1a56357c2a48d1f19aa39fa820c93312620524820845d1dea357a6f8c72d1b260de475090bd22ae4b445c58b8921d20c6418a8d431bd237c488a926d069e30b46c3500d8e5212844e292d123f222845d98b95129213fc26484c7098a3d5c7fd8889126636648748d009c7b0de48c5872d1b264b441968eaf15722f0c0df8a3f037a27147458a09220a25248fc90ed262636dc95f89d71d0e3a347ec8e791d063f0c39484a1114207045d98e3d201a39bc73b8e5d054e0c1c18584912622449488e897b07be4a5497a90911bd64b8c96f8d67180245644e792f31fd6451483292db168649e28c5c1b3037a462c3955311837a1ca498884b7194e4d640d9872a994f329c0d9872a994f1cb419681bf0e5e06f4394871f262212dc60a8ca72266360c6b082a71c3e33ac6b18ee320ae41ac72c923f1de60c1c901912305824b32675c1bf0e5e06f43949311096e329c38f91f9182a1cb41968e1f215227147458a09220a252487693131b6e4afc4eb8e871d1a358415082a7224a128c0e09129157239cc8998e491142455c6c18bb324422d0c6758ff30e6a01240d989df1fb239e47418fc319722f0c6178e77060e124488e897b25ea4a5495992df25c6273c8ac8feb1f0a3f9496d8a8325ce2acc7ef90ef19de4634874927921b231d46f78d291f5e36f494c8ef701ba446a877c72d194e12dc0e08bb3172a34ac7cb860f0e4a3e4c93690bd1eae36647f7911521de08046c34cb99fe61cd40248cb905420a9c38f81c12252430460a83591f124644934902f1a3e391c6fd8cc51be2337417f8ecb230140be9108f31205e3b2c293918f238246aa70fc1bf0e5e1c7c0e081bd225243047248d831a860c2c6959191201a387c7c487351a3e01241808d5f205e48cc7354ceba15228240df872f037a2714396910512921c7c8fc90ed262636dc95f89d712de358415082a7224a22848488d671b5e3ce494b89d31f9639e4741896b1f9a38bc97191591d163a1c7468fc315721ca49888ca7096e07048948deb180243041968e491b062ecc6758bc3185e39dc1838491223a25ec97992df1f72273c7c38fe91fca4b6c93c91450366277a93cca8325ce2acc7ef8d2e99d70a9c0de872909461cb4899871f03820d647c48e1f24d233ac39a9279225a31bc6939353009237bc0ab8ec72166466c7fd82ff1de6335c98f81509f9b25247c08fcd13be273c87292f325d134be7398d4f155246bc6978aaf1f823e0c5a38b951fda42045a490b71fc23f3c99c4deb8382425c8c693531bd54c4655c81bf0e5e06f43949133138a3a2c38f91f9114242a44a4931120162f0c3468ded0e5a2824882832d1f3230bc15383070616452c848911d1b524bd46b392bd26264bcc4b792bf25d237144eb89cf13a63a1c7e68fcb1d1a38bc73c92e31d0645647e18f85246210a40d9872b13be39dc25184a11fd612442478fe512f64b6c8a28a8325ce353c5598aaf1fbe3f0488f52318e5a1cbc82b8e591de648c288fc68b26461a3473981c117662e542128b4321e2420490c9097231a447c86d8f571a4e34ac29d845b1d5a182c8144ded9b1e06cc3954e49837a1ca49118e49023a3a7c6f6917726221c943468d591cca1cb46c9832d253e38f40b48d551cba3eb415387389ccb394c0d9872a9ab306fc39781bd023e1ca438f8e9f0d1638c48fc88a1244639246f69177023a1c940d9872f0e524c445e181c117664aec3a0868d0e3e1a2c4e290a912921cac4ef8eff1ab21a64732931509fe35dc4bd872d1412397495a8ebf20921ce45a18d9319a247348f28dd5054e48448e750f1972a252471893231aa63fba951d2f5254541be6c99017038e40327f9c5a51fe537ce0df81bd1be60cb46eb50a9837e28fa750c20d1b05364e0ec81e125a21cba879c61921e5452e8a58d930e554cfe70e81b30e5536066c0933f0e421c7c38c872f0e7e07a47504d818e724cfc0de87291b0242a40f4872f092241bc0d9872aa153360475083830e5e))) (q (ReplayFast.packedGroup 6 0x1cac27f9106a3c3486c96881bd0e521ce46a48c151cfa0de40e08e490e5a4bac7798d93065a487c0ad81532266456c0df90cb22ae01040d9872b09fe13248b886bf0e6a18648f0926d02a247ac77d8ed51dde0c2c86f82211cba464c8d98ff522463cd477b4d49a5a24bac779921b037a1ca439c8379038206fc6a48e9d1cfa1c946e584950c2e109435f920f0992376482d90b1233e4a1c75d8734a5d74b4490d81bd0e5206fc82b922103821ce46c590fd25d6455c24a8e9f1d961c941ed8f9f24823e4c8949359181634ac39681b313be446c3a090d7245a1a649a086c31d621cd486087a70e6e0c3c7a38f8d221a389c0a99098a237486c85492d1037a1ca4765872507b63e4c9ac8a09037e07046c58495138a1cb490088a120ae3a7c87e911b188e46946248db5220a43b49898daf1e7225ac4a48db712de4a5c4e98fcd1c5e4b8c975897b259e275c7e58e791d06456496f89cf206e06cc4ef8feb1fca4b6c9738ab315063a2c7438e8d1f863e7c92091291a56302c8748b950e7230549108b431766455c73983791d62132c34c89331eae4bcc8a28d4f18622abc7f78dcf1f563ddc6ab92c5061e3d1c7c68e271c1e054c8f54eb1a43607040de8729037e362c24a8ecb0e4a0f6c7c981b313be44a439c905722e21afc39a86710cea3ac439b90c10ba24d7a7c9c1b30e55380e0d9872a9d973b2c0d9872a9d974b4490d81bd0e5207040df8d8b1d9619c435f8e030d6e377c90080411d3e1ce460a9057244243f4975912903663e4c3a08df31cfa3d743968dd726b239ec6898f349ebb1ce43a0837922ae4b446c990bd1eba405c02f815323d637845fc9021040231045ff4d138dce344c1bc8ddf037a1ca424f8e1d19fe34ac6528ca320b240fc6c9906f246e31347274ecba43606fc96881bd0e52362c0208e9f0e72305482b922121fa4bac8ab8ecb19261cb476481b31bae127c9ac8ed107b63d8c2008f3506f241649178e5f19ce3d7c18782ab1d2a47d497891e302aa30149534ec983661caa765cecb03661caa765d21b03824b440de8729037e362c33a920f1d96125490080411d3e1ce460a9057244243f40d98f9313be1d046f983791cfa3b24940925323c64a1c5fc8edd1a4a0aac39a82cb058e380460e8c1f24da3b1c1ed840b1cbe47046c492c900b2339c61093569d8f486c96881bd0e5206fc39c82ab0e6e3a7c9759157206e302c8608ec706b2496a649d21b1b2606fc0e092d1037a1ca46c5849500823a7c2478739182a415c2128c9321fa4bac67881b30e56277c8948ea50c32185487981510e6e32546958ef5206e43042e88f891ff2347c1bc931120223c2277ac7370e56486c0df81bd0e52362c2478739182a415c212922119263d8c79a8f5f1cfa152477a8e5f1af211746f24c958e6e1cac91087291f3e128422c83df1e6a3d7c81f8c9507d2465a752d20125a2486c0de81c10e5206fc82b8d8b21fa3a7c67881b313be1cac9758d93217a010439c8c152442455c35f867f1f26380c3a08df306f239f47528d3b1f3e12846bd83db1e6a40e4651903f015a02ec91b92ff054e314418d92f92006458c02f81ff23d53a9690d81c125a206f439481bf0e723e4c3a083791be61afc7018d8b092a19fc894905722ae34ac7528ecd1a32346c81081ff23d63d1c39b8f5f1f124302678c1bd19e2183c9208df503661caa610cd93244239f439c837922ae4b447658ec9250e494c5fc8edd0e6a349416582c71c0249b460e8c210e8607fc97e4df5a43606fc0e092d1037a1ca46c590fd25d6364c99887391f261d041bc920f092a415c74f81b313be37d481b93592016128c6f48d0323c23ac48608e291fee4c44808cd71202137d690d81bf03824b440de87291b1643f49758d9326623e4c3a0920f092a1ce482b8e9f008206cc4ef8d7b0816103472f8df520724cfc6f491e122023a847af8ce71f1137d66818ff7061e37d27b1c1bd0e520f6c3928d7b038206fc90087411ec61a6477184ff2682390c7ca86bf2442102c20687350c321ce40218f71262e3ca481e903919463fea794c4a11ff71d0434c86bf0c323d8c7ca91291ff619c46958f291abd430639f81c122524b440de81bf206e3e7c9ac8c0b094643043968e3d0e823d8c34c8ee309fe390c7c98ffb1eaa43f486b866d0cea34ac68f919519a238a495a8cc51eb215bc1878c611a1138f6968873f037a4d643968c0b201640dc0e091291d3e30540df91571be60de48658e3d16863abc2488eff260a4bac7608dfb24be49ac39a8ef30e4a351c30c92851cfa49b4601921f02a2054c0b68efb23d631e463b8eef18be3b72757c97b0e7e0de49688c0b1be63abc55c81c1037a40dc89491f91c7a06fc8658e73215227147459359141239d4746894921da4c4c6db872d220a4afc4eb8fd91cf23a0c7e1900b1f3e3a7c5e188a122ae4a74806848f092e415c9108f7d1a563e5c6a18ffb0e4a132c02093311266391c6f4840321de22ec6d94f7d8e7e06fc0e0912925a206f481b8f9f215227147459359141239d4746894923f243b49898db70e5a441495f89d71fb239e47418fc31ce638f41bc8c0b1be63abc55c897b201a415c94e8497091e25bc7be89d31f0238bc97191591f0a432c86084a31d3e2ecc5e188a1172a33bc8c690e915623f7c68086190c2a4a1433a8151209a) (q (ReplayFast.packedGroup 6 0x1a348a8872d141244146c981b30e56277c8768d611cea4c4c72e87a7054e0aac7468ffd22964774848873715724afc4b78d6713ae36bc79c8fd9252e25ac73c89d31d063e047e18e2f25c645647c2921712923d9c248848f0a1e25ec6a992df2576273c6178feb06163f9498a90f125b64bcc90c91451eae49e434c90db269212e49884f67837a4bac8388f671f49485e0d9872b037a06fc9759071092a3d9c90b5151a2a23de498992d10e7e06f46c0897b25d61ca4346868b037e42a45e181c1176642fc9108b430e7232d47459071240222846db87350c2a06cc39589df1ac213cc24f8ffd20da397415382a10556485c9678d752296477439b894913ae359c8348b951fb236bc79c87251f9225c48bc80411d1a274c7c08fc51d063f0c7e38d7b1cbe48943a08f5724fa3664991931525463fba912c1c10d32489471d86b89f8f1cfc85492eb196a4b440de8d8112f645447bc931303661cac7fe92cf13ae3a2c4ef8fd91f923a3490088a10e521a3439c90711ac20a9c8a58d671b5e3ce44b8917913a63e047e28e831f863f1c97191591f0a39746db87350c2a07048368d7505561cdc8348725008206fc2799217172a15d455c91dd1ca62a349b3868b17862ecc85f8429084a2d0c6c78ef7075a3da45408a9715663f7c87e8d27212e2ab47e08fed16923f8495d927d1c624c8c98a8fef24323d5c34c90d51f7235146c250fd9b6e2a3439f90a925a206cc39591511ef24c4c90088a125d606f4394868d0e7241c46b082a72296359c6d78f39196a277c6c0897b1ffa25c48bc89d31f023f1c97190bf084a06fc9b3873508520aac39b8e5d0c2a07048368d751dee0eb47b48a81152e363c96789d71d163f647e48e8d1f8a3a0c7e190690e4a01042799217172a252455c91dd0d162f0c5d98b4321fa1d047ab927d1b324c8c98a8fef1c7e4b5467a8cf721b60f848f650fd8e721cfc975907103661cac6b082ab0e6e397496881bd0e521a346db87350c2a07048368d751dee0eb46c790a9196a36044bd91511ef24c4c7fe92cf13ae3a2c4ef8fd91f923a3490088a1054e452c6b38daf1e7225c48bc89d31f023f147418fc30aea06fc27992171572477424f8e5326ce1a2c85f8429084a2d0c87e92e50d320f8435c90d51fe2361479e8cf32562377c83f8d4d185e41626dbc1bf1b6e125466581b30e5536de9758cb525a21cfc0de8d8112f645447bc9313129236dc96789d7172a480402481bf26ce1ca4346868b21522f0c0e08bb3217e10a42128b430e7243f47459071114206cc39589df1ac213cc6658e53093e3f6472e82a705563f248a591dd0e6e2ae47468d671b5e3ce44b8917913a63e047e28fc71d064b8c7e18a871e5e42ec17f83011c624c544b592f325be273c7f58d4d26463ee434f86a10d323d5c6cc8fef253636fc7368d931bde36f27dcc7390e7e4bac838872b1ac20aac55c90a9196a25ec8a88f79262625246db92cf13ae277c7ec92011142359c6d78f3912e245e44e98f811f8a3a0c9688fc725c645649798fb91f0e3f9c4b592df139e3fac7f192db25ce2acc7ef8a831d163f247468fc31f0a1cdc3d38e5d037a1ca424f84f3037e4d9c5e18bb3217e10a42128b4321fa1ae477e8f5b22ca322c83490db1a5e3edc63a8a0725323d048374d4d93be1cac4a490a9178607045d9874125761a649a48d4ca1771ce439f92eb20e206cc3958d6105564b440de8729093e394c27980490d1642fc87e90bb02a21d04796869924fd3cbe39592eb0e7e06f4394868b20e21864358866d2176054477e8f2f223142fe85f8c810c2a362c39f81bf20ae3bcc6b190fd0e6a06f43948b430e7231ac8878d3f2415320664081bd0e513206640923b037e415c7798d6325d61a1c0e08b430e7243f4635910f1a7e482c39a906d03661caa905c72d1b2606fc9058ef325d641c4968804903661cac6b08d9b25fe39743d38c251d323a9a635d2d118d631b2887d2eb0d1a443c7bc931324761cb4504897b037e482c854868717861a2c0e08bb3196a41c490088a125a2486c7718d610e823d5c15382ab1ce630bc6cc914b0e6e2ae41858d6721e206cc4ef521b83661caa6c5d2eb0d0e06f439450fda1fa06f439450fd841a43f46c592eb20e21a1c0de8f6703661caa975d2eb24361d0427f81b30e55486e975921b09e606cc395521ba4361ce41bc92d1037a1ca40df90cb25d63bcc0e091570e5a364c196913324421de407a810120723924998872507b64cbc904903719c24c9c90f8c9f02a6056c6578743201e1cd2998d21b06f24b440e0872d207239240df81bd0e5248846b1810101ea1de41968d9321964bac7799331008242f40d9872b23d6054c79d921f2026418c7828737206e32ec6b88e6906160f446938efb212a483a8f5d21b06f2455c8f5874325d63bcc0e084ff1ede40948b886bf1882310c30c904aa07306fc910920aa2674b4490d81bd0e5244cc81b83db0e4a40e49118d7b0e5a0cb46c9873906f24bac779920122ae06cc92c872b182a13fc73e8f3518b23fd493982a725fe4bc476a8c511806400c748805f23d6054c7a79063187236440d1907320ea02f47ff83ff1af144ce90d873906f24b440de8729037e432c9758ef32266456c6a48e4923c24a142648e02a50b4bac77992d1243606f40e091710d7e1cd430c928521c6) (ReplayFast.packedGroup 1 0x37e1cbc38f92eb217e1a1c0de8728a17f07045d990bf085210945a1873925d632d4745907124022284968873f178642a40de87290d16))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x202000100000000110000002000000000010000000000000200020002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x202000100000000110000002000000000010000000000000200020002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H4 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x202000100000000110000002000000000010000000000000200020002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 41, 57, 112, 157, 184, 188, 224, 241, 249] 0x202000100000000110000002000000000010000000000000200020002000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 20 ≠ false
    have hv : Q7.OrbitH7.ext p d 20 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 124 ≠ false
    have hv : Q7.OrbitH7.ext p d 124 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
