import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x12c651278)) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0xba16c2984b) (leaf 0x1fe3dc778df))) (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1c234466891)) (.fork (leaf 0x13623c4688b) (leaf 0xd85a9350)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x188f0a2ac)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1e220438869) (leaf 0x1f23d45c8b5))) (.fork (.fork (leaf 0x1822042083f) (leaf 0x1ee39c718a7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x130830))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x14d69328a)) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0xe21a432829) (leaf 0x13e23c0f80f))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1c23746d89d)) (.fork (leaf 0x16e2644b887) (leaf 0xecdd23a2)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1131c5)) (.fork (leaf 0x1021fc3c871) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1e23bc748b1)) (.fork (leaf 0x16e29c51827) (leaf 0x114e22442)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x13766727e)) (leaf 0x1762d459893)) (.fork (leaf 0x1c220430859) (leaf 0x60040))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1a62cc4b893) (leaf 0xe0dba372)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1822fc5c8a1)) (.fork (leaf 0x1f22043c859) (leaf 0xb65652c8))) (.fork (.fork (leaf 0xd212423845) (leaf 0x1e23b4728cd)) (.fork (leaf 0x16a2a4528a3) (leaf 0x10ae0e264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x1656c3298)) (leaf 0x1822e45a899)) (.fork (leaf 0x1da1f43886d) (leaf 0x1d638c35863))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1c2364688a1)) (.fork (leaf 0x13a26c4981b) (leaf 0xf6de625a)))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x1d63346584b)) (.fork (leaf 0x2904a08c11021441004) (leaf 0xced96242))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x15a2ac4582b) (leaf 0x12163b272)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(inc h 35 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(up h 45 [46, 41, 37] (by decide)),(up h 127 [123, 119, 111] (by decide))⟩⟩,⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(prev h 11 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 61 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 56 [52, 64, 120] (by decide)),(cycle h [90, 92, 122, 124] (by decide))⟩⟩,⟨⟨(up h 32 [31, 64, 96] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(inc h 44 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(prev h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(up h 64 [63, 60, 56] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(up h 120 [119, 116, 88] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(inc h 38 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 48 [44, 64, 112] (by decide)),(filled h 31 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(prev h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 96 [95, 92, 80] (by decide))⟩,⟨(up h 60 [64, 44, 124] (by decide)),(prev h 1 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 52] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(inc h 51 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 54 [56, 62, 118] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 112 [108, 104, 80] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 20 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 85 [86, 69, 21] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x130e5a4b2)) (leaf 0x1822c456891)) (.fork (leaf 0xfa1842e81d) (leaf 0x2023fc708c1))) (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1b235469895)) (.fork (leaf 0x15a2744888d) (leaf 0xdcdb224a)))) (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1822fc5b8af)) (.fork (leaf 0xfe1e43b837) (leaf 0x119882))) (.fork (.fork (leaf 0xca13422805) (leaf 0x3d03c0748e61c832054068)) (.fork (leaf 0x1c230450899) (leaf 0x106605408))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1576a7290)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xde1ac3182b) (leaf 0xe21a418829))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1c237c6785f)) (.fork (leaf 0x1b22644a819) (leaf 0xf25dd3b8)))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x1d234464889)) (.fork (leaf 0x14622c42883) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1d22a444829) (leaf 0x11be3026e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x14267d284)) (leaf 0x16a2cc4a835)) (.fork (leaf 0xca18c22825) (leaf 0x790ea1cc390610a2))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1c23644c859)) (.fork (leaf 0x13225442815) (leaf 0xe75c7250)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x400608be1782e0580a0)) (.fork (leaf 0x1021f43d875) (leaf 0xbb56f2dc))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fe3c4778af)) (.fork (leaf 0x16a2b452825) (leaf 0x10f617268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1320640b809) (leaf 0x173ee02a0)) (leaf 0x17e2ec598ab)) (.fork (leaf 0x1de1c43784f) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1d2394718c5)) (.fork (leaf 0x13a26c4a81d) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x1520a413809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x19224444885) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x1da2c4568a5) (leaf 0x13b8c6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(prev h 36 6 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 46 [48, 62, 14] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩⟩,⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(pinD h 0 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(low h 116 [115, 114, 120, 100, 84, 52] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(prev h 24 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 47 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 111 [112, 103, 47] (by decide))⟩,⟨(up h 76 [74, 108, 12] (by decide)),(prev h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 84 [68, 116, 20] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 41 6 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 108 [112, 76, 44] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 3 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 119 [120, 127, 87] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 27 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 76] (by decide)),(inc h 55 7 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 55 [56, 39, 119] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 84] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 68 [66, 72, 100] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2041081101201401802003) (leaf 0x13d84a)) (leaf 0x1de2bc5388f)) (.fork (leaf 0xfa1842e85b) (leaf 0x4007f8fa1ec3785f07e))) (.fork (.fork (leaf 0x10312b) (leaf 0x1151d1)) (.fork (leaf 0x3285509a11822c4100a) (leaf 0x12589a)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x2b7)) (leaf 0x1121bd)) (.fork (leaf 0x1ea1f43c875) (leaf 0x1f23a46c8c9))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1c22844f89d) (leaf 0x131832))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x15369f28e)) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x1d21c434849) (leaf 0x16e25c1b817))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x16e25c43817) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ce33c63847)) (.fork (leaf 0x2022043e871) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1e23b4688b1)) (.fork (leaf 0x1d22a453829) (leaf 0x11862926c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x13be70280)) (leaf 0x3643c85d0b416628849032)) (.fork (leaf 0x1c61ac31823) (leaf 0x7c078))) (.fork (.fork (leaf 0xe21041882d) (leaf 0x1c23646a899)) (.fork (leaf 0x16a2744a893) (leaf 0xe45c124e)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1822e4588a1)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xb8d6a2d2))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x10f1ed)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x10ce12422))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x16c6d129c)) (leaf 0x17e2f45d83b)) (.fork (leaf 0xe21bc3584f) (leaf 0x13a25446885))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ce39471863)) (.fork (leaf 0x17626c4981b) (leaf 0xf8dea3d2)))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x1a23346288d)) (.fork (leaf 0x14e25c47887) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x1f23d4748d9)) (.fork (leaf 0x1622b45588d) (leaf 0x124e42274)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 1 [2, 3, 5, 9, 17, 33] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩,⟨(up h 46 [45, 48, 62] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩,⟨⟨(bitC h 20 0 1 (by decide)),(bitC h 39 1 4 (by decide))⟩,⟨(low h 69 [70, 65, 77, 85, 101, 5] (by decide)),(pinD h 12 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(start h 3 (by decide))⟩,(bitC h 29 1 2 (by decide))⟩,⟨(up h 58 [60, 62, 122] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(inc h 46 5 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 52 [56, 36, 116] (by decide)),(cycle h [11, 27, 75, 91] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 120 [118, 104, 88] (by decide))⟩,⟨(up h 84 [83, 116, 20] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(inc h 39 7 (by decide))⟩,(low h 89 [90, 93, 81, 73, 121, 25] (by decide))⟩,⟨(up h 49 [53, 17, 113] (by decide)),(filled h 59 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 56] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 96 [92, 88, 80] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 2 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(inc h 53 6 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(prev h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(up h 124 [122, 116, 108] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x133e604be)) (leaf 0x3603c0588ae1582a048030)) (.fork (leaf 0x1be1842f85b) (leaf 0x42004))) (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x16224447889) (leaf 0xdedb636a)))) (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1fe2fc5d83f)) (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0x11a804))) (.fork (.fork (leaf 0xae12423807) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1c62ac538a3) (leaf 0x108e0a264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x15e6b5294)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xfa1b43584d) (leaf 0x19a32c2684b))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1c237c6c8d1)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x14a25444885) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1a21c428849) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x1762bc568ab) (leaf 0x11ee36270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1448d8)) (leaf 0x17a2d44a835)) (.fork (leaf 0xee19c31827) (leaf 0x11e21c07807))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1be36c698cb)) (.fork (leaf 0x3283505a09c13025449014) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x19231442845)) (.fork (leaf 0x1021fc3783f) (leaf 0x11d80a))) (.fork (.fork (leaf 0x1961ac2d84b) (leaf 0x1fe3bc5786f)) (.fork (leaf 0x15e2a453827) (leaf 0x112e1e26a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x1538f6)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1021c437869) (leaf 0x1722dc548a7))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1ba2744a81d) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x1de33c6388f)) (.fork (leaf 0x15226444809) (leaf 0xd65a5246))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x110a1f)) (.fork (leaf 0x1da2b45282d) (leaf 0x129e4c276)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(prev h 37 5 (by decide))⟩,(low h 88 [87, 86, 84, 72, 120, 24] (by decide))⟩,⟨(up h 47 [48, 45, 111] (by decide)),(filled h 1 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 13 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 95 [93, 127, 31] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 3] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 49 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 112 [111, 108, 104] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 66 [68, 74, 82] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(low h 74 [73, 76, 78, 90, 106, 10] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 98 [100, 66, 34] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 101] (by decide)),(up h 119 [127, 87, 55] (by decide))⟩,⟨(up h 83 [84, 87, 19] (by decide)),(inc h 28 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(pinD h 58 1 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(cycle h [83, 84, 91, 92] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 10 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x12d653278)) (leaf 0x1de2c45788f)) (.fork (leaf 0xb614c2581b) (leaf 0x1fe37c5f87f))) (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1e238468891)) (.fork (leaf 0x15623c45883) (leaf 0xd95ab354)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x158900)) (leaf 0x1822f45689d)) (.fork (leaf 0x1e21c428831) (leaf 0x1822fc5e8bb))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1be27c4d88f) (leaf 0x1025fd260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x15069928c)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xf21c434849) (leaf 0x420740c815))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1c23746689d)) (.fork (leaf 0x1ae2644b817) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x1ae32463887)) (.fork (leaf 0x1021f43c861) (leaf 0xc257d23c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x2023c4768e9)) (.fork (leaf 0x1622a453889) (leaf 0x11662526c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1408d0)) (leaf 0x1762dc59893)) (.fork (leaf 0x1c61ac32863) (leaf 0x6604c))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1f23646b8c9)) (.fork (leaf 0x13a2644a893) (leaf 0xe25bd24e)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1822f45c8a1)) (.fork (leaf 0xfe1f43d83b) (leaf 0xb7567236))) (.fork (.fork (leaf 0x19216424845) (leaf 0x1da394668ad)) (.fork (leaf 0x15a29451825) (leaf 0x10be10266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x168eca29a)) (leaf 0x1822e454899)) (.fork (leaf 0xda1942682d) (leaf 0x1021fc3e87b))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x400708de1b834050060)) (.fork (leaf 0x1762744d81b) (leaf 0xf7de83ce)))) (.fork (.fork (.fork (leaf 0xce0dc13807) (leaf 0x19a32c6284d)) (.fork (leaf 0x18e23c44887) (leaf 0xd0599244))) (.fork (.fork (leaf 0xea15429845) (leaf 0x1f23dc7a8b9)) (.fork (leaf 0x1762ac5182b) (leaf 0x12363f272)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(inc h 35 6 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(up h 127 [111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 104 [112, 120, 72] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(pinD h 63 1 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 56 [40, 24, 120] (by decide)),(cycle h [93, 94, 95, 96] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(inc h 45 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 52 [56, 60, 36] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(up h 99 [100, 107, 67] (by decide))⟩,⟨(up h 64 [62, 60, 48] (by decide)),(inc h 5 2 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 29 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(filled h 37 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 96 [94, 92, 80] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(inc h 2 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 100] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(inc h 26 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(inc h 52 6 (by decide))⟩,(up h 92 [96, 84, 76] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(cycle h [61, 62, 63, 64] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 3, 51] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(inc h 9 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(up h 124 [123, 122, 92] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0x13e8cc)) (leaf 0x1e2304588a9)) (.fork (leaf 0xfa1742681d) (leaf 0x2023e4708c1))) (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1aa34c62895)) (.fork (leaf 0x19a2b446885) (leaf 0x12681c)))) (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1fe3045f8af)) (.fork (leaf 0x1ee1e43b837) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1c629c528a3) (leaf 0x10760740c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x15aeae55a)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x1b226444819) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0x14621441803) (leaf 0xc958b240))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1111f5)) (.fork (leaf 0x3a0580a914c29044028) (leaf 0x11de34270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x145683286)) (leaf 0x17a2d452895)) (.fork (leaf 0xee1bc33863) (leaf 0x11221404805))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1be3746d8d3)) (.fork (leaf 0x13a25442815) (leaf 0x129822)))) (.fork (.fork (.fork (leaf 0x108121) (leaf 0x19a32462845)) (.fork (leaf 0x1021f43a86d) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1961342580b) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x16e2a4538a3) (leaf 0x11161b268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1321640c815) (leaf 0x152874)) (leaf 0x1762cc5583b)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x1f23645c899))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x1da394718a5)) (.fork (leaf 0x1422744a81d) (leaf 0xfc5f125c)))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1922a444885) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1622b44682d) (leaf 0x128e4a276)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(up h 128 [124, 112, 96] (by decide))⟩⟩,⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(pinD h 13 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 95 [96, 87, 127] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(prev h 48 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 76 [68, 108, 12] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(inc h 7 2 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(bitC h 57 1 2 (by decide))⟩,⟨(low h 84 [83, 82, 88, 68, 116, 20] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(inc h 42 5 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 3 (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 44, 76] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(cycle h [76, 92, 108, 124] (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a05406805) (leaf 0x12fe584ae)) (leaf 0x1822c4578a9)) (.fork (leaf 0xfa1742d81d) (leaf 0x2023fc7c8e1))) (.fork (.fork (leaf 0x620b41580d) (leaf 0x1ae34c49853)) (.fork (leaf 0x15a2744688b) (leaf 0xdbdb024a)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x2bf)) (leaf 0x1822fc5d8af)) (.fork (leaf 0xfa1d42a835) (leaf 0x2023fc708df))) (.fork (.fork (leaf 0xca12422805) (leaf 0x1f23c474869)) (.fork (leaf 0x1422744c821) (leaf 0x105603404))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x1546a1540)) (leaf 0x1ee2dc53837)) (.fork (leaf 0xf61b435863) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x1b22644b889) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x1131c7)) (.fork (leaf 0x12621c42883) (leaf 0xc5d84306))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1e23a458871)) (.fork (leaf 0x1d22e4588a9) (leaf 0x119e2c26e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x13f6774ec)) (leaf 0x1ea2f45a8b3)) (.fork (leaf 0xd219431825) (leaf 0x670ae13c24045086))) (.fork (.fork (leaf 0xe210418829) (leaf 0x1c236464899)) (.fork (leaf 0x1aa2744c895) (leaf 0xe5dc4250)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x400608be1782c050040)) (.fork (leaf 0x104a07) (leaf 0x11c808))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1181ed)) (.fork (leaf 0x16a2a452825) (leaf 0x10de14426))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x16fed829e)) (leaf 0x17a2ec5589b)) (.fork (leaf 0xe21bc3384f) (leaf 0x1d232454889))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ce38c51863)) (.fork (leaf 0x1422744d895) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0x1520a413825) (leaf 0x1da3746684d)) (.fork (leaf 0x19222443885) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x15a2ac5282d) (leaf 0x126645274)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [6, 10, 34] (by decide)),(prev h 36 4 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩⟩,⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(start h 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(up h 116 [120, 124, 52] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 24 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(prev h 46 7 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(up h 65 [66, 67, 73] (by decide)),(prev h 6 2 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 120 [116, 88, 56] (by decide))⟩,⟨(up h 84 [88, 92, 116] (by decide)),(inc h 30 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(prev h 40 7 (by decide))⟩,(up h 90 [89, 94, 122] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(up h 24 [20, 32, 56] (by decide)),(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 3 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 54 6 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 84] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 68 [67, 66, 100] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x134e624c2)) (leaf 0x16e2d4598a3)) (.fork (leaf 0x1be1fc2f85b) (leaf 0x5602c))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1be35c69897)) (.fork (leaf 0x1a625449883) (leaf 0xdfdb836e)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1822fc5e8b1)) (.fork (leaf 0x1f22043c875) (leaf 0xb45612c0))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1c62ac51883) (leaf 0x109e0c264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x161ebc296)) (leaf 0x1722dc54899)) (.fork (leaf 0xe21b43284d) (leaf 0x1b634c2d853))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1c23746c8d1)) (.fork (leaf 0x17627c4e89b) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1d636c668cb)) (.fork (leaf 0x3105209411821441004) (leaf 0xccd92242))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1762b45588b) (leaf 0x11fe38270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x14585a)) (leaf 0x1ea2d452835)) (.fork (leaf 0xe21a433829) (leaf 0x11e22c0780b))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1b634c6589b)) (.fork (leaf 0x117195) (leaf 0x12a824)))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x19a31442845)) (.fork (leaf 0x1021fc3e879) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1e23bc768e9)) (.fork (leaf 0x1ce2a453887) (leaf 0x113e2043e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x15587a)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1021c436869) (leaf 0x1e23b4588ad))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x1e2384688cf)) (.fork (leaf 0x3103204c09011221842008) (leaf 0xd75a7248))) (.fork (.fork (leaf 0x1b21842c819) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x13c848)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(prev h 37 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 47 [45, 63, 111] (by decide)),(filled h 21 (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 96 [95, 94, 88] (by decide))⟩,⟨(up h 60 [58, 64, 124] (by decide)),(prev h 1 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 50 6 (by decide))⟩,(up h 92 [91, 84, 76] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 112 [110, 108, 104] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 8 2 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 98 [102, 66, 34] (by decide))⟩,⟨(up h 64 [63, 62, 60] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 120 [119, 118, 116] (by decide))⟩,⟨(up h 83 [84, 67, 115] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(pinD h 60 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(cycle h [86, 88, 118, 120] (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(up h 104 [103, 112, 120] (by decide))⟩,⟨(low h 68 [67, 66, 72, 76, 100, 4] (by decide)),(inc h 11 2 (by decide))⟩⟩,⟨⟨(up h 44 [48, 12, 108] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x12ce52278)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0xba16c2981b) (leaf 0x1fe3dc6f8bf))) (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1c234464891)) (.fork (leaf 0x19623c4688b) (leaf 0xd8daa352)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1578fe)) (leaf 0x1822f45a8ad)) (.fork (leaf 0x1e220438851) (leaf 0x1f23dc5c8b7))) (.fork (.fork (leaf 0x18220420831) (leaf 0x1f23c4748e7)) (.fork (leaf 0x17e2844f88f) (leaf 0x1015fb260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1468dc)) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0xf21a432829) (leaf 0x19e23c2780f))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1021fc38841) (leaf 0x11e88c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1e23bc68871)) (.fork (leaf 0x34c3985b0ae14e28843026) (leaf 0x115623444)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x13866927e)) (leaf 0x16a2cc51893)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xc3))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f23846c8d7)) (.fork (leaf 0x1a62cc4d893) (leaf 0x12789e)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1822fc50841)) (.fork (leaf 0xfe1f43d86b) (leaf 0x11b806))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1e23b4668ad)) (.fork (leaf 0x16a2b4528a3) (leaf 0x133836))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e05c09807) (leaf 0x14d86a)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xfa1b43284d) (leaf 0x1021fc3886f))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x400708dc1b034050060)) (.fork (leaf 0x1b62744d88b) (leaf 0xf75e73cc)))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x1a23346588d)) (.fork (leaf 0x12e23c44887) (leaf 0x122814))) (.fork (.fork (leaf 0xba15429845) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x1762bc558a3) (leaf 0x12263d272)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(inc h 35 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩⟩,⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 104 [100, 112, 72] (by decide))⟩,⟨(up h 69 [70, 71, 101] (by decide)),(prev h 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 56 [64, 40, 120] (by decide)),(cycle h [91, 92, 123, 124] (by decide))⟩⟩,⟨⟨(up h 32 [24, 64, 96] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 23 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(pinD h 45 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 64 [63, 56, 32] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 120 [119, 104, 56] (by decide))⟩,⟨(low h 83 [81, 87, 91, 67, 115, 19] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 38 7 (by decide))⟩,(up h 89 [90, 81, 73] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(forced h 32 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 108 [107, 112, 124] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(pinD h 14 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 96 [95, 80, 32] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 3, 27] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(cycle h [55, 56, 63, 64] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x13165b4b4)) (leaf 0x1822c456831)) (.fork (leaf 0xba1542681d) (leaf 0x2023e4788c1))) (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ba35469895)) (.fork (leaf 0x19a27446885) (leaf 0xdd5b324a)))) (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1fe3045f8b7)) (.fork (leaf 0xf21dc33837) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1de3b4758e3)) (.fork (leaf 0x1c230450891) (leaf 0x106e0640a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x157ea8290)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xf61ac3182b) (leaf 0xe21b41882d))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1fe3846f85f)) (.fork (leaf 0x14226444819) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x1d232444849)) (.fork (leaf 0x14624c42883) (leaf 0x120810))) (.fork (.fork (leaf 0xa213424811) (leaf 0x1f23d45a875)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0x138840)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x143856)) (leaf 0x17a2e45a895)) (.fork (leaf 0xee1a433863) (leaf 0x5209404805))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1f236464859)) (.fork (leaf 0x16a2744a885) (leaf 0xe7dc8250)))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x1ca334648c5)) (.fork (leaf 0x1021f43d85d) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x15a29442825) (leaf 0x110619268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x151872)) (leaf 0x17e2ec5983b)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1822e450899))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x17a2744d81d) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x19226444885) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1fe3ec758db)) (.fork (leaf 0x17a2c45682d) (leaf 0x128649276)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(prev h 36 7 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩⟩,⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 95 [96, 91, 127] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 80 [72, 96, 112] (by decide)),(prev h 24 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(inc h 47 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(cycle h [22, 24, 54, 56] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 76 [80, 68, 12] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(up h 100 [116, 68, 36] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 8] (by decide)),(up h 122 [124, 90, 58] (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 108 [100, 124, 44] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(cycle h [76, 80, 92, 96] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09402803) (leaf 0x12f65727a)) (leaf 0x1622bc568a9)) (.fork (leaf 0xfa1742d84d) (leaf 0x4007f8fa1ec3b86f07e))) (.fork (.fork (leaf 0x10b12b) (leaf 0x1aa34c49853)) (.fork (leaf 0x15a23445885) (leaf 0xdb5af24a)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x2bb)) (leaf 0x1171bd)) (.fork (leaf 0xfa1d432855) (leaf 0x1e23b4688cd))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x1f23c4748c9)) (.fork (leaf 0x1822844e899) (leaf 0x104e02262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x153ea053e)) (leaf 0x1ee2fc5b837)) (.fork (leaf 0xf21a424829) (leaf 0x14226410819))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1c237c6d85f)) (.fork (leaf 0x1422644b895) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x1ce31c43847)) (.fork (leaf 0x1021e438861) (leaf 0xc4581300))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1e23a4688b1)) (.fork (leaf 0x1d22c4548a5) (leaf 0x13783e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x13e6754e8)) (leaf 0x17a2d4598a5)) (.fork (leaf 0xea1a432863) (leaf 0x7f07e))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f23646a899)) (.fork (leaf 0x13a2644a885) (leaf 0x1288a0)))) (.fork (.fork (.fork (leaf 0x420740c811) (leaf 0x400608bc1702c050040)) (.fork (leaf 0x1f61fc3d83b) (leaf 0xb9d6c2d6))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x1131ed)) (.fork (leaf 0x16a2a452885) (leaf 0x10d613424))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b815) (leaf 0x14f86e)) (leaf 0x1f62f45d8b3)) (.fork (leaf 0x1de1c43786b) (leaf 0x19a31446885))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ca38c51863)) (.fork (leaf 0x17626c4581b) (leaf 0xf95eb3d4)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1da3446684d)) (.fork (leaf 0x13222443885) (leaf 0xd259d338))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x1f23d46c8b9)) (.fork (leaf 0x1622b45582d) (leaf 0x125643274)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 18, 34] (by decide)),(inc h 36 3 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩,⟨⟨(bitC h 20 0 5 (by decide)),(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 70 [69, 66, 86] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(start h 5 (by decide))⟩,(bitC h 29 1 5 (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 24 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(prev h 46 6 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 52 [60, 36, 20] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 111 [112, 109, 47] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(up h 99 [115, 67, 35] (by decide))⟩,⟨(up h 64 [60, 56, 48] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 120 [116, 104, 88] (by decide))⟩,⟨(up h 84 [82, 88, 116] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(prev h 40 5 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(filled h 62 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 8] (by decide)),(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(prev h 2 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 44] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(prev h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(up h 124 [122, 108, 92] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x1346614c0)) (leaf 0x1131b1)) (.fork (leaf 0x1be1fc3085f) (leaf 0x4e01c))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1be35c698c7)) (.fork (leaf 0x1a625c4a893) (leaf 0xdf5b736c)))) (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x118a2f)) (.fork (leaf 0x1f22043c877) (leaf 0xb3d60234))) (.fork (.fork (leaf 0xce12423807) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1c629c51883) (leaf 0x10960b264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x14b866)) (leaf 0x1822e45b899)) (.fork (leaf 0xda1ac2682d) (leaf 0x1aa34c2a853))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1c237c688a1)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x1d633c668cb)) (.fork (leaf 0x18a2944a885) (leaf 0x121812))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x15a2ac5188b) (leaf 0x11f637270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x14968b288)) (leaf 0x1ea2d452895)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1be36c6989b)) (.fork (leaf 0x114195) (leaf 0xeadce252)))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x1ca33462885)) (.fork (leaf 0x1fe1fc3d877) (leaf 0xbe57523a))) (.fork (.fork (leaf 0x10914b) (leaf 0x1131ef)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x11361f43c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x154878)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1021c437831) (leaf 0x1f23a45c8a9))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x1d239c718c7)) (.fork (leaf 0x1ba2744681d) (leaf 0xfddf425e)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c2344678cd)) (.fork (leaf 0x1922a444809) (leaf 0x124818))) (.fork (.fork (leaf 0xc216424819) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x17a2b44682d) (leaf 0x12a64d276)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(prev h 37 6 (by decide))⟩,(bitC h 23 1 3 (by decide))⟩,⟨(up h 47 [48, 63, 111] (by decide)),(filled h 13 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 60 [59, 64, 124] (by decide)),(inc h 1 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 112 [111, 104, 80] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 66 [74, 82, 98] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 85 [86, 81, 69] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(inc h 43 6 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 98 [102, 114, 66] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(inc h 4 1 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(bitC h 54 1 3 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 28 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(pinD h 59 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(cycle h [84, 92, 116, 124] (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 22 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x12de54278)) (leaf 0x17e2bc5588f)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x4007f8f61dc3785f07e))) (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x3a03c0688ce19832048050)) (.fork (leaf 0x15626c4788b) (leaf 0xd9dac356)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x2b3)) (leaf 0x3783f05e8ba1682b04e03c)) (.fork (leaf 0xfa1e43a865) (leaf 0x1a2334648c5))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1035ff260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x14785e)) (leaf 0x17e2dc59837)) (.fork (leaf 0x1d21e438869) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ba3546689d)) (.fork (leaf 0x16e25c49817) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x1ce32463847)) (.fork (leaf 0x1021f438861) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1e23b4748b1)) (.fork (leaf 0x1622a453829) (leaf 0x11762726c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x13ae6e280)) (leaf 0x16e2cc51893)) (.fork (leaf 0x1c61ac33863) (leaf 0x73))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1c23646a8c9)) (.fork (leaf 0x16a2644a893) (leaf 0xe35bf24e)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1822f4588a1)) (.fork (leaf 0xfa1ec3585b) (leaf 0xb8569236))) (.fork (.fork (leaf 0xd216428849) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x16a2b4548a5) (leaf 0x10c611420))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b807) (leaf 0x14e86c)) (leaf 0x1f23045c899)) (.fork (leaf 0x1da1f43682d) (leaf 0x15229444885))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x17627c4d81b) (leaf 0xf85e93d0)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1da3346588d)) (.fork (leaf 0x14e23c43883) (leaf 0xd159b244))) (.fork (.fork (leaf 0xea15429815) (leaf 0x1f23dc748b9)) (.fork (leaf 0x1d62ec5582b) (leaf 0x13a8c4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(inc h 35 7 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 21 [29, 53, 85] (by decide)),(low h 104 [103, 102, 100, 120, 72, 40] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(prev h 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(start h 1 (by decide))⟩,(low h 94 [93, 90, 86, 78, 126, 30] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 52 [56, 60, 116] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(up h 99 [100, 115, 35] (by decide))⟩,⟨(up h 64 [62, 56, 48] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 120 [118, 116, 88] (by decide))⟩,⟨(up h 84 [83, 88, 20] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(inc h 39 5 (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(forced h 56 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 96 [94, 88, 80] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 52] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 26 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [3, 27, 75] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩,⟨(up h 54 [62, 22, 118] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(up h 124 [123, 116, 92] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x13365f4bc)) (leaf 0x1e230458891)) (.fork (leaf 0x1ba1f42e81d) (leaf 0x2023c4708c1))) (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x19a2b44e88d) (leaf 0xde5b524c)))) (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1fe3045f83f)) (.fork (leaf 0x1ee1fc3b837) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1c62cc528a3) (leaf 0x1328b4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x14a864)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xe21b43584d) (leaf 0x19231c24847))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1c237c6e8d9)) (.fork (leaf 0x3605c0a013225844018) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x3a0680c918c31044048)) (.fork (leaf 0x18a25442883) (leaf 0xca58d240))) (.fork (.fork (leaf 0xe218428849) (leaf 0x1161f5)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0x11e635270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x146685286)) (leaf 0x17a2d452835)) (.fork (leaf 0xde19c31827) (leaf 0x9a11406805))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1aa2d44a885) (leaf 0xe8dca252)))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1aa32462885)) (.fork (leaf 0x1021f43685d) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x15229c51827) (leaf 0x13583a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1320840c809) (leaf 0x17aeee2a4)) (leaf 0x1f62ec5983b)) (.fork (leaf 0x10a16f) (leaf 0x1822f45089d))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ea394718a5)) (.fork (leaf 0x13a2544681d) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1de3446788f)) (.fork (leaf 0x15226448889) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x3f43f07d8f21d43685d07a)) (.fork (leaf 0x1da2f4568a5) (leaf 0x12964b276)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(prev h 37 4 (by decide))⟩,(up h 88 [96, 72, 120] (by decide))⟩,⟨(up h 46 [62, 14, 110] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩⟩,⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 13 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 95 [96, 127, 31] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 112 [111, 110, 108] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(up h 66 [65, 74, 98] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(inc h 42 7 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(inc h 16 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(up h 98 [100, 106, 66] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 76] (by decide)),(inc h 57 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(cycle h [78, 80, 94, 96] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(low h 125 [126, 121, 117, 109, 93, 61] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1306594b0)) (leaf 0x1822c4568a9)) (.fork (leaf 0xfa1842e84d) (leaf 0x2023fc788e1))) (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x19a2b44688b) (leaf 0xdc5b124a)))) (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1fe3045f8bb)) (.fork (leaf 0x2e83d03c0750e41902a034) (leaf 0x2023fc7c8f7))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f23a4648a9)) (.fork (leaf 0x1822844e821) (leaf 0x105e04406))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x1488e0)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xf61bc35863) (leaf 0x620b414825))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1c237c6b85f)) (.fork (leaf 0x1b22644a889) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1d2344648c5)) (.fork (leaf 0x10e21441803) (leaf 0xc6d8630a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x1622a444829) (leaf 0x11ae2e26e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x1428d4)) (leaf 0x1ea2d4598a5)) (.fork (leaf 0xea19431845) (leaf 0x790da1ac35061092))) (.fork (.fork (leaf 0x1621c418829) (leaf 0x1f23846c899)) (.fork (leaf 0x16a2644a885) (leaf 0xe65c5250)))) (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x400608be1782e058040)) (.fork (leaf 0x10a17b) (leaf 0xbad6e238))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x16a2b452885) (leaf 0x10e615428))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1320840c817) (leaf 0x1706d95b0)) (leaf 0x1f62f45d89b)) (.fork (leaf 0x1de1c437867) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1da3a4728e3)) (.fork (leaf 0x13a26c4a88d) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0xd20c414827) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x13224444885) (leaf 0x123896))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x1da2f4568ab) (leaf 0x126e4648a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(prev h 36 5 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 46 [48, 38, 62] (by decide)),(up h 128 [127, 120, 112] (by decide))⟩⟩,⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 95 [96, 93, 127] (by decide))⟩,⟨(low h 58 [57, 60, 50, 42, 26, 122] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(pinD h 47 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(cycle h [18, 20, 22, 24] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 111 [112, 107, 47] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 100 [98, 104, 116] (by decide))⟩,⟨(up h 65 [66, 67, 1] (by decide)),(prev h 6 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 84 [88, 68, 20] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨(up h 24 [20, 56, 88] (by decide)),(up h 108 [112, 124, 76] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(inc h 3 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 76] (by decide)),(prev h 54 7 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 52] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 68 [66, 72, 76] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x13f8ce)) (leaf 0x16e2d459833)) (.fork (leaf 0x10aa13) (leaf 0x5b036))) (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ae34c63897)) (.fork (leaf 0x1a626c4b893) (leaf 0xe05b9370)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1822fc5e841)) (.fork (leaf 0x1f21e43a859) (leaf 0xb55632c4))) (.fork (.fork (leaf 0x28c3183305609c11c21006) (leaf 0x1e23b4758ad)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0x10a60d264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x14c868)) (leaf 0x1f22e45b899)) (.fork (leaf 0xfa1c43684d) (leaf 0x1ca38c32863))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1c23746c861)) (.fork (leaf 0x13a26c4988b) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1b63346584b)) (.fork (leaf 0x3105208c11021441004) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x1f23dc5b877)) (.fork (leaf 0x1762b45582b) (leaf 0x139842)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x14c69128a)) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0xd219c24829) (leaf 0xda1341680d))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x16e2644b893) (leaf 0xec5d1254)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ca31442845)) (.fork (leaf 0x1021fc3e861) (leaf 0xc057923a))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1e23bc76871)) (.fork (leaf 0x1ce2a453827) (leaf 0x114621440))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x1857032aa)) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1021c434851) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x1de39c718a7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1e2344668c9)) (.fork (leaf 0x115189) (leaf 0xd7da834e))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x1fe3ec778df)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x12be50278)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨(conC h 4 (by decide)),(filled h 26 (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 96 [95, 94, 32] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(prev h 1 4 (by decide))⟩⟩,⟨⟨(low h 35 [33, 39, 43, 51, 3, 99] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 54 [56, 62, 38] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 112 [110, 108, 48] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 101 [102, 109, 37] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 44 5 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 52 [51, 36, 20] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 17 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 98 [114, 66, 34] (by decide))⟩,⟨(up h 64 [63, 62, 48] (by decide)),(inc h 4 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 120 [119, 118, 56] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(inc h 60 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(bitC h 3 1 4 (by decide)),(prev h 11 3 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(up h 127 [125, 119, 111] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x12c6514a0)) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0xf61742d853) (leaf 0x1fe3dc778bf))) (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1e2384688c9)) (.fork (leaf 0x15623c4688b) (leaf 0xd8daa248)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x15787e)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1021c428831) (leaf 0x1822fc5c8b7))) (.fork (.fork (leaf 0x18210418821) (leaf 0x1ce38c638a7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1308b0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x14685c)) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0xf21a432849) (leaf 0x15e23c1780f))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1ae2644b887) (leaf 0xed5d3254)))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x1151c5)) (.fork (leaf 0x1021fc38861) (leaf 0x11e80c))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1e23bc74871)) (.fork (leaf 0x1ce2dc53827) (leaf 0x11562326a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x137e6827e)) (leaf 0x1762d459833)) (.fork (leaf 0x1c220430821) (leaf 0x43))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1a626c49883) (leaf 0x12781e)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1822fc588a1)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xb6d662ca))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1e23b4728ad)) (.fork (leaf 0x15229451885) (leaf 0x10ae0e41a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x165ec4298)) (leaf 0x1f23045c8b5)) (.fork (leaf 0xe21b42682d) (leaf 0x1021f43886d))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1c236450861)) (.fork (leaf 0x1762744d88b) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x19a32c4584b)) (.fork (leaf 0x11e22443883) (leaf 0xcf597242))) (.fork (.fork (leaf 0xb215429845) (leaf 0x112a23)) (.fork (leaf 0x1d62b45582b) (leaf 0x121e3c272)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(prev h 35 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(up h 127 [123, 119, 95] (by decide))⟩⟩,⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 104 [100, 112, 120] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(inc h 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(cycle h [91, 92, 95, 96] (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(pinD h 45 0 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 64 [63, 56, 48] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 120 [119, 116, 56] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 38 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 48 [64, 16, 112] (by decide)),(forced h 32 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 96 [95, 88, 80] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 1 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(inc h 51 7 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(cycle h [54, 56, 62, 64] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 112 [108, 80, 48] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(up h 101 [102, 69, 37] (by decide))⟩,⟨(up h 67 [68, 65, 71] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x13165b27a)) (leaf 0x1e2304588ad)) (.fork (leaf 0xfa1742a84d) (leaf 0x2023e4788e1))) (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x15a27446885) (leaf 0xdcdb2362)))) (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1ee1fc3c877) (leaf 0xb0559232))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x1161e9)) (.fork (leaf 0x1822844c821) (leaf 0x106e06262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1576a754c)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xf61ac3184b) (leaf 0x15a2ac1682b))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1fe3846f89f)) (.fork (leaf 0x1b22844c889) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x1d234464849)) (.fork (leaf 0x11621441803) (leaf 0xc8589310))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0x11c63126e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x142e7e284)) (leaf 0x1ea2d459835)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x10a20c02803))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1f236464899)) (.fork (leaf 0x1aa2d44c895) (leaf 0xe75c738c)))) (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x1aa334648c5)) (.fork (leaf 0x1021f43d86d) (leaf 0xbbd70238))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1fe3c47786f)) (.fork (leaf 0x1ca2b452885) (leaf 0x10fe18268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1321640c817) (leaf 0x173ee05be)) (leaf 0x17e2ec5989b)) (.fork (leaf 0x1de1c43782f) (leaf 0x1722dc4c897))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x1d2394718a5)) (.fork (leaf 0x1ba2744d88d) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x1521a414827) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x15226444885) (leaf 0xd45a1340))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x1622b45282d) (leaf 0x127e48276)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(inc h 36 7 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(up h 128 [124, 120, 112] (by decide))⟩⟩,⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(prev h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(inc h 0 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(bitC h 51 1 4 (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(prev h 47 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 111 [112, 127, 79] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(up h 100 [104, 116, 36] (by decide))⟩,⟨(up h 65 [66, 69, 1] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 41 7 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 108 [100, 124, 76] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 3 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 44, 76] (by decide)),(prev h 55 7 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 55 [56, 23, 119] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 52, 84] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(prev h 10 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 34 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x107103) (leaf 0x13d8ca)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0xc21742d81d) (leaf 0x4007f8fa1ec3b85f07e))) (.fork (.fork (leaf 0x10712b) (leaf 0x1b635469853)) (.fork (leaf 0x13a23445885) (leaf 0xdadae24a)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x2b9)) (leaf 0x1141bd)) (.fork (leaf 0xf21d432835) (leaf 0x1c2374688cd))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1c23045089f) (leaf 0x1318b2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x153ea028e)) (leaf 0x1ee2fc5b897)) (.fork (leaf 0x1d21c434829) (leaf 0xc216410819))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1fe3846f8db)) (.fork (leaf 0x1ae2dc4b817) (leaf 0xf05d93b0)))) (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0x1ae31c43847)) (.fork (leaf 0x1021f430841) (leaf 0xc458123c))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x1e23b458871)) (.fork (leaf 0x1622a452889) (leaf 0x118e2a26c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x13be704de)) (leaf 0x10d1b3)) (.fork (leaf 0xda1a432863) (leaf 0x7e07c))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f23646a8c9)) (.fork (leaf 0x16a25449885) (leaf 0x128820)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x202304588a1)) (.fork (leaf 0x1f61f43d83b) (leaf 0xb956b2d4))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x1121ed)) (.fork (leaf 0x15a2a452825) (leaf 0x10d613266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x16ced229c)) (leaf 0x17a2ec5989b)) (.fork (leaf 0xe21bc3582f) (leaf 0x15a29446885))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1d639471863)) (.fork (leaf 0x1b62ec4d88b) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0x1da3446688d)) (.fork (leaf 0x18e29c47887) (leaf 0xd259d244))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x1f23d474879)) (.fork (leaf 0x1da2c4568ab) (leaf 0x124e42482)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(bitC h 0 0 3 (by decide)),(pinD h 36 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩,⟨⟨(bitC h 20 0 3 (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(inc h 12 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(start h 4 (by decide))⟩,(bitC h 29 1 3 (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 80 [79, 96, 112] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 46 6 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 52 [56, 20, 116] (by decide)),(cycle h [12, 16, 44, 48] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(up h 99 [107, 67, 35] (by decide))⟩,⟨(up h 64 [62, 48, 32] (by decide)),(inc h 5 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(up h 120 [118, 88, 56] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(prev h 39 7 (by decide))⟩,(bitC h 24 1 0 (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(filled h 61 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 61 [62, 29, 125] (by decide)),(prev h 2 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 53 7 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 67 [71, 83, 99] (by decide)),(inc h 9 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(prev h 33 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x13466127c)) (leaf 0x1101b1)) (.fork (leaf 0x1be1842f857) (leaf 0x4c018))) (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1b235c69897)) (.fork (leaf 0x340580a012223044010) (leaf 0xdf5b724c)))) (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1fe2fc5b83f)) (.fork (leaf 0x108177) (leaf 0x11a884))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1c62cc538a3) (leaf 0x108e0a412))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x15eeb6294)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xfa1b43582d) (leaf 0x1021c430851))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1c237c6c8a1)) (.fork (leaf 0x2e05009912c25044018) (leaf 0xf4de23c2)))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x1b633c668cb)) (.fork (leaf 0x18a25444885) (leaf 0xcbd90240))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x1762b4558a3) (leaf 0x11ee3646a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0x148e8a288)) (leaf 0x1ea2f45a835)) (.fork (leaf 0xce18c23827) (leaf 0xb21240c809))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x111195) (leaf 0xea5cd252)))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1aa33462885)) (.fork (leaf 0x1021fc2f83f) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2943283505a09c12c2100a) (leaf 0x3dc3c0778ea1cc3385706e)) (.fork (leaf 0x16e2a453887) (leaf 0x11361f26a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x17e6f52a6)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1021c437851) (leaf 0x1822e4588a9))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x17a2744681d) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1de37c6788f)) (.fork (leaf 0x19226444809) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xf21842c849) (leaf 0x1141fb)) (.fork (leaf 0x1da2f45688d) (leaf 0x129e4c496)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(inc h 37 6 (by decide))⟩,(bitC h 23 1 1 (by decide))⟩,⟨(up h 47 [48, 43, 111] (by decide)),(filled h 11 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 95 [91, 127, 31] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(pinD h 1 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(prev h 25 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(inc h 49 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(cycle h [40, 48, 56, 64] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 112 [111, 108, 80] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(prev h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 66 [68, 74, 98] (by decide)),(inc h 7 7 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 31 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(inc h 43 5 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 98 [102, 106, 66] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 37 [39, 33, 45, 53, 5, 101] (by decide)),(low h 119 [120, 117, 115, 103, 87, 55] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(inc h 58 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(cycle h [84, 88, 92, 96] (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(prev h 34 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x12d6534a4)) (leaf 0x15e2ac5388f)) (.fork (leaf 0xf616c2981b) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x1e238468851)) (.fork (leaf 0x19623c45883) (leaf 0xd9dac248)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d80b) (leaf 0x18ff182b0)) (leaf 0x17a2d45689d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x2023fc608bf))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f23c4748e5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x102dfe260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x150e9a28c)) (leaf 0x1ee2fc5b8b3)) (.fork (leaf 0xf21c434829) (leaf 0x1322540c815))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1c23744e85d)) (.fork (leaf 0x16e25c49887) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ae32463847)) (.fork (leaf 0x1021f43c841) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1e23b4748d1)) (.fork (leaf 0x1d22c4548a7) (leaf 0x116e2626c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x13a66d280)) (leaf 0x1762dc59833)) (.fork (leaf 0x1c619431823) (leaf 0x70060))) (.fork (.fork (leaf 0x620b414811) (leaf 0x1f23646b899)) (.fork (leaf 0x13225449885) (leaf 0xe2dbe24e)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1822f45c841)) (.fork (leaf 0x1f61fc3e87b) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x19212422809) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x16a29451885) (leaf 0x10c611266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x1696cb29a)) (leaf 0x1f23045c8a9)) (.fork (leaf 0xfa1b42682d) (leaf 0x13225444885))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x400708de1b836050060)) (.fork (leaf 0x1b62744d81b) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0x1ba3346588d)) (.fork (leaf 0x12e23c43883) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1f23dc748d9)) (.fork (leaf 0x1762ac4582b) (leaf 0x13a844)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(prev h 35 6 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 21 [29, 5, 85] (by decide)),(up h 104 [112, 120, 40] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 77] (by decide)),(inc h 63 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(inc h 45 7 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩,⟨(up h 52 [56, 60, 20] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 110 [112, 78, 46] (by decide))⟩,⟨(up h 75 [73, 67, 91] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 99 [100, 107, 35] (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 120 [118, 116, 104] (by decide))⟩,⟨(up h 84 [83, 88, 116] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(inc h 39 4 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨(up h 49 [50, 17, 113] (by decide)),(filled h 47 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 8] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 96 [94, 92, 32] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 36 [34, 4, 100] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(inc h 52 7 (by decide))⟩,(up h 92 [96, 84, 124] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(cycle h [66, 68, 74, 76] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(up h 124 [123, 116, 108] (by decide))⟩,⟨(up h 85 [93, 69, 21] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x13365f27c)) (leaf 0x1822c454831)) (.fork (leaf 0x1ba1f42e84d) (leaf 0x2023e460881))) (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ea35469895)) (.fork (leaf 0x15a2344280d) (leaf 0x12689c)))) (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1fe3045f89f)) (.fork (leaf 0xfe1dc2b837) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1c62ac528a3) (leaf 0x132834))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x15b6af55c)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xfa1c43686b) (leaf 0xa213424845))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x116a2b)) (.fork (leaf 0x3605c0a013225044018) (leaf 0xf3de03be)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0x12a22442883) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1141f5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x11de34466)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x145e84286)) (leaf 0x1ea2f45a8a5)) (.fork (leaf 0xde19c31847) (leaf 0x5a09406805))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1ba36c698cb)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1298a2)))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x1ca354648c5)) (.fork (leaf 0x1021f43a85d) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1fe3bc738af)) (.fork (leaf 0x15229c51887) (leaf 0x111e1c268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1528f4)) (leaf 0x1762cc4d83b)) (.fork (leaf 0x108a0f) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ea394718c5)) (.fork (leaf 0x1422744681d) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0x1a233c6388f)) (.fork (leaf 0x15222442809) (leaf 0xd55a3344))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x1da2c45682d) (leaf 0x128e4a492)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(inc h 37 4 (by decide))⟩,(up h 88 [84, 96, 24] (by decide))⟩,⟨(up h 46 [38, 62, 110] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩⟩,⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(pinD h 13 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 95 [96, 79, 127] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(prev h 48 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 54 [53, 56, 62] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(prev h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(up h 66 [65, 68, 74] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 31 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(inc h 42 6 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 83 [84, 81, 67] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(conC h 3 (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 34 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x13065927a)) (leaf 0x1e2304588af)) (.fork (leaf 0xc21742a81d) (leaf 0x2023fc7c8c1))) (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1b634c49853)) (.fork (leaf 0x19a2744688b) (leaf 0xdbdb035e)))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x63e)) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1ea1f43a835) (leaf 0x2023e4788e9))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x1e23a4648a9)) (.fork (leaf 0x1c23045089d) (leaf 0x105e04262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x148860)) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xda1ac3182b) (leaf 0x1c628c31823))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1422644a819) (leaf 0xf15db3b4)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1d2344648c7)) (.fork (leaf 0x14621c42883) (leaf 0xc6585308))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1e234458871)) (.fork (leaf 0x1d22c454889) (leaf 0x11a62d26e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x142854)) (leaf 0x17a2d459835)) (.fork (leaf 0xda19431825) (leaf 0x3905a0ac15021012))) (.fork (.fork (leaf 0xe20c414811) (leaf 0x1c236464859)) (.fork (leaf 0x13a2644a815) (leaf 0xe5dc4386)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x400608be1782e050040)) (.fork (leaf 0x10817b) (leaf 0x11c888))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x1ca2a452885) (leaf 0x10e615266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c817) (leaf 0x1706d929e)) (leaf 0x1f62f45d8ab)) (.fork (leaf 0xe21bc3382f) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1d638c51863)) (.fork (leaf 0x1422744d88d) (leaf 0xfa5ed25c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1da3344684d)) (.fork (leaf 0x15226444887) (leaf 0x123816))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17a2b45588d) (leaf 0x126e46274)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(inc h 36 5 (by decide))⟩,(up h 88 [87, 96, 120] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩⟩,⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(finish h)⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 58 [62, 26, 122] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 76 [74, 80, 12] (by decide)),(prev h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 100 [99, 104, 116] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(prev h 6 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 120 [104, 88, 56] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨(up h 24 [20, 8, 56] (by decide)),(up h 108 [112, 100, 44] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(prev h 15 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(pinD h 3 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 44] (by decide)),(inc h 54 7 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 21 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x13f84e)) (leaf 0x16e2d459893)) (.fork (leaf 0x1be1fc2f857) (leaf 0x5a034))) (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1ee35c698c7)) (.fork (leaf 0x1a62cc4a893) (leaf 0xe05b924c)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1822fc5e8a1)) (.fork (leaf 0x1f21e43a869) (leaf 0xb4d622c2))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1c62cc51883) (leaf 0x109e0c416))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x1626bd296)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xe21b43282d) (leaf 0x1021f43085d))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1c23746c8a1)) (.fork (leaf 0x1b627c4e89b) (leaf 0xf5de43c6)))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x1b63346588b)) (.fork (leaf 0x3105209411021441004) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1d62ec568ab) (leaf 0x11fe3846e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x420440780d) (leaf 0x1458da)) (leaf 0x1ea2d44a835)) (.fork (leaf 0xf21a433829) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1f636c6989b)) (.fork (leaf 0x13225c49887) (leaf 0x12a8a4)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1aa31442845)) (.fork (leaf 0x1021fc3e871) (leaf 0xbfd7823a))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x1e23bc768b1)) (.fork (leaf 0x15229c43827) (leaf 0x11462126a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x1558fa)) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1021c436851) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1de39c718c7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1c2344668c9)) (.fork (leaf 0x113189) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xf216424819) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x13c8c8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 47 [43, 63, 111] (by decide)),(filled h 25 (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 96 [95, 94, 80] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(prev h 1 3 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(inc h 50 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(cycle h [46, 48, 62, 64] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 112 [110, 108, 80] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 31 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 16] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 98 [106, 66, 34] (by decide))⟩,⟨(up h 64 [63, 62, 56] (by decide)),(inc h 4 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(up h 120 [119, 118, 88] (by decide))⟩,⟨(up h 83 [84, 67, 19] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(bitC h 3 1 3 (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x12ce524a2)) (leaf 0x1622bc5388f)) (.fork (leaf 0xbe16c2981b) (leaf 0x1fe3bc6f8bf))) (.fork (.fork (leaf 0x1560ec15823) (leaf 0x1c234464851)) (.fork (leaf 0x13623c45883) (leaf 0xd95ab248)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x18c7112ae)) (leaf 0x1822f45a89d)) (.fork (leaf 0x1e220438831) (leaf 0x2023e4608b9))) (.fork (.fork (leaf 0x18220420821) (leaf 0x1f23a4738c9)) (.fork (leaf 0x13e26c4b88f) (leaf 0x101dfc260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x14fe9828c)) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0xd219424829) (leaf 0x1a624c29813))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1c23746a89d)) (.fork (leaf 0x16e2644b817) (leaf 0xee5d5254)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x19e32463847)) (.fork (leaf 0x1021f43c871) (leaf 0xc1d7c23c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1e23bc58871)) (.fork (leaf 0x1131a7) (leaf 0x13683c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x140850)) (leaf 0x1762dc598a3)) (.fork (leaf 0x1c619c32863) (leaf 0x64048))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1c23646b899)) (.fork (leaf 0x1a62cc49883) (leaf 0xe1dbc24e)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1822f45c8b1)) (.fork (leaf 0xfe1f43d85b) (leaf 0x11b886))) (.fork (.fork (leaf 0xd216424845) (leaf 0x1e23b45686d)) (.fork (leaf 0x15a29451885) (leaf 0x1338b6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x14d8ea)) (leaf 0x1f22e45a899)) (.fork (leaf 0xfa1b43282d) (leaf 0x1021f43c875))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x400708de1b034050060)) (.fork (leaf 0x1b62ec4e89b) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1da334658c5)) (.fork (leaf 0x14e23c44887) (leaf 0x122894))) (.fork (.fork (leaf 0xba15429815) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x1762ac5188b) (leaf 0x122e3e272)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(prev h 35 5 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(up h 127 [119, 111, 95] (by decide))⟩⟩,⟨⟨(up h 21 [17, 29, 85] (by decide)),(up h 104 [100, 112, 40] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 62 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 56 [64, 24, 120] (by decide)),(cycle h [92, 96, 124, 128] (by decide))⟩⟩,⟨⟨(up h 32 [16, 64, 96] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(inc h 45 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 52 [50, 36, 20] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 99 [100, 103, 35] (by decide))⟩,⟨(up h 64 [62, 60, 56] (by decide)),(inc h 5 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 120 [119, 88, 56] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(filled h 35 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 14 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 96 [94, 92, 88] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(pinD h 2 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 52] (by decide)),(up h 118 [120, 86, 54] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(pinD h 52 1 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(up h 85 [81, 93, 69] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x13e84c)) (leaf 0x1822c454891)) (.fork (leaf 0xfa1742a81d) (leaf 0x2023e478881))) (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1ea354698c5)) (.fork (leaf 0x13a2344280d) (leaf 0xdd5b3364)))) (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1822fc5b83f)) (.fork (leaf 0xf21dc2b837) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x10c145) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1c230450821) (leaf 0x107607262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x157ea854e)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xd618c2582b) (leaf 0x1021c420831))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x1b22844c819) (leaf 0xf35df258)))) (.fork (.fork (.fork (leaf 0x2482903203405809411004) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0x12621441803) (leaf 0x120890))) (.fork (.fork (leaf 0xe21842884d) (leaf 0x3e83f07a8f21c83505a074)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0x11d633270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1438d6)) (leaf 0x1ea2e45a835)) (.fork (leaf 0xd219c31827) (leaf 0x9211404805))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1b23244c859)) (.fork (leaf 0x1aa2744a885) (leaf 0xe7dc838e)))) (.fork (.fork (.fork (leaf 0x240280300400420780e010) (leaf 0x19a32462885)) (.fork (leaf 0xfa1ec3a86d) (leaf 0xbc571238))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1ca2d452885) (leaf 0x110e1a268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1320640a809) (leaf 0x1776e72a2)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xfe1bc3384f) (leaf 0x1c236450899))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x1da394718c5)) (.fork (leaf 0x1ba2744d81d) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x13222442809) (leaf 0xd4da2342))) (.fork (.fork (leaf 0xb215c24819) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1da2c45688d) (leaf 0x128649490)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 88 [84, 96, 72] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩⟩,⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(prev h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 95 [96, 91, 31] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 80 [96, 112, 16] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(prev h 47 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(cycle h [24, 32, 56, 64] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(inc h 19 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 22, 26, 2, 50, 82] (by decide)),(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(low h 122 [121, 126, 114, 106, 90, 58] (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(inc h 31 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 108 [100, 76, 44] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 14, 8, 32, 48, 80] (by decide)),(up h 98 [100, 102, 66] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(inc h 3 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 76] (by decide)),(inc h 56 7 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(prev h 34 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x12fe5827a)) (leaf 0x1822c4578ad)) (.fork (leaf 0xba16c2681d) (leaf 0x2023fc7c8f1))) (.fork (.fork (leaf 0x620b415825) (leaf 0x1b635c69853)) (.fork (leaf 0x19a23445885) (leaf 0xdb5af35c)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x2bd)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xfa1d432835) (leaf 0x1c237c6e8db))) (.fork (.fork (leaf 0x18a15424845) (leaf 0x1f23c4748a9)) (.fork (leaf 0x1c22844e899) (leaf 0x105603262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1546a128e)) (leaf 0x1ee2dc53897)) (.fork (leaf 0xde1b435863) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x13225c4a889) (leaf 0xf0dda3b2)))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0x38c3986b0ce19031c61086)) (.fork (leaf 0x1021c430841) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1e23a468871)) (.fork (leaf 0x1622a452829) (leaf 0x1378be)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x13ee764ea)) (leaf 0x17a2d459895)) (.fork (leaf 0xd219431845) (leaf 0x2702e03c04005006))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1f23846c8c9)) (.fork (leaf 0x16a2744c895) (leaf 0xe55c3250)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x400608be1702c050040)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0xba56d2d8))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x1161ed)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x10de14266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1320640b815) (leaf 0x14f8ee)) (leaf 0x17a2ec5983b)) (.fork (leaf 0xfe1c437867) (leaf 0x16a2944a885))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1d639c71863)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0x1da3346284d)) (.fork (leaf 0x15222443885) (leaf 0xd2d9e244))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x17a2b4558a5) (leaf 0x125e44274)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(inc h 36 4 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩⟩,⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 70 [69, 66, 102] (by decide)),(prev h 12 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(start h 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 98] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(inc h 46 7 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(low h 99 [100, 97, 103, 107, 115, 67] (by decide))⟩,⟨(up h 64 [56, 48, 32] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 120 [116, 104, 56] (by decide))⟩,⟨(up h 84 [82, 88, 20] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(prev h 40 6 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 108 [112, 100, 124] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 15 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(prev h 2 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 76] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 68 [67, 66, 84] (by decide)),(inc h 9 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x134e6227c)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xfe17c2d84f) (leaf 0x54028))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x1a626c4a893) (leaf 0xdfdb824c)))) (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1822fc5e8b9)) (.fork (leaf 0x1f21e43b859) (leaf 0xb4561234))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x1d638c658ab)) (.fork (leaf 0x1c62cc558a3) (leaf 0x10960b414))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x14b8e6)) (leaf 0x1f23045c8b7)) (.fork (leaf 0xfa1c436865) (leaf 0x1ae34c2b853))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1c237c50861)) (.fork (leaf 0x13e2744d893) (leaf 0xf55e33c4)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x19e3346584b)) (.fork (leaf 0x3105209411822042804) (leaf 0x121892))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1fe3e47b877)) (.fork (leaf 0x15a2ac5182b) (leaf 0x11f63746c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x149e8c288)) (leaf 0x16a2944a835)) (.fork (leaf 0xe21a433849) (leaf 0xd212414809))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1f636c698cb)) (.fork (leaf 0x115195) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ca33462845)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xbed7623a))) (.fork (.fork (leaf 0x10c14b) (leaf 0x114a27)) (.fork (leaf 0x16e2a453827) (leaf 0x113e2026a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x181efc2a8)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1e22043886f) (leaf 0x1822f4588ad))) (.fork (.fork (leaf 0x10413f) (leaf 0x1d239c718a7)) (.fork (leaf 0x1ba2f44e81d) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1c2344678c9)) (.fork (leaf 0x3103205409812022443008) (leaf 0x124898))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0x1fe3ec7b8ef)) (.fork (leaf 0x1da2f45682d) (leaf 0x12a64d498)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(inc h 37 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(filled h 19 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 96 [95, 94, 92] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩,⟨(up h 54 [56, 50, 62] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 112 [111, 80, 48] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(prev h 31 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(inc h 43 7 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 4 2 (by decide))⟩⟩,⟨⟨(bitC h 36 0 5 (by decide)),(conC h 9 (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 59 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 56 [55, 64, 120] (by decide)),(cycle h [86, 88, 94, 96] (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 68 [67, 72, 76, 84, 100, 4] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(up h 127 [125, 123, 119] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(prev h 34 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x12de544a6)) (leaf 0x1de2bc5588f)) (.fork (leaf 0xc21742d84d) (leaf 0x4007f8fa1dc3785f07e))) (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1131d1)) (.fork (leaf 0x1962ac4788b) (leaf 0x12581a)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x2b5)) (leaf 0x10e1bd)) (.fork (leaf 0xfa1e43a835) (leaf 0x1c2364688c9))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x1e23a4728a9)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x103e00260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1478de)) (leaf 0x1ee2dc59837)) (.fork (leaf 0xe21a424829) (leaf 0x13225c0c817))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ba3344e85d)) (.fork (leaf 0x16e27c4b817) (leaf 0xefdd8256)))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x19231c43847)) (.fork (leaf 0x1021f438841) (leaf 0xc3d8023c))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1e23b474871)) (.fork (leaf 0x1d22a453889) (leaf 0x117e2826c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0x13b66f280)) (leaf 0x1762cc51893)) (.fork (leaf 0x1c619c31823) (leaf 0xf3))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f23846c8d5)) (.fork (leaf 0x13a25449885) (leaf 0xe3dc024e)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1822f458841)) (.fork (leaf 0xfa1ec3583b) (leaf 0xb85692d0))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x3d83f0780ed1d43906606c)) (.fork (leaf 0x15a2a452885) (leaf 0x10ce12266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x14e8ec)) (leaf 0x1f22e454899)) (.fork (leaf 0xfe1c43786b) (leaf 0x19231444885))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x400708de1b836068060)) (.fork (leaf 0x17626c4988b) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1da344668c5)) (.fork (leaf 0x18e23c43883) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1f23dc6c8b9)) (.fork (leaf 0x1622b4558a5) (leaf 0x124641274)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(prev h 35 7 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(bitC h 39 1 3 (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(pinD h 12 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(start h 2 (by decide))⟩,(bitC h 29 1 0 (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩,⟨(up h 52 [56, 36, 20] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 18 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(up h 99 [100, 67, 35] (by decide))⟩,⟨(up h 64 [62, 56, 32] (by decide)),(inc h 5 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 120 [118, 116, 56] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(inc h 39 6 (by decide))⟩,(up h 89 [93, 81, 73] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(forced h 56 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 108 [106, 112, 124] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 96 [94, 88, 32] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 2 3 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(low h 118 [117, 120, 114, 126, 102, 54] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 92 [84, 76, 124] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(up h 77 [73, 69, 93] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 124 [123, 108, 92] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(inc h 33 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9204404805) (leaf 0x133e6027c)) (leaf 0x1e230458831)) (.fork (leaf 0xc217c2d84f) (leaf 0x20238460881))) (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1be3646b8d3)) (.fork (leaf 0x15a2744680d) (leaf 0xdedb624c)))) (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xee19c2b837) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1c629451883) (leaf 0x108609264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x14a8e4)) (leaf 0x1722dc5a899)) (.fork (leaf 0xe21b43582d) (leaf 0xe21a428849))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1c237c6e8a1)) (.fork (leaf 0x3605c09912c25044018) (leaf 0xf45e13c0)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x360680c918c31044048)) (.fork (leaf 0x12a23444885) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xe214424811) (leaf 0x1181f5)) (.fork (leaf 0x3a05c0b015229852088) (leaf 0x11e635468)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x144858)) (leaf 0x1ea2f45a895)) (.fork (leaf 0xee19c31847) (leaf 0x6a0940a805))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ba36c6989b)) (.fork (leaf 0x3283505a09c13025442014) (leaf 0xe95cb252)))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1ca32462885)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1fe3bc6786f)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1358ba))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13216410819) (leaf 0x153876)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1021c43786d) (leaf 0x1622b4548a5))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x17a2744a81d) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x1be33c6588f)) (.fork (leaf 0x1922a44c889) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xb215424819) (leaf 0x10ea1b)) (.fork (leaf 0x15a2944682d) (leaf 0x12964b494)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 36] (by decide)),(inc h 37 5 (by decide))⟩,(up h 88 [96, 120, 24] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩⟩,⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 13 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 25 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 112 [111, 110, 80] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(prev h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(up h 66 [68, 70, 74] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 8] (by decide)),(bitC h 57 1 5 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 116] (by decide)),(prev h 31 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(cycle h [2, 10, 18, 26] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(low h 74 [76, 78, 66, 90, 106, 10] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(up h 98 [100, 114, 66] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 119 [127, 103, 55] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 44, 76] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 34 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x130e5a27a)) (leaf 0x1622b454831)) (.fork (leaf 0xc21742681d) (leaf 0x2023fc788c1))) (.fork (.fork (leaf 0xda0b415825) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x19a24446885) (leaf 0xdc5b1360)))) (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1822fc5d83f)) (.fork (leaf 0x10c175) (leaf 0x119802))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x1f23a464869)) (.fork (leaf 0x1c22844c891) (leaf 0x106605262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x156ea6290)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xde1ac3184b) (leaf 0x15229c14827))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1fe3846f8cf)) (.fork (leaf 0x13225444819) (leaf 0xf1ddc3b6)))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x1d232462849)) (.fork (leaf 0x12622c42883) (leaf 0xc758730c))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1d22c454829) (leaf 0x11b62f26e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x141e7c284)) (leaf 0x1ea2d459895)) (.fork (leaf 0xea19431825) (leaf 0x3906a0cc19021022))) (.fork (.fork (leaf 0x1621c420831) (leaf 0x1f23846c859)) (.fork (leaf 0x1aa2644a885) (leaf 0xe6dc6250)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x10c17b) (leaf 0xbb56f238))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x134838))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1508f0)) (leaf 0x1f62f45d83b)) (.fork (leaf 0x1de1fc3886f) (leaf 0x1722d44c895))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x1ba2744d895) (leaf 0xfadee3da)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x15224444885) (leaf 0xd3da0246))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x1622b45288d) (leaf 0x13b846)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(inc h 36 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩⟩,⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 70 [72, 66, 102] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 95 [96, 93, 31] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(pinD h 0 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(up h 116 [124, 100, 52] (by decide))⟩,⟨(up h 80 [76, 72, 112] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 47 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 111 [112, 103, 127] (by decide))⟩,⟨(up h 76 [74, 68, 12] (by decide)),(prev h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(up h 100 [98, 116, 36] (by decide))⟩,⟨(up h 65 [66, 69, 73] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 84 [88, 116, 20] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 41 5 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨(up h 24 [32, 56, 88] (by decide)),(up h 108 [112, 124, 44] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(inc h 3 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(up h 119 [120, 127, 103] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 68 [66, 72, 84] (by decide)),(inc h 10 2 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x136e6627e)) (leaf 0x1762d4598a3)) (.fork (leaf 0x1021842c821) (leaf 0x5d03a))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ee35c69897)) (.fork (leaf 0x1a625c49883) (leaf 0xe0dba24c)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1822fc5c8b1)) (.fork (leaf 0x1f22043c869) (leaf 0xb5d642c6))) (.fork (.fork (leaf 0x107147) (leaf 0x1da3ac668ad)) (.fork (leaf 0x15a2a4528a3) (leaf 0x10a60d418))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x14c8e8)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xfa1c43682d) (leaf 0x1ce38c33863))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1c2374688a1)) (.fork (leaf 0x1762744d893) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1d63346588b)) (.fork (leaf 0x3104a08c11021441004) (leaf 0xce595242))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1d62b45588b) (leaf 0x120e3a272)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20840880f) (leaf 0x14ce9228a)) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0xe21a432849) (leaf 0x12223c0880f))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1c23746d8cd)) (.fork (leaf 0x13225c49817) (leaf 0xecdd2254)))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x3883906a0cc19031461044)) (.fork (leaf 0x1021fc3e841) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1e23bc748d1)) (.fork (leaf 0x16e29c51887) (leaf 0x114e2226a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1568fc)) (leaf 0x1822f45d89d)) (.fork (leaf 0x1021c434831) (leaf 0x1822f45c8b5))) (.fork (.fork (leaf 0x1821041f821) (leaf 0x1ee39c718c7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1005f925e)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1e2384688cd)) (.fork (leaf 0x11e23445883) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1b216424819) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x12be5049e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(inc h 38 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(filled h 28 (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 96 [95, 92, 88] (by decide))⟩,⟨(up h 60 [64, 52, 124] (by decide)),(prev h 1 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 54 [56, 62, 22] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 112 [110, 104, 80] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 32 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 16, 40] (by decide)),(inc h 44 6 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(low h 98 [97, 100, 102, 106, 114, 34] (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 120 [119, 116, 104] (by decide))⟩,⟨(up h 83 [81, 91, 67] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(cycle h [90, 92, 94, 96] (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 104 [102, 112, 120] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 35 3 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x68e36d8c34801b067c006c00d1ca1067e721819f82ae3912006c00d033f06740cfc013033f38fc0cfce41033f38a40cfce2b033f067c0d1cdcf034737bc0d1c0c5034738840d0ce0f0343325c70840c5818a381a0cfce2b033f38a40cfcdc5033f32346e34013833a004e0098dd4833b06740cfc1851b7d06760ce819f82a236ba0cec183033b067c6cf400d824a00320c1c125030706746c64125824a060e0a78d78824b060c092c14d024b05dc092cd63024b3594092cd59024b356c092cd4b024b34dc092cd31024b31a4699400d801a04960ce8125833e04960098125830a04960a881259c4e049606281259c0e049671281259c22049670781259b1a04966cf81259b5e04966df81259baa04966f781259b9e04966e881259b8a04966e381259b7a04966d681259b3a04966c581259b0604966c28125824a068636e8c34818b004c062c183018b053c062c19d018b067c062c151018b0614062c017018b03140d0c1790343374c0d0cd63034337b40d0cd79034338240d0cd8d034337a40d0cd9f0343373c0d0cdaf1b7d004e00981a1830a3702009c013034305446d84013833e004e0098da0833f06740cfc19f1b2106760ce81a1829e35ea0cec183033b06746b44183829a060e0c18d4c829b35140a6c14d1a8d05e66fb817982f237d2006c00d034306140d0c1510343004c0d0c19f0343053c0d0c19d0343382c0d0ce0d034337d40d0cdf70343005c0d0cded034303140d0cdd3034337040d0cdb1034336840d0cd91034335ec0d0cd6702f335640bccc751ab503166fb80c59bea03166e280c59916371a00bcdf7002f37d400bcddb002f323c6ee400d802e00360cf800d802600360c2800d82a200360a7800d830600366f8800d9be600366ed800d9bba0036062800d9af600366c8800d9b4200366d8800d9b8200366e9800d9baa00366e2800d9b8e00366df800d9b5e00366cf800d9b1a00366bc800d801a05e66a681799ac605e66ac81799ab605e606981798d2e30ca006cd45001b00346a340c5833a03160c180c59ace03166b480c59ab603166a680c5818a351a00bc179002f061400bc151002f004c00bc19f002f053c00bc19d002f060c00bc177002f375c00bcdd9002f371400bcdc1002f36c400bcda1002f363c00bcd91002f360c00bcd7b002f359c00bcd69002f356400bcd4f002f005c0d0cd311a6d067e0a7819f834235f20a7cd71029f053c6b94179830a05e60bc8dc2830b36d40c2c0031b6d05e60a8817982f236ca0a8cda502a305446d34179802605e60bc8da28027069c009c1a10027364c009cd950027360c009cd7d002735c4009c0131ae505e60bc8185834e365a0bcc18502f305e46c04185833e06160c28d6e833f068c0cfc19f1aad068e0d481a38346350a0d4d1190353445c69741a782f2069e0d08d7e82f306140bcc1791ad906160cf8185830a35520cfc1a3033f067c6a041a3a22e068e88a8d2c834305e40d0c19d1ad505e60c2817982f2354a0c2c19f030b061469f419fa22a067e8898d2a833b05e40cec1831aa105e60c2817982f234f20c2d113030b4444694418382f2060e0bb8d3a82f344440bcd10f1a4d05de8878177a21a34920bad0e702eb3134872400b80163f220b9c00b1f8d05c60058fc482df002c7e1416d9f82002e6218fbc80130024005ccc1001505ae004816b997e002a003c009000f32f40054005800a001e65c800682d300140b4ccb7000d059e0028167996a001a0b1c00902c7326c0054003800a000e643800680030004001cc850005058600081619906000a0abc00102af320400141518002054663f8002829f00040a7cc7900050536000814d98e2000a0a5cc4f029731146304149989a05266218c5e828f31140a3cc4f18b904e66218139989a316a09bcb2b001504d6594800a82632bfc005412f95f6002a096cae9001504ae573800a82532b7400541278016049e56c80088243002c090cad10011046e53d8006823329d4003411394de001a085ca6b000d03fe51b800681fb28bc00340f99456001a077ca29000d03b6512800681d7288400340e9800e03a650c800481cf001c073ca15000903964f9800281c727ac00140e1901e000a06fc72f00150376323800681b7190c00340d78c7e001a06ac63b000d033e31c8006819b18dc00340c98b9e000a063c5cb000503162e280028187170c00140bd894e002205bc4a5001102b62518008813312840044095893e0022049c49d0011024624d8008811f1264004408d892e0022045c471001102262378008810f11b4004408588ce0022041c46500110206230800880ff116c004407d88b2002203dc455001101e6229800880ef002403bc451001501d60048075889e002a039c00900e71134005405d80120176225800a80b7002402dc4490015015e205800480ab1024002405388060012028c3e10009013e1eb8004809b0f54002404b87a60012024c3d10009011e0028047877e001a022c005008b0ef4003403f800a00fe1dd8006807b001401ec3b9000d00ee002803b876e001a01ac397000100ce1c88000805f0e3c000402d82f20022014c1730011009e0b68008804b05ac0044023829a0002010c08f0009007e0468004803b022400240198106001200ac0550001004e02880008023012c000400f80920002006c0250001) (q (ReplayFast.packedGroup 6 0x30d409fc13d027f322409f434398620d0e2e08343999e16e2198c33106872f0461e434193fe0d06505833f8706312217bc701186901ae034806b80ca01ae03582f785ee312219ec33d067f155462a433d97d60cf6629833d8aa630fa19ac38518910cc612c83318a5231420a1c14318690ace1598c3c865f0b6461f432b90460cae417832b98720ca60c4822c864f10b4193c421064f10a4193cc4b064f2b14193c9ff189108be288822f845e3142192cc35064b1bf4192ccd10df50c8661c8321845a0c8611a832180520c860488148863f04ec61a41279872049e261822c8243049c090c121063f137c18fc30918a903c60788c32863b0d3c6234319986a0c6637e831999b61c0218bcb5d062f2d6c0a5431598960c565628315958e0c5654383159532051a158c2b118790c265b4830996da052a182c6b9060b1b0c62c4303902e0c0e4108c58860330c4180c6250603259c2db42ff98720bfe5a282fd90461fe203ec1e700fb01f417ec47902910bee2bd8c5285f30ffc62342af855e30f217bcc3505ef2a2417bc71b0df10b4e169906885a30b4485c42f585a641aa173c2d320d90b9616890ba85af30d416bca8105af1b1c37d42d3a0ca0b4e0b4906685a342d4168c16b216d0a063dd8280859f07bc167cca103d10a46148907c859b0a4483f42cb85224202164c24f059320a40f742c7850e30ea0bfc6c102ff045c0bfc17f058f05a409c42c5800e118a161c57d18a90afe47a8c3e856f0adc61e42bb951e0aee62982bb88563122156cc39055b1fe4156c803055b04dc14042ab98760aae2878286822f1b2408bc117187d0a9e40e82a7904a07ba152cc47054b123c152c3a3054b0d5462342a198960a8638d82a198520a8654482a193f62b1214ec3ef053b0f9c09c429b962e0a6e58c81e8853315bc6294291a0f20a46002907a83f31f240fc408d987202360468291813208ca047cc39011f023c148c0b704650a261308292850b2a740a3417f950605fe546814681cb05fc072c1b103dd038662a80e19826038660880e181c203960728c588507304462a42818f66052a13cc00704f32d0413c427f83ca09fe0f3827f804a021e043814884fb294c13eca49028d09e64ba8aee84eb184c380415f82be09d638c8c3484e32a4c0a3426b8b7e30c2134cc4b04d32a4c134ca811595096e503825b8766312a12ccbbd04b32edc12ccc3d04b314b462a4257885a095e2148257958a095e4fd8c4884ab230c12acc3b04ab061c129c09f050d094661982518062094605280f084972b1c625409d8e42027638d809d9866027661a809d80ce027604e813a8493152c124cbeb18a9091e61c8247846609160fb824583fa0522121ca5f04872974121ca57048703c4121c041188d09060378c4883f31f340fcc1f90483052c11fc16b029108f61468c3a8477133411dcb47187108e661e8239837a0ad20aecc2502bb308c0aecc4102bb0574625423186b2311a117cba5045f146c61d422ba216446a092c12520890896092904284430494820421f824a40fa062c0c51dfd08760628efc8437031477d4219818a3be210bc0c51ded08560628ef4801b003474440d181a239d2109c0d11ce508460688e70841f034473741fb81a239b20cfc19f1c9d07ce0cf8e4c83e3067c72541eb833e39220f1c19f1c8d004e0098e3c83c3004c71d40af815e387a0eec0af1c39047608e8de683b704746f240a7814e372a0ecc0a71b9106160c28dba83a706146dc415182a236aa0e8c1511b5101c60388d9a80db01b46c441cf80da361a0a7c14f1aed07360a78d74829b05346a541cb829a35220bbc1771a7107260bb8d36838f443469141c581da071653f8146835b312c0d6cac5035b2b1c0d6c0ed035b345c0a341ab852230ea0d1c2b51879067617082b4830713540c1c4dd0291058661d8161813e0a32092d03b024b000481e40c59de203160b08ef2802702bc009ce230027004c06240af823a02be0578124802702bc009c0131bdd0476053811d823a3732057c11d015f06746e840a79b8a029e6e380a38146029e61a80a78cb6029e33480a79866029e0538c30814702bc051c0a3030730c40c1c661186504966f581259c0604967028125802e379208ec11d024b06146de411d823a04960a88dac823b01c408ec1831b3901c60368071824a362a036cd8300db3614034c06900db30d4036c62700db18bc036cc3100db01b461c406980d201c6038811d986204763158c38801b0344006c00d1ced034673480d182c639aa006c00d01a3004c068c19d01a33994068ce5301a33954068c1a901a30474068ce0701a337b4068cdef01a3376c068cddd01a3373c068cdc501a3371c068c0d103471a54619411d833e0476006811d824a04760c1811d82a204760ce811d830a0476732811d83520476733811d9c9e04760d3811d9c760476710811d834604766c5811d9b3a047608e81ab9b5a06ae6de8dd0835339540d4ce53035337d40d4cc951bed069e72a81a79ca6069e71481a7993238aa08ec125023b060c08ec151023b061408ece55023b394c08ece21023b388c08ece0f023b384408ece03023b37ac08ec1a3023b362c08ecd9d023b36b408ecdbd023b373408ecdc5023b371c08ec11d034f1b6461a41a39c22068e70781a39caa068e72981a39b06068e6c281a3823e) (ReplayFast.packedGroup 6 0x11763ff8c3888b71ff461c445992b231020abc1570e1d115e6068c5488ab1bf461a445397c23142228c8f7187d113e5648c4a889b2b2c625444b93ca3122224c1691481111e4d58c4685ab0b5461f44458aee3152221c9b1188d11060038aee887b16e461840f781ee30ca145c28b187508ce1198c38846b08d461c422d845a30e221dc54318a110e64018c38886b1bec61a44338df230d2218c6ff186910be2e08c3081e703cc61940f581ea30ca07dc0fb186510ae43f8c3a8283050461a4387870e31221e7c167079d0e261c48c48827b04f461a4423958a312a00dc01b1861107e4d48c46883b269c62341f9840607e220dc2670837212c61e40438086106e2f38c32867b280c5ce4249867a09261248c3e882b02d420ac0bf02710cc60b38a2c84b30964198414d829a357a12ec25d1e09104e12e8f0688230974784440f9ebe3d8a205cf5f1ec910267af8f60880f3e1c7c544059f0e3e32171c2e31f35100e1718f9c878b0f1482f43c38786421a1e0c3c121610efe1df90c0877b0ef4864440184ba3c2a1ffc25d1e190fee7af8f6687f33d7c7b443f39ebe3daa1f8cf871f1d0fbe7c38f9087db3e1c7c943eb85c63e7a1f4c2e31f410f961e2906087c70f1483143e1878642221efc3c321150f761e090b287b70efc86143d9877a432a1ebc25d1e1d0f561718fa2874b0e9487e401380263a1a1c7c38f21d90e861d090f2801b003475043d38f860f4e3db814a87a305f41e8c19102910bf661982fd80a20bf602680f684b3148c12cc25918a108ee4b7823b96862bba114c069045308ec114c22905fb0bf461c43cd8b420f362cd8c58879701041e5c043134d0f2661c83c980de0f26265822c86c703641b143c7987e0f1e05f83c7853e0b661ab82d886eb30cc1bac0fb06c70a540f7435b986a0d6e20c835b821a0502058cc3b016302c411e435394b60d4e625835394ce0d4e1fc8c32868330d41a0c069068318a41ba42e9815204e20cec19d187907860f281e1832209fa0e4c0d5057d069e4ff81a79892069e03381a6835301a40bb409b813604e20d3c9ff034f0d040d3c30f1891067e35f819f8d8e051a0bcc35b02f30d8c62b41778ff230e20a7cc39029f1ecc40040d1986a03461a980d1828201b60888138802f005c6ff400d801a004e068801382ee004e08e8013814e004e0c2801382a2004e038801380da004e0a78013829a004e6af80139ab6004e0098179986205e601c8d58802705dc009c11d0027029c009c18500270544009c071002701b4009c14f00270534009cd5f0027356c009c01302f330cc0bcc5e71ab1004e0bb8013823a004e0538013830a004e0a8801380e2004e0368013829e004e0a680139abe004e6ac8013802605e673081799ca605e60ed817981b2376a0bbc17702f302bc0bcc01302f339840bcc1a91bfd05de00981779cc605de0f981779cc205de0d38e36802f05dc00bc01702f3076c700417782f205de0a681779abe05de0a7817780da05de038817782a205de0c28177814e05de00b8de0829b05340bbc177033f071c0cfcd21033f347c0cfc1c9033f34c40cfcc631a65004e0cf8013802607860ee81e19c22078670781e183c20ba671482e9992e38aa12ecf0104bb097478142e385d20b8e61f82e3878e0b8e62082e39f2e0b8e1718f9485d30ba41e4cc5507933e5c1e4c9311f290f1e7cb83c785e23e52174cf9705d30ba47ca43c5a0b60f160b3905c8787314c1e1c3c3078b30d41e2d083078b10b484243c3a10a0f0e15d9082878342b41e0c007215d0efe85f83bf872242f21ded0c5077b002486343a5874a0ef661f83bd98a60ef687d83bd849243e21d2d0fb074b0cf487c438f871e314a1d0d0ef074343c41d0c3a106630cc462a43a187420e961d28c5087770984146428798aa0a1e1c1828786e20a320e0c287187506e60e081b98372315a1dccfcb077325a47e643b79fbe0ede7f083b7931e0ede4c38c58876b12041aa43b380620792023c0b9008f02ec62b4045808e011602283b3807a0de21d7c35503cd0eb662483ad92ce0eb631489e2875320f41d4c27318790e9687783a58a4643c21d0d0ef07430964878438fa1d20e3e11790ea85b70b6c61f41b3986606ce04f838e835f06cc0d7c1af18ad0e6e0c3839b8a2e070e1aa81ec836b06d40e1c1c302910e5e61c8397849a0e5e0c38232872b08d41cacc7d04650e4e74583938eee3a321c8c48d072312441c8cc5107232c7c623438f808203c21c6c5b718610e160a7806c86ef30d41bbc06506ed0e0e6098c54870330ec1c0c26106950dfe61d837f830e0a3a19ccfcb067325e47e6432d9fbe0cb67f0832d865a0ce619c8c5686fb259c618437b84c206aa1bccc3506f30d5c1bcc13906f3026c0a0437781560c7a1bac31f06eb02ac6184353986a0d4e04d8353820a0502178c2f106a50dce5018ac486e324741b8c92506e330fc1b8c26118790a3e1478c3a86b330ec1acc09704790d5e0818357821a04e21aac1bd06ab06c40a442f398760bce130828e85e30bc4179c91f187d0ba617482f385e60d566208353924e30f209dc06f02750d465d98be0869f26141a7c9890609045e08a8117822e04e207ecc4b01fb2b2407ec0fd15890d2e0c381aa868b06dc1a2c1bb18ad0ad661e82b585660ad615a834581760d160db8c56827f))) (q (ReplayFast.packedGroup 6 0xd5c0a042c5861a0b121d3c3a707570eac18a448d8746142a245cc4b091709c418443b598960ed6138844c875f3afc1d7c3d31d790ade62382b787460c720cacc65032b06541d742a7904a0a9e40e82a7854e0ade1da81e4803330ec00ccc3d0033154400cc26100330bcc00cc1ab0033145c00cc51900330d5400cc2b70033068c00cc0190917014409c44899ab2122601c8d5a87533c441d4c3a91e25120e86b848383064352184c483189506fe74681bf837e3a2a0dcc515037109c654c827082c7058c184410f9c22043e0878e0e866f3f8419bc3371fbd022e159808b81160ada241c44d0907344c12543178e8e0c5e3b1831681bf037c135434186820bfa23fc1bd07a111de61c8477967e11de3dd845a88eb259c20e4471960e11c2239c263035511c6588814a88d34234234c469211d11be86b846f86124352236c18704590e0e0a58383862e0e0e5d8838288d718a417f4469955211a21e7c051056d0c4e86b831396c643520dcc313079d06be0d781b983720522234caa7028d119e7f984679fde119e2088467a012119e8028467a03e119e80d846787fe119e1fd8467a09e119e82684678826119e2038467a1420972232c54508cb153c085cc550217247461f40438216051a01cc0390087010c61844218082108624781e487fb163c62040ff849603fe07f81ac84ff025413f43e587fa0f9652f8c5087630ec462343d79ffa40621e1cffd20290f067e88fe482df3f447f5416d87ca05ba053c0a702d90e161f2816c847708ec1eb42f59e620f5a0eccf3103b107360e68f168397072c78b42e79d523b0a172cea91d910b4673f8e90830b39fc74b414d829a06120a8c1510309029e05382d1878608ee1e0823b870a07360e6820f85ea083e173820f85ca083e168820f829a083a0f5cb0d0475053605781ea80e3053403841db829a076a00bc14d002d0f160a68420814f053405343c3829a0f121e0c14d07850e160a683c0839b05340e642f5829a0e12173c14d05e90b960a682e685a30534172420f829a083a0f5c14d03d504760a682d0815f053408e4017802e02ba210c0171c31076e0ed842085a30b4470a407180e23852210c0711c350476038811c874b0e948804175a1b605d2202d0dd08090b2e86d840484bb0b2c869421d84ba0872209c25d212d100e2019096824b40940924401a04a1002208d0230801103e7fb900c881b3fdc807400b80163f721f9c00b1fb50f8e1f98fda84330f8c10c43ed87c60fb21f0c3e107d9102e7938f40877f3c9c7a140c59daa0312171ced5077d00360068eba83e7003475c41dd83ba07ca057c0af05c50b461688dfa80e301c46fd4409a206441a0e3cd31038d0b3669882cc85230a44868421d843a4262203c21d2125086e10d909080e301c46f0401780e2005a168c07105a10e9687b83a482eb438c0ba4405a1c205d2165d0a505950976829825c8807414412e4125a0720492200d0370249089681a822487ff40cc1124221a06208821fdd02f0441087e816821e87f340ac10f400b9f76002a1f9cfb9001505ce7db817287e33ed40b941719f6205c20b7cfaf02dd0fbe7d6816e82db3ea40b642199f0a08621f6cf830431085e7c0821687d73dfc10b42159efa08521f4cf7b042907ee7bc81fa83c73ddc0fd40a7814e078a1f2cf7303c5029e0538f7487c73d741f943e19eb60fca1efcf5907f10f767ab83f887b73d541fd43d99ea60fea1ebcf5108150f567a7840a878b0f1420741d99e96103a053c0a703b10f167a680a7814e3cba1e1cf33014f029c78a43c1814e3c62062ceed01890efe77780c483a73bac0e943bd9dd2074a0e8cee703a10e8677281d0839f3b8c0e7438f9dc2073a0e6c38f0399072e76e81cc814f029c0e5438f9dbe029e0538ec0870b3b14053c0a71d4d0bd675580a7814e3a3a173ce93014f029c73e42e5814e3a02109ce5f0425084672e8210841f0b9410741859cb2083a053c0a703090b960538e5a83e738e40f942e39c6e07ca0f8ce3503e10b4e71981f083d70b4c0f541519c5e07aa053c151014d0b4e718815182a2384a08ec1511c2d005e08e801683b7076c00b41519bf205460a88dde85a305446f1414d829a0e12115d1090455071e68f81c6859b34840e34175874205d60ba838e85970b2c1ec429185220ef2165c2cb07b50a4614883be85970b2c172429185220b42165d0ab07b90a4685483c084bb09741ef421d843a0f8210dc21b0785097612e82ca843b0874166421b84360a4212ec25d20ed087610e90748437086c839425d84ba0b9a10ec21d05e9086e10d82d284bb41641f1421da0ae0f9210dd055078908661f683d4842f0fbc1f4421587e20faa0fdc4050805078e20382e283b33d2420440c5818a0f5a0e9c21d07fd074610d8400839f086420841cd842e104a0e5c25d03973b6c10a41859cae07ea053ce2d03c501c603880a682a305440ec407180e206120a8c1cb03a501c60388150839707440e5cd990397073c0e5cd5d0399071e0e581c7838e34d21fbc3f7081b0d4c623422f845e314a143c28718750f1e14a83c684771d8c11d431584d20c5203ec07d03dd095e2108256868318b41a043bb877630ea1a5c34b18750276393809c851b0a3461d4399800a1032000c0010731118e00484a885bb0b7461f446191f230fa22fc8011871) (q (ReplayFast.packedGroup 6 0x13ee52284fb949e051a048cc3b0123063c04844958a2a125624a8c3089cf428412e4493960e0c021d4cf1107533c4c1d4c3a90927210c61f44899d7e122675e84678f7a119e1068c3e87cb139c62843ab828e021e7f0808793163f7a014c029010d0b5e16b83ab986a0eae25b83ab89560eae543818a81fb312c07ec43501fb126c07e42359882232a016c235005b00b4116433b87ca0cee27d850c85c713ec171c3e508cd083e27d820f87ca0eaa0cbc3e5032f13ec19d40c5891203160cb820e801b00340624213801a0b8a038c48900e1076e24481da823b122408e40af891202ba0c2c19703090536244814c802f005c10943c589120f1211dc1970477122411d421d87ca0872168c19705a1097627d825c852313ec148440387ca100a203c3e5080d086e1f2821a814f1224053c197014d073624481cd832e0732227c1971d0510c60cb8e848027004c74f40918a6630ea016c091005b00b40a4441b8146106e33282c68787063c21040fd884603f607e83c3889e0f0e527849284db09c4136c14704db2fa4141421f80d2087e314821f8a420c7a043c099010d062e61a818b8862062e675843282f705ec0c5c18b029107ce1fc81f3843e07ce1fb83c283bb028c0eec87b0849068613681a1883630fa006c013001b07cc006cea5001b00340d0ce8b0343327c74640178912005e00b81a19c56068671481a1834207721fbd02707ef142481443e5a0de0f9629e83e5988e0f9683883e587ee0f961f28c4a87ef41bc1fbc3f720e114f6837853d86a641c227dd0cf09f7130486640138026065e27d81979862065e73d8197832e39e227dc4fb0a7b30e429ece7b0a7b1d9473c44fb9cf213ee0c68e7a801b3a7400641dd878a077224ac49509f713ec62342c58a2e0b12021c043202514ee0f6853b98ee07ba0fcc1ff03f307e461f453792da0e32260c4c118a50c6e7e5831b86363f3216cc2d9187d004618f801180220502103c207187d121e078848781f6121e0278487803e04e2162c191058b121c162453585ce072a299c0ab058d11ce6248473827211ce040847386c20e1a0c0c18108e50e0e1c18c548a633844298c6d11c1d14a62948c3e8a5b01bc11b452985021142292c17d08e50f2661c83c9830e0f22291c49f08a5099e133852390c608f2290c4291891069e0d38c46890b092414c413b885204ea23dc48508f5147e625851f889e147e687844c893710cc24dc0cd0869046661a81198c46046619281198866046608c84b684df30fc137c26f093502ce1b280b389ea02ce05981388a1b312c286d09b0a19058e0b181828a3b07f416d451b9fc2146e6568fde8a2b3f2c28ac3231f990666052819983320b1a289cf110a27106c78945119c2214463648e0e8933078c24ccec709330f5424cc4991e6907e675f81f983f23af2286c4db08cd03066ed80c181823772284d0130a1332c48084503859a140e2d381c689ff30ec27fc18f058d13ee7e584fb92e23f3227cc96f088113d680984f5a02213d61b484f586be315a23dc47b0291109661d8425830e0b1a199cfe106670ccc7ef441783c6105e826841787de105e1fd84179faa105e80e83d39fd240021cfc2cd073f16a40e34027987e009e0d5802785aa009e013839f841a08c611f83d28287050c118cc7b028106a60d4831e82af2a8c0ab4081882e02062128138806b311c01ac39f006b142c01ac4a5006b00d4040c08104610d9e809836786ce4042279cc3d09e71054279c2b309e714ac09c44eb8d9613aa277cf1f1e710d66132835889db120c16544b1989612c625b84b18cce12c2275c11709d71b04268c169028d064e0c984d1831e1346268817689d3176462c41eb800e07aa273cd0508a5138e0c1848d891e12321d9c18f076513864b6833089bf30cc26fc04109bf0a7407844dd80b213760308c5689b7423426dcaa5211d136628584d984fe0e2226bcc3309af0a740d944d5986a135605184d5814a135621984d18c4630c2267c2710505132608b832e893f2f3c24f43019762114a06fcc3101bf259c06fc0df06010d96809836586ca404225bc64f096f199c0a34179989205e60bc84b7896e1326655833488273154209c6bf082713240cf41b59d1a06d60da8e8a86773fbc19dd0050677408419dc3ff0677413c19dc4130677097419dd0a10677101c19dd04d06770fec19dd01b0677407419dd0130677404419dd00106770d9419dcfe9067704e419dcfe106770cec7ef43f598660fd61fa81b2899b259c1e544c984e213265d982828987312c261c9fb0987295c21144bb989612ee24584bb948a051a25bcc49096f0e1c25bc33f096f0c2c0bc44b5948a12d6527819e896329141da42bf84ce0afe13082be82f302ec0bcc0b902f305e420a44ab986a12ae0a384ab833e12ae32782f6895301a4254c6250953049c62444a79896129e52b8372894b1364252c4d10291128e61984a381ee128e63980fa894330cc250c0bf09430f9c07b449f97f2113224ec0a5093b06640d5449b83ee0b6a24cc38f1e35125e16583a4875731241d5d02907570eac24acfcb092b0c447e641ff9d7e07fe0ff8ebc892704640a3449180aa0e1a1d5cfd507570ffc1d5cfef0757413c1d5d0050757104c1d5d01b075709741d5c3fb075742841d5d04d080d093e412824f849e30e2186cc35061b) (ReplayFast.packedGroup 6 0x644027c527009f01b4027c47b009f0d54027c43b009f013c15844958856125662984958792125647e8495987e12561308495920a125624a85418a1e15060b08541986622d224acc51116d10ae215849598a2125661e88b68857161c6294053813e014e61f805384c2014e0d180538566014e2868053878e014e029842b821a04f21ebcc4b07af426c1ebc4db01550ea67f483a9a00202ae29a80aa83e70f5c0f9439383fe0e4e1d78c38815740740554213987e084e081832e822f0c6c109406d988201b6482806d91fa01b661f806d84c201b60b0806d98662332010c0af004301c4010c1c700433844010ce0f0043045c010c02100db01b461a421387aa084e17a82139e8a084e0e58213837e084e16882e6801b004c006c213001b0e4c006cc3f001b00341d4c4ef1db10e4e009839384260e4e006839383fe3b5a009c0170027004c1c9ce9907270e4c1d4cc3d037d0e4e00b839380260e4e74c839388560e4e1c98ea486370ea418dc541187504b6096831b988e0c6e24a831b86363122109cecf042506b662581ad953206b200bc0170aa739542a9c15b1ca50ce60ed833985a60ce60f883399c520ce6087807086370ce418dc31b1861151e8468547850a423a2a2c6d7187d14f61d0853d83a214f676b853d83fe3b1a28dcff30a37402428dd00b0a373fe428dc51b1fd90c8e4b883228a7701dc29dc05b0a77102429dc3a50a77120c1654535a09214d612d90468a4b0a4c216c3fd03550fd631283f5885a30e20d2cc51116d06360c681a5834a30e2190cc33064305641fa4079810a01e6116807980f20c821a9cb1506a7311c020431998760c6605284fe82ff3fa40bfc3fb02ff401c80d4115863204562198115822a05fa17cc35305f1044670881119c1e04460888404893330fc24ccf6d093313bc24c44c5986a131654484c487fb14941fe415d989605760ad815d82ba14d64ff84228917312c245cc19091514ce61f853389d60b5209bc177026f04dc21c45258a1e149662888c289af11e40f644d586aa14ea065cc3d01970d14065c1a301970ac4065c2eb0197032c62b4211849a1082056c0ad04230254222400b9e8e002e00b800b9d32002e009800b9d62002e768800b877a002e791800b9e7a002e1ee800b87d6002e006800b8816002e1f0800b87e2002e00582119fb208461e2821185a6084628982119d2a084675682119d9a08461d082119e3e084679c821187b208461f4821182e208467eb82119fe60846206821180e208460a8821185a208461728211871e084678d82119e6a08461ea821183c608461f782119faa08467f78211a01608462008210899b07a4265c29501f5131631684328763230c0e0425b84b60ec2058cc330163010407a409b9876026e130809b8776026e058809a85770a6415dccc918a9059615d816582ca30d21b9c70306e7036c21e42dd86e6312a05bc2dd016f02dc197446d9ff611b628d8ff8861f093c187c823061f30e4187c06f08d9049e61c8127849a049e0c3812682bf0c3c18f415b82b6057e0af8c3286fb01041bec37d188d024e04981e08217151c085c55102150df601c837d80620df61be838c803f30cc00fc09f003f128c00fc01f09ad0b0e61482c398360b0e1618c4a843f188c10f443183de10c629d843183da10c66238431872210c652b84cc885b132c624440581f61016078853485230a44202401380263ada215c0131d69005e00b843084e709cc215c261085506963b281a5986206960d2842d8ec230ea0b2c42d18a5056e0ad8165986a059638e816582ca31020afc72302bf057c62044b18c9e12c21a0c341187109b61368c548033153c00c421f843e30d20c9c1870325127e5fa849e84a7094c61d4267845e099a254c525187506060c08c3a893b027c26a4497893a30ea235c6230951113e2358c38858b13141624143828630d21cfc39f1861105e87f8496877340041dcd003077314f47fd4211878a0846169821184220ee622783b9987a0ee67a383b981820ee61ec83b980e20ee61f483b982a20ee60b883b9830a0ee629983b99fae0ee676383b99fda0ee61c783b9a00a0ee678d83b9a0420ee679a83b987fe0ee61ea83b9882e0872142ca95050904b624a812d87723122095c12d025704ac1c6447d808211f60de847d88fa07a212fc18f0a89093e127825f84be31022a5cc5111951526158854984b2114a2a2c1ab0a8b00c41ba4543988223322a0cf110a83068478940f181e2150602780fa8a1b30f4286c2610a1914fe850853fa09614fe86c853f852214fe10d909e8a7b3fe429ec51b07810c3e034830f80de05da110c355044314bc15841c9819a0722082c10500d902ae11280ab843a02ae826806787f6019e110806787ee405a01bc59f006f1664181401b9862006e0c7801b80ce006e01b801b861e006e055801a83bb08bc0ee4535803a04e2299ceaf0a6706fc168438398aa0e0e60b838281e730cc079c41501e70a740794243848614ce52e8c32822f384408bce0f022f144408bc117187d08fe1d7823f891208fa290c1e30a4307ec290cf6f0a430764290c4ef0a69145614890d88a270844227450d882a0aca191c323186113be75f84ef8f7a3af2273c3eb09cf085c273cf6f09cf0f64273c51309dd0876827821d843a139e20384e68a133f84284c98d1fbd)))) (q (q (ReplayFast.packedGroup 6 0x5b6171816da09a05b6236817e819730e4065c187048d02661c48099866a02661ce84dc805f0034017c013005f005c017c553005f0c6c017c12d005f314c017d0ff005f00bc04cd0df01330264065cc3901973b5c065c8fd01972424065c90501971f74065cc3f01973dbc065ce2b019730ec065cf2d01973afc065c10f019702cc065c40b01973b3c065c3c501973154065c3bd01970b4c065cf230197144c065cf3d01973a6c065c3ed0197032c0b6c19d02db31440b6d0f502db30ac0b6c22b02db10240b6c3a502db232c0b6c8b702db252c0b6c8cd02db3a940b6cc3d02db3d1c0b6cfa502db30cc0b6cdf702db3ac40b6c1bf02db0f740b6c3e302db027c0b6c0c102db01c40b6cecb02db3a540b6c3eb02db12a40b6c15102db0e840b6cead02db0fc40b6c48302db0b440b6cf1f02db3b1c0b6cfd902db0b2c0b6c2e702db3ce40b6c38f02db072c0b6c3d902db3c6c0b6cf3702db0bd40b6c1d902db0fa40b6c1e302db0e140b6c16d05db05c4176cfd505db3f5c176cfef05db05bc176cff305db402c176d00705db0ee4176c40d05db4084176c12505db16341eb42a398760a8e04f81aa82c7058c28542398722142a0cec58718a5032e04c80cb9872032e48280cb98a6032e2c380cb98a2032e065819d98662332065cc3b0197314c065c5170197064412940998fee0262059c57b18a5026662980998792026661d8cfe805f00bc04ccc3b19fd013e1308160805f10ac017cc53005f10a4017d0ff005f0f24017cb45005f23f4017c909005f2414017c7f7005f1f74017d029005f30fc017ced7005f3afc017c261005f1254017c04f005f0a64017c22f005f143c017c517005f1464017cc51005f00bc04cc35501330264059c0cb01670ac4059c0bf016730cc466409998a2026661280998456026687a8099987e026613080999ede02661ab8099865e0266170809985de0266175809985da02667d2809998aa02662048099862602661d2809986ae02661aa80999e8e026613080999e5a02660df8099919a02664658099986602660608099813e026609f809981360266254809980c2026605980998292026627a80998562026604180998056079a017cc53005f10a4017c42b005f0f24017cb45005f23f4017c905005f1254017c04f005f0a64017c22f005f143c017c519005f3144017cc25005f08ac017d0f5005f3d1c017cc3f005f0984017c7dd005f3afc017c7f7005f3b5c017cf2d005f3dbc017d029005f2424017c1bf005f43fc017c367005f00bc04cc0cb01330d5c04cc2d501330cbc04cc099033b0b840cec2ef033b0a8c0ced0d5033b3e940cecc55033b10240cecddb033b026c1d240cb98a2032e61280cb919a0146026805180a2032e12c80cb98a2032e61980cb813e032e17e80cb8162032e07a80cb82b2032e62380cb86a6032e62580cb94ae114a017cc53005f10a4017c3c9005f23f4017c905005f0a64017c50f005f1464017cc51005f3094017c22b005f43d4017cf6f005f3cb4017c1bf005f2424017cc3f005f3d1c017c261005f43fc017c02f0197068c065c19d01970ac4065c2ef01973154065c40901970e94065c0cb047302fc11cc8cd1865032e18980cb9f4a032e1b380cb98a2032e81480cb919a032e04d80cb818230ca017c367005f314c017c429005f23f4017c905005f0a64017c50f005f1464017cc51005f3094017c22b005f43d4017cf6f005f3cb4017c1bf005f2424017cc3f005f3d1c017c261005f40a4017d0ff005f00bc065c35701970b54065c32f01970264065c2e101970bbc065c29f01974354065cfa501973154065c4090197376c065c3a50137005c04dc0130137003404dc55301370c6c04dc12d013714d404dc40b01373b3c04dc3bd01373c8c04dcf3d01370fb404dce99013738ac04dc10f01370f1404dc2d30137144c04dce9501373acc04dcecb01370e8404dcf1f01373ce404dc3df01370fac04dc3f301370f6404dc3e9013705cc04dcfd9013705c404dcfd701373fcc04dc40d0137104404dc8cd0137232c04dcc33013737dc04dcea50137027c04dc07101373ab404dc30d0137054404dcec70137056404dc2d101370e3c04dcc4b0137426c04dc2e701373c6c04dc4db0137072c04dcf350137076404dc3d501370e1404dc1e301370fbc04dcfd501373fbc04dc16f0137402c04dd00701370ee404dd01f0137406c04dc067013702ac04dd01701370ffc04dd04d013705d404dc3f90137413c04dc4070a7d00be0db802f837600be629802f885200be47e802f920a00be14c802f8a1e00be28c802f98a200be61f802f84c200be484802f813600be176802f853e00be466802f986600be04f802f835600be0ea802f81ea00be025802f809200be01780cb827e032e16a80cb89ba032e28280cb89ee032e05e8000805f30cc017c03f005f0af4017c107005f1014017c11f005f0554017c0cb005f0d74017c463005f00bc1c3409b807e026e628809b987e026e286809b98662332036c3cf0345013e24a804f8856013e629804f8792013e47e804f987e013e629804f920a013e027806d98a201b62b0806d8aa201b62a7806d84c201b6179806d813601b6036823987a208e6297823985c208e2027cc53009f1544027c54f009f0984027c50f009f0bcc027c09b009f162c027c17d009f) (q (ReplayFast.packedGroup 6 0x10e40d9c13703672d0c0d9c7b303670ab40d9c16b03670f440d9c1b3055f0abc1a3c299068f01541a3c519080906ce12481b3999206ce2328382803b314400ec0a3003b12e400ecc3b003b090c00ec21f003b0bfc00ecc49003b018400ec429003b010400ec4a3003b06cc00ec01d068f008c1a3c057068f01541a3c41d068f30f41a3c2af068f094c1a3c1ab068f13341a3c569068f0d1c1a6c34d07110abe41182af98a20abe16182af831a0abe11482af82ee0abe21c82af96860abe3de82af85320abe15682af845e0abe13b82af82d60abe58282af88a60abe1e882af84b20abe5d882af88c60abe62a82af8ae20aba20ecc51116d0bfe41182ff85fe10764ff841d88ee10760c6841d8b6a10762d8841d82fe1076582841d883a1396283842088eb30ec23ac21f08eb314423ac24308eb0b0c23ac35b08eb11d4272cc4909cb050c272c01d09cb311c272cb1509cb1244272cc3d09cb0984272c3bb09cb06ac272c22f09cb1464272c45309cb1014272c41509cb09640ddc1d50375124662888b688eb30ec23ac24308eb0bfc23ac9ff08eb063423ac14508eb094c23ac1ab08eb146424341a79876069e12181a7884a069e0c381a78276069e2b581a79892069e18f81a786ee069e4ff81a7844e069e61881a7828a069e28081e4828b01040a2c039028b0d4c0a2c475188d007e25c801f9876007e051801f9896007e628801f8486007e161801f9872007e212801f8ad6007e2b4801f803e0516618814586ee051637881458dd205162538145834e108a00fc4b9003f30ec00fc0a3003f30e400fc187003f06ac00fc425003f15a400fc56b003f312c00fcc51003f090c00fc2c3003f139400fc655003f1bc400fc6e9003f129c00fc423003f311c00fc25b003f27fc00fc01f028b31240a2c06f028b12440a244e58972139605184e59872139662884e58276139662484e5919a139662584e593fe139661d84e5830e13960d584e598a2139612184e5834a139661e84e58a3a13962728c468a3b314428ec9670a3b2c5428ec3cb0a3b141c1ba44e5830e0842256c151022d0f0676383c18a8a3cd2195c823065730e4195c06506550d7662088c2866b15641c2430b81560c2e19a814685db019403c41898a9e147203ccc3900f3062403cc03100f30bb403cc07903dd0bb601882ec856f080c23042b586ba118a157c4e5056906e661981b9894606e605a84de82f30b940bcc38f02f315040bccf3502f30f540bcc21502f3102c0bcc1710781041e81083d6804b06dc012c025020f311c083c48f020f30fc083ccc3020f30cc083c0b1020f00d4083c295020f315c083c10702f30cbc0bcc56502f3153c0bcc55102f30d540bcc1b90829020605a8081817e02066248081810205e61aa8179836205e60db8179988e05e6020817982a605e60aa8179989205e615b8179891a05e62568179861605e6252817989ba05e20ddc2af037732a4158402b805606ee0dd81e68973314c25cc58f0973161c25ccc41097331444614121871e04862a08120891b123425cc4b90abb12b41aa41219e6a0482072c03101c902ee61980bb805602ee05d80fa82bf10a40af401d8946007600e84de8ab713742adcc570ab7041c09f41ad835a092a2acc1cb03b1155e289855585a615560f885559c561346288807086530fec21542a782a20b420cac53f032b3fbc19440e581ca0656153819580fa06560eb8194878311ec1e0c3ef07833fb41e0c53f078340141e0cfe9078340841e0d00107ad0ebe29f82e283e730e40f9c06503e50ca680582f582de0bd680382f587720bd681082f5824a02aa148ce0f05230ea4148c2f509a107ce61c81f3849a0ca2090d0df02430f54090c1e302430fbc090c53f02433fa4090d00102434074090c067024302ac090c225024310ac090c2cb02430f3c090c4070243435c090d0d502434284090c12103e70a440f9c3af03e7427c0f9c2e703e7086c0f9c1cb03e714bc0f9c1d903e707cc1e0c3850781154e0b8847a85d3311c174cff905d30edc17443a99c220ea60828e0e85d340141d441179d4a045e7638117871e045e2a081179e6a045e1ed8117822e0ba61f482e983c60ba60b882e987de0ba623d82e98a7e0ba22a2c38f0a8114d61f7853e8a430b94290c38f0a431504290cf350a430f54290c2150a4305c4290c47b0a4305b4290c53f0a430fbc18dc1e3063707ec18dcf6d0637076418dc1ff06370b9c0e5412d80ca08b2005c53500170c6c005c553001704b40054499863612621dcc12d0771144e2a98512843b14d410e440b8636148219dc53506750b8e29a82e2841f14d410741978a6a065a062c553018905362a9814c82a3154c0a843f3825a0fca1e0c12d078105be096816e84770c6c11dc5530475100e29a8402814f0c6c053c553014d0f8e09683e2839b154c0e6c31b0399072e18d81ca801b0034205c31b08150efe18d83bf801a0efa2a0c31b1e3514fe0968fd48a5f14d4825401380263b3a00bc0171d35149e0098ed08a0b0c6c78f449586363c8a23dc12d1fad10ee0968fd8885714d482643cf8a6a413a1cec0171d310cd604383d285eb384417ac10f0a890bb60c481e485d33fcc174c40d02d9067604b82e882ff1d8c0bfc747029505b629a816d9fe605b67f7816da01605b680f816d87fe05b6092816d843a) (ReplayFast.packedGroup 6 0x26e020809b8246026e060809b837e026e130809b81e6026e466809b9296026e45b809b808a026e7d2809b9e8e026e0aa809b82a6026e097809b9892026e814809b8286026e62a809b8812026e189809b874a026e028809b85d6026e280809b8a0e026e0f3809b8056026e1e3809b86aa026e27a809b81ea026e244809b87ce026a028cc3f00a30cbc028c2d900a30434028c0510a19050e61f814385de050e19781438426050e08684f2825f12e4097cc3f025f30ec097c0a3025f0984097c1ab025f063c097cc31025f0634097c041025f30e4097cc4b025f3144097cb45025f18a4097c15d025f1174097c0ed025f29fc097c57b025f3154097c4bb025f000c097c501025f141c097c4f7025f079c097c3c7025f0d54097c0f5025f0834097c463025f0a74097c05505a903ce05180f382b603ce34d804586b6011602280f2824730f40d240ad832e0522029c01b00a70074029cc3900a723f4029cc3f00a712e4029cc5100a7028c029c3bb00a730f445b401f803e014e2b080538972014e61d80538a32014e00d8053803a014e61c805391fa014e051805398a2014e17c80538d42014e625805394ae014e62380538162014e020805380a602b661e80ad878e02b628080ad8a0e079a029cc51116d007e00d801f803a007e61c801f91fa007e25c801f987e007e051801f98a2007e1dd801f987a22da00ec4b9003b30ec00ec01b003b312c00ec0a3003b061c00ec425003b15a400ec01d003f007c029c38100a730fc029c8fd00a7014c056cc47015b280c056c0ad02473124091c06f024d02b662880ad8a0202b628380ad83e602b614381e480a712e4029cc3b00a7061c1084023875201c200fcc3d0349007625c801d987600760c3801d98960076628801d94ae00761088c468037314400dc01b003b30cc466401b803a006e183801b82b6006e625801b8972006e61d801b98a2006e161801b8146006e00f801b9872006e411801b88b2006e45b801b85e2006e61e801b8952006e011801b864e006e029801b8dda006e378801b8266006e091801b8286006e253801b82ba006e226801b8846006e117801b8ad2006e28b801b8ac2006e623801b9892006e12d801b8082006e00d80ad870e02b632780ad8cce02b613880ad850a02b60b580ad84ee02b609780ad88fa02b20b5cc3902d730ec0b5c1ab02d70cbc0b5c18d02d7064c0b5cb4302d72e2c0b5c2ad02d7114c0b5c16b03670964056c0ad0291014e00e8053860e014e628805382b6014e00f80539872014e25c80539876014e16180539046014e2a180538146014e22c80538366014e0298229835608a61b882298af63152029c56100a730ec029c51900a708bc029cc5100a70b0c029c15b00a70c1c029cc3900a722dc029cc3d00a7208c029c45900a70bc4029c27700a708a4029c91d00a70cbc029c2d900a7047c029c05100a508a62bd8c54836730ec0d9c0a303670a340d9c371036715ec62a41439046050e61d8143858e050e14681438326050e1b8814389820aea011cc5100470074011c15b00470c1c011c01f004730e4011c8b7004730f4011c2f90047028c011c4b9004730ec011c2c30047312c011c8230047150c011ca570047311c011c0b1004702fc011c4590047008c0a1c143036706ac0d9c50706c5050e2b081438a32050e178814384ee050e16c8143923a050e2bd8c5480470074011c307004712e4011c01f00473144011c15b004730e4011cc3b00470b0c011c8230047028c011c45900470a34011c371004715ec62a401f8972007e61d801f8146007e0c3801f8356007e00e801f860e007e0ad801f98a2007e161801f803e008e411802388b2008e1b880238af6315200fc4b9003f30ec00fc0a3003f109400fc517003f15a400fc187003f06ac00fc1dd003f007400fc307003f056c00fcc4b003f314400fc2c3003f008c00fc01f0287050c0d9cc470367280c0d9cb150367114c0d9c0ff036703340d9c1b304533124114c507079106ce16181b3916e06ce61e81b3834206ce0c381b3845206ce19581b383660a1e0a28c3084531164114c371045315ec62a41b3849e06ce16481b3927e06ce11981b3856e0d520a1c187042104be628812f84b204be14b812f8536114a00fcc51003d008e61d8023830e008e52b80238422311a00fc381003f30f445b401d98a2007600e801f9866233200ec0a3003b12e400ecc3b003b312c00ecc51003b090c00ec2c3003b007c00ec01d00471bc4011c6e900471134011c4230047129c011c9ff0047311c011cc490047006c011c64f0047199c011c271004715ec62a401d98a20076466801d8146007625c801d98a2007661d801d803a008e61880238062008e0c780238356008e45b8023987a008e2838374803b028c00ec4b9003b314400ec2c3003b208c00ec1a7003b090c00ec21f003b11d400ecc3f003b0bfc00ecc49003b10a400ec143003b0c7c00ec011003b018400ec01d0047311c011ca0300472c54011c023025f00e4097c3cb025f107c097c96f025f16d4097c177025f0ab4097c4c1025f04c4097c12f0367114c0d9c22f036715ec0d9c2990367092414340239876008e62880238486008e2488023987a008e10f8023804606ce0d581b38a0e0dd2011c0fb0047008c0d9c823036731440d9c18d036708a40d9c1770367))) (q (ReplayFast.packedGroup 6 0x3164022ca9f089900d67528035837e00d61ce80359d6200d67658035874200d628280359e7200d66188035986600d606080359bee00d60ed803598aa00d626d8035814600d6075803585f200d6121803594ae00d65228035979e00d6136803582aa00d60a98035988e00d606780358c9e00d62988035891e00d60208035816200d616680359c5600d60f38035806a011620a8045829a0116169804586aa01161a280458a2601161b780458212011674a8045a022011609e80459d5a011608b804580b2409a021cea5008706fc021c39d00873ac4021c5270087061c021ced700870ef4021c49500873cf4021c00d00870f74021c21900870f8c021c18f008730c4021c18d0087093c021cc3300870304021cdf70087312c021c4db0087426c021c0a30087043c021c339008701c4021c51300873a54021cead00873b34021c53d00871414021c4e700873ce4021c3f100870f64021c43b008703fc021c123008738ac021c15100870b44021c04500870b94021cc4700873fe4021c38f0087103c021c54100873cd4021c3d500870854021c40b008705c4021c3ef008711ec021c53f0087146c021cfef00870bd4021d00500874084021c125008705e4021cfe10087021c021c50900870254021c1370087029c021c2cd0087071c021c5a70087168c021c1ad00870ba4021c9fb00872a8c021d0290087147c021c33b008703b402141379d7e04de09b8392812b2c4404ac99b012b08fc04ac1ad012b029c04ac0cf059901160df80459866011606080459bee0116087804580e201160c780459862011609180459c5601160a8804585a201167528045873a011675880458a4e01160c380459dae01161de8045892a011679e804587ba011619c80458a26011674a80459d5a011676680458a7a0116273804587e2011621d80458a0a011679c804587b201160068045843201161f180459896011626d8045a1360116247804580820116015804583ce01160db804586aa011624480459d8e01161c780458a82011679a804587aa011610a804582e2011623d80459fe601162068045808a02560aa809582a60256205809587de025629f80959fde0256805809585ea02560538095859a02560e380958b4e02560d6809584b602562858095894a025604a816b8ab605ae808816ba04e05b2091c6f1024709a42584045986601160208045814601160dc8045808a048e00281238de212c207fcc3301ff0be407fc24301ff295c07fc15501ff054c07fcc4701ff123c07fc04101ff02c407fc03501ff079c07fc0bf01ff0a7c07fc34501ff0d5407fc35701ff082416f409398a2024e62a80939866024e1278093928e024e4a88093927e024e09780939876024e05180938382024e14680938776024e1ac809389fe024e0c680938322024e6188093812603fe0b280ff885203fe20c80ff884e03fe62480ff882a03fe26180ff988e03fe14e80b081270684049c93f01272544049c9470127093c049cc3301273154049cc4b01273144049c0a30127048c049c16b01272f34049cbb101270a64049c24901270724049c15d012703fc049cc470127096c049c48f01270104049c0930a1505ae619816b98a205ae229816b872205ae086816b988e05ae020816b83ce05ae14a816b86aa05ae058816b853a05ae2a68298824724fc091c947024703ac091cbcf02471214091415d88a2057629481378fa613e2086cb07021b2c44086412f987604be625812f814604be61c812f872e04be0f9812f879204be0c3812f842204be212812f870204be618812f989204be0d5812f988e04be28b812f93f604be0d0812f94ae04be218812f835a04be1aa812f819a0ada005c93f00172544005c94700173144005c8b700170304005cc3b0017028c005c4a9001706fc005cc550017312c005c4db001708ac005c4090017426c005d0f500173cb4005c22f001703e4005cbd500172f24005c1dd00170704005c3bb00170d64005c4ff001730e4005ced700170644005cc3f00173db4005cc310017120c005c4ef001743fc005c3a500170b2c005c12300170924005cbe900170a64005c165001710a4005c4190017109c005c25700170ed4005c4b10017409c005c1390017311c005cffb001714c4005ce2b00170ccc005412398aa048e0e484ce821b14a4079c249053102b661980ad891e02b602080ad894602b614a81e68137314404dcc3d116d006e2c6801a80a70d9c056401f8dd2007e3778458803b233400ecc33003b070400ec255003b13fc00ec18d003b30e400ecc31003b23f400ec21f003b05dc00ec439003b04dc00ec4c1003b2d0c00ec7b3003b0a6400ec2490705006e628801b8036007661988cc8037006c00ecc4b003b12e400ecc3b003b314400ec2c3003b007400fcc39003f33dc00fc8fd003f30fc00fc01f00a7014c04dc22f013715a404dc5190137158404dc09b01e7311c079ca0301e72c54079c3e501e7114c079c94901e730f4079c24b01e70984079c14301e73154079cc0101e70cf4079c50701e72d14079c02f1891026e029809b8ac2026e25c809b9876026e28c809b8a2e026e2b4809b8ad6026e117809b803e026e00d809b803a026e61c809b91fa026e7b7809b9e5a026e76b809b8dde026e61f809ba1fe026e67b809b98a2026e161809b8456026e87a809b8146) (q (ReplayFast.packedGroup 6 0x3ae02180eb87de03ae3d880eb8a7e03ae23080eb9fde03ae06880eba00a03ae05f80eba04203ae07b80eb824a03ae02580eb87ae03ae7ef83d2819f30cc067c48f019f010426640938486024e7528093837e024e1ce80939d62024e61980938182024e6fb809383b6024e715809385a6024e28980939d2a024e75680939d9a024e13080939eda024e61c80939db2024e1cb809383e6024e1088093849a024e09d80938742024e6188093988e024e1ba80939892024e81380938a0a024e4fd809392ce024e79c80938796024e21880939622024e1aa809383f2024e0048093817a024e2388093a022024e1cf8093822e024e0578150808b3d1c022cc33008b0304022cdf7008b076c022c1bf008b0e74022ceb1008b149c022cc3b008b028c022c4a9008b312c022c4db008b426c022cfa5008b3144022cf2d008b0034022c1ab008b0634022c18f008b061c022cc31008b30e4022ced7008b0ef4022c495008b3cf4022c3dd008b0864022c3e3008b024c022cc3f008b3db4022c91d008b13bc022c8fd008b0fac022c01f008b3b2c022c459008b0fc4022ce2b008b0e84022c15b008b1c94022c43b008b0b4c022c505008b087c022c513008b3ce4022c439008b3a54022c3d9008b1ec4022cead008b0fa4022c045019f1264067c171019f1284067c3ef019f11ec067c021019f14fc067cff3019f0544067cfef019f1034067c2d1019f402c067c2e7012b0cd417a40939f4a024e0df8093873a024e75880938a4e024e0c380939dae024e1de8093892a024e79e8093801a024e7a3809387ba024e10c809387c6024e61c8093831e024e6188093831a024e61980938182024e6fb80939896024e26d8093a136024e0518093821e024e19c809380e2024e28980939d2a024e75680939d9a024e29e80938a0a024e27380939e72024e1f8809387b2024e21d8093807e024e00f809381260256715809591fa02560a880959ede0256168809587d20256172809582e202561c7809588f602562a080959fe6025679a8095881a02561ea8095881602561f780958a7e02567f78095a016025617a8095870a02560ec8095839602561738095818a025675f80958912025611f8095859a02563ee8095829202562d68095888202565888095988e02567fd8095866e0136802804d82f201368108124807f30cc01fc2f1007f247401fc2d9007f01b401fc03f009b02fc026c1d5009b1434026c04d01e9024e61980938146024e00f809388b2024e0ad8093861a024e05f808781e2021e17e808783aa0ac202bcc5100af22dc02bcf4700af30cc02bc0c100af37dc02bcc3b00af028c02bc4a900af06fc02bcc5500af136c02bc22b00af102402bcfa500af3cb402bc1c100af0a3402bc25500af0eec02bc4ff00af063402bc19100af0dc402bcc3900af30fc02bcc3100af120c02bc01f00af23f402bce2b00af116402bc15b00af1c9402bc21f00af10e402bc7b100af011402bc1b900af106401a40459dae011661c8045a1ea011602180458596011687f83a4806b050401ac1b9006b015c14c400b98a2002e45b800b9e8e002e04d800b9866002e060800b9bee002e25c800b9876002e051800b8952002e0df800b8036002e2bd800b98aa002e2c6800b9896002e26d800b8586002e115800b8812002e84d800b8b1e002e7d2800b9986002e86f800ba1ea002e796800b9d4a002e127800b928e002e4a8800b927e002e0058035825e00d640b8035904200d604980358ad600d628b80358a3200d62b08035a1fe00d62418035874a00d61658035806a01160d0804584c2011613b8045987e01162108045988e011652b8045808a021e76b80878086021e71580878dc2021e3788087857e021e2308087893e021e5f380878f66021e2388452808b145c022c24f008b312c022c7d5008b1184022c0cd008b06b4022c25b008b27ec022cc49008b01bc022c52d008b0e1c022c0bd008b0524022c4790735010e62380439eda010e1ce80439d62010e2938043987e010e27780439d96010e0e98043892a010e79e804387ba010e1f5804387e2010e21d804383b6010e16980438a26010e74a80439d5a010e763804383a2010e28280439e72010e1ec804387d2010e0b8804388f6010e28d8043801a010e1f0804387c6010e7fc8043881e010e24c804387de010e29f80439fde010e17a8043a00a010e1c28043a042010e0ec8043824a010e0e5804385ce010e168804382a2010e03880439c22010e70780438daa010e36682e8806b093c01acc33006b030401acdf7006b076c01acea5006b06fc01ac39d006b3ac401ac527006b30ec01ac0a3006b12a401acc55006b312c01ac4db006b426c01acf2d006b003401ac1ab006b063c01ac187006b30c401aced7006b0ef401ac495006b3cf401ac3dd006b086401ac3e3006b010c01acc3f006b3db401ac4ef006b0fac01acecb006b0fc401ac3a1006b10ec01ac505006b3ce401ac3d9006b0fa401ac171006b11ec01acff3006b103401ac035008b048c022ce2b008b0b4c022c513008b3a54022cead008b1264022c3ef008b14fc022cfef008b402c022c2f5008b0e14022c1d9008b072c022c2e7008b0b44022c151008b01c4022c0af008b3844022ce0f008b14c4022c2cd008b071c022c6d5008b1b34022c291008b1674022c0ed008b) (ReplayFast.packedGroup 6 0x4400e403f987a00fe619803f813e00fe48e803f86e200fe61f803f82c200fe151803f8a3200fe2b0803e803b310400ecc51003b314c00ec1c5003b30e400ec8b7003b30f400ec8c3003b30cc00ec09f003b06bc00ec01d03670eec0d9c261036714640d9c56103670a8c0d9c03f0367063c0d9c459036730c40d9c71b08e90076619801d838a007604f801d98a20076620801d98a6007661c801d967a00765a1801d968a0076624801d84860076461801d885200760d7801d987e007648e801d88b2007638d801d813a007618f801d98620076034801d8af600765c7801d803a06ce11781b388a606ce5d881b2838b314c0e2c587038b31040e2cc3b038b314446141219dae048661c812185ca04820dccc390373116c0dcccd308bd014661f8051987a01461308050836705fc15641af98aa06be2bd8c52829f30e40a7c747029d066e0c382528017002c0cdcc510337161c629416b85e204de22c8cf28017314c005c58f0017002c09bcc41119504c661d8131833604c628b82c6812b054404ac3ef012b0b4404ac53f012b0b9c04acfef012904be1f783ae825b1644629411d802604761de811d892a04761ce811d878a0476169811d8a26047674a811d9d660476765811d87420476282811d9e7e04766fb811d823a04b60a8812d85a204b6757812d9d8e04b61c7812d8a8204b679d812d87be04b61f5812d87e204b621d812d986604b6173812d839604b679b812d87b604b61f4812d82e204b623d812d82da04b629f812d87de04b60f1812d87aa04b611d812d81823d12091c3ff02470894091c3f72035045e61c8117849e045e0c7812c8017002c08bcc41022f163c62941098a620a42011cf6d00470e74011ceb10047149c011cc3f004713bc011cecb0047074c011c49500473cf4011c3dd00470fac011c3f1004710ec011c0450047144c011ce9500473ab4011cec700470744011c50500473ce4011c3d900470fa4011c171004711ec011cff300474024011c00d00470f84011c3e30047103c011cc4b0047136c011d09b00471264011c3ef004714fc011cfef00470bd4011d00500470e14011d02100470764011c12500470f5c011c1cb00474004011c2e700473fa4011c2d100470ccc011c02302a103c675280f1837e03c61ce80f19d6203c629380f1877a03c624a80f19e7a03c66fb80f1986603c606080f183b603c616980f18a2603c674a80f19d5a03c676680f1874203c628280f19e7203c61ef80f187d603c61f880f1887603c600680f1843203c61f180f181e204262028109804204261b284ac820330cc080c39102030d4c266400b801604062c38c5281ef060c22b40eda02603b680880ed86ce03b61b480ed86be06ba005c00b18a503461698512819f141c067c501076502ee22180bb999e107a04dc36502d9026624780988037311c00dcc5100372c1c00d4099891a079a02fcb1109f1015e62888b6808b076c2aa4033986600ce06782a2803f00cc04c401b88a6006e09884468023056c22c400b98a2002e466800b9d4a002e04d800b837e002e1ce800b9d62002e293800b8972002e61d800b8146002e254800b8036002e2bd800b98aa002e2c6800b9896002e26d800b98a2002e161800b8456002e204800ba136002e2c7800b9f4a002e661800ba1be002e87a800b9e5a002e006800b9866002e6fb800b8182002e0ed800b916e002e7a3800b8016004602b8011845e00462b580118a2e004628c80118ac2004687f8011890600461d2801185960046022801186e20046130801184ee004600f8011987e00467b680119c5600461f0801185a600461f180118a26004674a80119d5a0046766801183a6004624a80119e7a00461ee801187d600461f8801188760046008805f91fa017e61c805f9db2017e1cb805f83e6017e049805f8422017e126805f8742017e618805f988e017e7fc805f8792017e116805f8a0a017e207805f9892017e813805f823e017e79c805f93f6017e707805f87b2017e218805f80e2017e1aa805f82a2017e05e805f85a2017e808852080233e94008c26100233db4008cea5002306fc008c39d00233ac4008c527002330cc008c0c1002337dc008c1db00230dc4008c01f002338ac008c2d30023144c008ce9500233ab4008cecd0023074c008c49500233cf4008c3dd00230fac008c3f1002310ec008c00d00230f84008c3e3002330fc008c1a10023312c008c4db0023426c008c0a300231164008c15b00231c94008c0bb0023090c008c31f0023004402fc14100bf01a402fc09300bf033c02fcc4700bf03ac02fced700bf089c02fc37700bf04ec02fc05f01a3088c068c37501a330c4068cc4901a3259c068c9fb01a30f2c068c43101a32c1c068cb1101a306dc068c35501a30a04068c46101a30334068c0d101db0404076c16901db315c076c1c501db1294076c44b01db0db423140eb9eda03ae1ce80eb9d6203ae61980eb818203ae6fb80eb83b603ae71580eb85a603ae28980eb9d2a03ae75680eb9d9a03ae61f80eb89de03ae76380eb83a203ae28280eb9e7203ae1ec80eb87d203ae0b880eb88f603ae29380eb83a603ae24a80eb9e7a03ae1ee80eb87d603ae1f880eb887603ae62380eb8a3603ae7fc80eb801a03ae1f080eb87c603ae7f980eb881a03ae62580eb89b603ae84d80eb8932))))) (q (q (q (ReplayFast.packedGroup 6 0x48c013c067004f0f3c013c42b004f101c013d0a1004f1454013d09f004f086c013c52f004f0fe4013d029004f18a4013c45d004f0df4013c027007f079c01fc2bd007f0ad41aa4035987a00d61308035986600d61ad8035861a00d620a80868067314c019c033006b16346254033988200ce0d7803398a600ce00d8033802200ce6288033918600ce00e803388b200ce0ad8033916e00ce61e8033986600ce04f80338e3600ce0198035987e00d61308035809e00d60d580358ad600d60c681a880673104019c1af0067314c019c01b00670044019cc51006700d4019c8c300670074019c45900671c6c019c7250067056c019c8b7006730f4019c1bf00673d1c019cf2d00673a94019d0ff006730cc019c09f006743d4019c22b00673e94019ced7006730e4019c03f0067437c019c57b00671634019c02f00671024019cc3100670e94019c21f0067053c019c17700670634019c76300670704019c2a3006700cc057c46f015f1464057c56b015f0684057c261015f03ac165403f82b600fe628803f916e00fe61e803f918600fe619803f813e00fe61c803f807e02be62480af93fe02be05780cf831a033e15180cf8202033e5ce80cf819e03c618b8c30815f0d04057c44f013b15ac04ec091186100fe628803f82b600fe121803f8e3600fe45b803f987a00fe461803f986600fe61c803f885200fe04e803f82be00fe618803f831a00fe3b1803f837200fe0e0803f854600fe140803f845e00fe0808300806b3104465401b9882006e628801b9876230a008c0110037161c629401198820046008801b98a22332009c49318a1004662980118b0e004662980118022004e2c68c4a802343d4008cc51002330cc008c1c50023027c008cc53002343fc008cdf7002306bc008c22b00233e94008cc4100233b5c008cc390023136c008c0110027437c009c57b00271634009c4090027426c009c3a50027006c009c90900272414009c8fd00271f74009ce2b00273cb4009cc3f00273dbc009cebf00270034009c10f0027004c01ac3c5006b0ef401ac2d3006b125401ac513006b3cf401ac017006b0fb401ac3e3006b232c01ac8b7006b3a9401acc3d006b3d1c01aceb1006b030401ac04f006b06fc01ac4a9006b0f7401acecb006b01c401ac517006b3a5401ac483006b0fac01ac3a1006b054401acead006b0b2c01ac3f1006b141401ac2d1006b3b1c01ac43b006b3ce401ac2e7006b0e3c01ac3d9006b072c01ac541006b0fa401ac1d9006b3cdc01ac171006b0e1401ac3d5006b11ec01ac1e3006b3fcc01ac3ef006b10340ca401d924a00fa00dcc510037071400dcc53003706bc00dcc410037006c00ec15b003b0d7400ec459003b22dc01f401b98a2006e619801b838a006e04f801b98a6006e0d7801b9882006e00e801b916e006e61e801b807e006e22c801b8e36006e00d8035809e00d6130803586b600d628c80358ad600d61518035882a00d61bc803581f600d617e81ba8037314c00dc1c5003730cc00dc09f003730e400dc0110037002c00dc1af0037007400dcc510037310400dc8cb003722dc00dcc3d003700bc00dcc310037087c00dcfa500373d1c00dcf2d00373b5c00dcea5003706fc00dc39d00373ac400dc52700370ef400dc49500373cf400dc3dd003737dc00dc0c10037076c00dc03f0037116400dc71b003738ac00dc2d30037144c00dce9500373ab400dcecd00370e8400dc4e700370fc400dc43b0037141400dcf3900370f6400dc00d0037086400dc3e300371c9400dc243003712a400dd0ff003743d400dc22b003715ec00dc40900370e9400dc58d0037426c00dd0df0037136c00dc4c1003730fc00dcf6d0037126400dc4ef00370fa400dc3ef003705c400dc53f003711ec00dcff30037103400dc0350037145c00dc519003715ac00dc4830037050400dc2cb003702bc00dc01b01e32d24078c12b01e33124078d02901e300e407840af826a02be59f80afa02602be814816c806b30cc01ac09f006b30e401acc41006b232c01ac8b7006b30f401ac02f006b30c401ac21f006b08f401ac3b1006b00d4057c18d015f10a4057c419015f109c057cc49015f0df4243401b873a006e758801b8a4e006e1de801b892a006e79e801b801a006e1ee801b8432006e1f1801b9bee006e619801b8182006e0ed801b85a6006e289801b9d2a006e756801b9d9a006e1d0801b89ce006e1f8801b8876006e282801b9e72006e1ec801b87d2006e0b8801b88f6006e7f9801b881a006e7f7801ba016006e618801b813e006e117801b8a2e006e28c801b8906006e165801b85ea006e1c2801b83b2006e0e5801b85ce006e168801b82a2006e038801b815e006e010801b8212006e088801b873e006e250801b8072006e0a5801b988e006e4b6801a806b30fc01ace2b006b30cc01acc41006b22dc01acc3d006b030401ac8cb006b12a401ac1bf006b3d1c01acea5006b3cb401acdf7006b3e9401aced7006b30e401ac3b1006b063401ac191006b00d40d9c4390367120c0d9c7b10367010c165402f986600be04f802f831e00be018802f859e00be26582a2803b314400ecc411185004626080119882004661c8011968a0046624801180220076283802e80233104008c1af0023314c008c1c500233144008c8c3002322dc008c03f0023) (q (ReplayFast.packedGroup 6 0x8684d8021803a00862bd802199860086009802189b6008687a80219866008604f80219bee0086060802183b6008686f802199ee0086115802180aa008628c80218ac2008613b8021a1fe00860d180218562008629d8021817e008620a80218042019e0f880678a26019e74a80679d5a019e7638067871e019e2a080679e6a019e1ea8067842a019e0b8806788f6019e033808786ae021e1758087810e0246808809188c602461cc80918582024655280919ede0246184809183c60246814812e810f0d84043c36f010f0dac043cc49010f011c043c2a1010f05540a04067a136019e76b80679872019e0ae80678932019e5fc806787de019e18480678a7e019e6248067a052026a02ac04f00ab03cc0ae40519882014609680518022254201ac03506f50136620804d98a2230a01fcc41007f314c01fcc3b007f161c01fcc51118500f6625803d953e00f64fb824a806700cc01ecc41007b314c01ec587007b31444664033806600f6625803d8b1a314a01dc469061500ce6208033806600ee45b803b98a200ee2c38c52806700cc01dcc510077161c6294033987200ce6208033825a00ce0088033903a00ce61e8033986600ce00f8033849e00ce019803b807600f601e803f979200fe5ea803f807e0136623804d891e0136020804d884201360f3804d832201361aa804d98a60136619804d845e013604f804d998601361ac804d851a013614a804d8162013614e804d883201362a68298807f30cc01fc22f007f30f401fc04f007f027c01fcc53007f08bc01fc12d007f002c01fccc3007f15ec01fc257007f024401fc2c7007f099c01fc18d007f00fc026c249053100fe618803f987e00fe48e803f904200fe67b803f88a200fe141803f8fa200fe3dc803f954600fe54f803f868600fe070803f806e00fe061803f8a6e09c201ecc41118500ee019803b90ce00ee620803b8e3600ee715803b82b600ee00f803b89b600ee629803b986600ee117803b987a00ee027803b9e5a00ee04f803b987200ee620803b825a00ee008803b903a00ee060803b837e00ee7a3803b9bee00ee752803b904600ee86f803b904200ee40b803b849e00ee7d2803b9dae00ee115803b8b0e00ee2bd803b8b1a00ee87a803b881200ee84d803b895200ee163803b851a00ee0c8803b815a00ee241803b8086105a019cc41006730ec46140279866009e01d8027807a009e05084de803f315400fc57b18a5006e02080988023004400dc58718a500561aa8015801205fa008cc510023150c008c011002b161c62940119866004600d8011813e004687a801198a200466fb8011802200560d78015845600567d280159882005676b801598720056005801598a6005687f8015806600564848015920a005647e80159c5600567968015987e00567b78015801a00560878015878a005616980158a26005600b80159196005645b80159d4a005661e80159e8e00560df8015895200567588015818200561308015809e00561f080159d2a0056293801580e200560d58015845e00562b480158a2e005628c80158ac200562b5801587c600567568015877a00560a88015831a00560c78015828600567668015892a005616880159862005620480158742005679e801585ca00561d280158a0a00561ee8015871e005679c801587d600562a0801587b200561f880159e6a00561f48015887600561ea801582e200560f1801588f600561f780159fe6005629f8015881a00567f78015a016005601a801582b200560aa801582a600566258015a136005626d8015804e005624180158596005686f801580a2005628080158a0e005627b8015803e0056175801580560056624801593fe0056314801586fa005622e801583ce005614f801586aa005607a8015841a0056231801585aa005600a803f80aa00fe081803f98ae00fe14e803f86da00fe1d68c46804f312c013c4db004f426c013c3e9004f05c4013c47b004f3b5c013c2e5004f0e3c013c541004f3cd4013c3d5004f078c013c3ef004f14fc013cfef004f30e4013c2f5004f0e14013c1d9004f072c013c2e7004f3afc013cebd004f08fc013c20b004f0814013c05f004f311c013cffb004f0cb4026401f9866007e04f801f987a007e254801f8906007e7b7801f9e8e007e796801f9dae007e715801f987e007e087801f878a007e169801f8a26007e00b801f9d4a007e758801f8a4e007e1de801f892a007e79e801f87ba007e1f5801f87e2007e21d801f837e007e74a801f9d5a007e766801f8742007e282801f9e72007e1ec801f87d2007e0b8801f88f6007e7f9801f9bee007e060801f80e2007e0a8801f85a2007e172801f871e007e2a0801f9e6a007e1ea801f83c6007e1f7801f8a7e007e7f7801fa016007e006801f87c2007e1f1801f881a007e130801f8356007e0c7801f9862007e0c6801f809e007e117801f98a2007e61c801f8016007e028801f8a02007e283801f89ee007e175801f8056007e2ad801f89ea007e013801f9616007e0f5801f8882007e13c801f988e007e4be801f8082007e00f82a4804f407c013c1ab004f0634013c4a9004f3a94013cf6f004f30fc013cf2d004f3b5c013cc39004f08fc013c2e7004f072c013c1d9004f0e14013c2f5004f05bc013c3b9004f05d4013d007004f4074013d017004f) (ReplayFast.packedGroup 6 0x30e4001cc41000704b4001c01100072074001c03f0007027c001c04d000712a4001c82300071634001d09b000708ac001c57b00071024001cfa500073b5c001cea5000706fc001c39d00073ac4001c52700070ef4001c49500073cb4001cf3d00070efc001c01f0007015c001cf4700070f74001c21900070f8c001cc510007295c001c4db000743d4001c0c1000737dc001d0df00072084001c81700073fe4001c003000b0dec002c253000b06ac002cc3f000b3db4002c517000b1464002c265000b13bc002c045000b0fac002d0ff000b120c002cecb000b144c002c3f1000b0e94002c3a1000b3a54002c43b000b0b2c002c505000b3ab4002c40f000b010c002cf39000b1264002ce2b000b0f64002c3ef000b0a84002c3e9000b14fc002cc49000b40a4002c171000b11ec002c51b000b05b4002c08700a5000e7fc800398a2000e52b8003825a000e028800384ae000e61980039872000e62080038022000e40e8003807e000e04f8003809a000e25480039046000e2c68003a136000e11580038af6000e2048003803e000e00e80039986000e7d280039dae000e7528003837e000e1ce80039d62000e2938003877a000e24a80039e5a000e79e8003877e000e019800380ae000e7a3800387ba000e10c800387c6000e009800389b6000e87a80038182000e6fb8003a1be000e4108003902e000e67b80038016000e0c88003831e000e24180039862000e00280038042000e28c800384ee000e87f8003874a000e16580038006015608780558672015603880558a26015674a80559d5a0156766805587420156282805589ce015679c805587e201561ec805588760156207805580aa022624480899d8e02261c780898a82022679a808987aa022610a808982e2022623d80898a360226043808980ce02266248089a05202261b38089a03e0226171808987fe022629f8089843a02261f7808988560226205808987f602261688089a03602260a88089829a022680280899c5602261668089838e02267f6808984d202262d383aa80cf30c4033ca5700cf00f4033c48b00cf259c033c62900cf0c24033c43d00cf2a8c01b40559dae015661c8055903a01567528055837e01561ce80559d6201562938055877a015624a80559e5a015679e8055877e015602b80559e8e01561ee8055843201561f180559bee015661980558182015619c80558a26015674a80559d5a0156766805587420156273805587e2015621d8055881e015628280559e7201561ec8055831e0156618805583220156628805594ae015601e8055849e01561e8805586aa01560f380558072015603380559ede01561f4805582e2015623d80558a3601560438055807601563118055868601561c6805580aa022606b8089806e022606d815680cf30cc033c03900cf3b5c033cc3900cf2074033cea500cf06fc033c39d00cf3ac4033c52700cf0ef4033c49500cf3cb4033cf3d00cf0efc033c05700cf3d1c033c3dd00cf0864033c3e300cf37dc033c0c100cf0ce4033c51300cf3a54033cead00cf3b34033c3a100cf139c033c3f100cf10ec033c40f00cf1414033cf3900cf0f64033c4ef00cf3b1c033c38f00cf1504033cf3500cf0f54033c21500cf05c4033c47b00cf146c033c067011300ec043c401010f0494043c3f7203d019e618806798a2019e52b8067807a019e31180678686019e1c6806780aa019e06b80678d7e019e0ab803680ab09a402acc5100ab051c02ac31500ab2ecc02ac99d08a500ee7a3803b9e5a00ee76b803b837e00ee1ce803b9d6200ee6fb803b986600ee060803b867200ee289803b9d2a00ee756803b9d9a00ee1d0803b8a0a00ee79c803b87b200ee61c803b9c5600ee01a803b82a200ee06c803b85a200ee158803b82f200ee0448fde80073fe4001d09b00073b5c001c39d00073ac4001c52700070ef4001c49500073cf4001c3bf00070f74001c21900070f8c001cc39000730fc001cf6d0007010c001c4ef00070114001c3eb000738ac001cecb0007144c001c3f100070a84001c26900070e84001ce95000710ec001cc49000740a4001c50500073ab4001c40f00073ce4001c49900070f64001c3ef00070fa4001c53f000705c4001c47b0007146c001cfef000705b4001c40100074014001c36700074084001c03b00070f44001c003032d0086027802182c200860d08021821a0152002cc39000b3104002c12d000b00fc002c18f000b30c4002ccc3000b007c002c033000b015c002cc51000b295c002c04d000b30cc002c09f000b002c002c391000b11e4002c4fd000b075c002c453000b0f44002c259000b2ecc002c021000b0684002c23d000b0ac4002c519000b02fc002c0b5000b1054002c00500cf051c033c0dd00cf0d0c033c06900cf18a423940219f4a008676b8021987200866208021825a00860088021903a00867528021837e00861ce80219d6200862938021877a008624a8021809a008679680219e7a00861df8021803e0086019802180ae00867a3802187ba008610c802187c6008601f80219046008623c802187a2008624480219d9600861d0802189ce00861f880218876008620780218a0a008679c802187b20086628802194ae00861c8802188a6008612c802183ae00862788021831e0086618802180a2008612b80218b1a))) (q (ReplayFast.packedGroup 6 0x144c007ce95001f3ab4007cec7001f0e3c007c541001f3cd4007c3d5001f0854007c171001f11ec007cff3001f4024007c087001f013c007c519001f043c007c071001f0c84007d09b001f027c007cc39001f38ac007c035001f0544007c155001f054c007c2d1001f05e4007c40b001f0ccc007c32d001f0fbc007c357001f14fc007c13d001f3fbc007c2f5001f003c013c1c7014d00860ad80218e360086250830c800b3e94002ced7000b30e4002cc41000b04b4002c011000b2074002cea5000b06fc002c39d000b3ac4002c527000b0ef4002c495000b0134002cf2d000b3cf4002c3bf000b093c002cc33000b208c002c003000b311c002c48f000b0104002c1e7000b00fc002c421000b0644002c355000b1224002cecb000b0e84002c505000b3ce4002c3df000b0864002c3e3000b3fec002c01f000b0694002cf47000b139c002c3f1000b10ec002c40f000b0f64002c57b000b330c002c3c3000b30c4002c321000b426c002c4db000b43d4002c0c1000b37dc002d0df000b08ac002cc3f000b3db4002c045000b0fa4002c513000b05c4002ce95000b11ec002cead000b3fcc002c499000b4024002c3ef000b021c002c53f000b3fbc002d005000b4084002c00500430084013c519004f43fc013c53b004f0bd4013c0ab004f008c013c385004f4004013ce2b004f0764013cfe9004f1444013c1cb004f3f84013c2e7004f0b44013c14d004f0b34013c1c7004f0324013c5a7004f168c013c315004f096c013c0e3004f142c013c303004f09fc013caa3004f4044013c309041d008640e8021849e00866198021891e0086020802183ce00862108021832200861aa8021813e00860b0802186b2008614a80218162008614e8021883200862a68298800b3104002cc39000b04b4002c011000b208c002c57b000b2074002c24f000b30cc002c003000b311c002c48f000b0104002c1e7000b00fc002c421000b0644002c355000b0c84002cffb000b0134002cf2d000b43d4002c0c1000b06fc002cdf7000b007c002cea5000b437c002cfa5000b3b5c002c22b000b056c002c71b000b009c002ce2b000b008c002d0ff0a75000e62980039882000e0968003803e000e019800380ae000e7a3800398a2000e52b80038026000e02680039e5a000e26d8003a1ea000e6198003807e000e04f80039872000e0088003903a000e0608003837e000e6fb80039d4a000e4118003a1be000e4108003902e000e67b8003849e000e7d280039dae000e11580038af6000e2c68003803a000e2048003a136000e254800380a2000e0018005831a00163e7800586f600161298005835600162108005987e001628b80058342001687f800589060016228800588c200161d2800597ce0016165800582fe001602180059862001671580058766001637380058722148a001c051000730cc001cc3900073104001c12d00070044001c81d000700fc001c09f00070134001c4a90007208c001c58d0007426c001c22b000715ec001c4090007007c001c01d000700cc001c05700073d1c001cc510007295c001c01300073cb4001c4db000743d4001c0c1000706fc001cdf700073a94001d0df00072084001c817000733dc001c24f00073e94001ced70007002c001c003000b039c002c00500430dec010c253004306ac010c4210043145c010c1a1004343fc010c48300430e94010c2cb0043010c010ce2b00432a1c010c3150043147c010c33100432674010c96b0043114c010cbf90a510016001800582ce0016628800594ae0016096800580a2001612b80059866001661c8005988200160088005903a001601f8005813e00160268005895200161158005904600162bd80058812001600f8005803a00162c680059986001601980058026001602b800589b6001687a8005a1be00164108005902e001667b8005849e00167d28005801600160c88005831e0016241800598620016010800592da001613b80058662001687f8005950e00165428005874a00166248005a05200161658005800a00ee247803b808200ee1d1803b803600ee015803b89b200ee0f0803b894a00ee13f803b89a600ee1a4803b870e00ee058803b81721372002cf47000b3cb4002ced7000b3a94002c1bf000b0e74002ceb1000b149c002c3bd000b1254002cf3d000b0f74002cdf7000b30cc002c0c1000b076c002ce2b000b0b4c002c513000b3a54002cead000b3b34002c3a1000b139c002c3f1000b10ec002c505000b3ce4002c3d9000b0644002c09f000b12a4002d09b000b0efc002c219000b0f8c002cc39000b3fe4002c043000b103c002c10f000b00d4002c071000b0554002c153000b0544002c2d1000b0b94002c38f000b1504002cf35000b0f54002c215000b102c002c171000b0fbc002c47b000b14fc002c51b000b0b8c002c087000b0d9c002c0ed000b0f44002c03b00f9000e628800394ae000e096800380a2000e12b80039866000e61c80039882000e0088003903a000e01f8003813e000e02680038952000e41180038b1a000e6618003803e000e12780038016000e0018005891e00161e1800588420016020800580ce00160c8800583ce00166248005836e0016246800587460016252800584fe001626c8005870e00161a4800580b200160308005808e02c2001cc330007) (q (ReplayFast.packedGroup 6 0xf4000c7eb00031fa4000c7e30003205c000c82100031f54000c45100031184000cbe700030004022cc31008b0d0c022c05f008b052c022c3cd008b2a8c022c6cd008b0c24022c241027d000602980018006000661d8001809e00066198001813e000662980018b0e00060218001825a00062bd800198aa00060c38001849a000602b8001987a00061c08001803a000602a8001835600060d08001804e0006026800182b6000622c80018faa0006230800186c600060a9800182aa000601980018a3200062b5800199860006032800187660006018800181ca000611b8001827e000627e800189e200060f7800181ea00061008001817a00060828001868a0006025800180920002013ce2b004f0134013cfa5004f314c013c587004f010c013c12d004f15ec013cc55004f000c013cc3b004f014c013c187004f0934013c04f004f30cc013c421004f311c013c057004f3d1c013cf2d004f0034013c09f004f30f4013c381004f3db4013c3e1004f0f8c013cff9004f3a94013c1bf004f0e74013ceb1004f149c013c0c1004f37dc013cc3f004f0114013c513004f3a54013cead004f3b34013c1d3004f1254013cf3d004f0f74013c3eb004f0fc4013c43b004f103c013d0f5004f08ac013c409004f43fc013c3a5004f437c013c131004f0604013c483004f0b2c013c58d004f312c013cc51004f295c013c1ab004f136c013d09b004f330c0134055809a01567d2805598a601562c380558086015609680558af6015662a80558006015661d805580a601560c38055849a01560278055986601562108055988e015602b80559e8e01567968055801a015604f8055987a01561c080559eda01561f0805587c601567fc80559d4a01560df8055873a015675880558a4e015606080559bee015661f8055808a015628980559d2a015675680559d9a01560e98055892a015679e805587ba01561f5805587e2015621d8055881e015687a8055845601562048055a1fe01561d28055a1be01560988055830201562418055859601562c6805598960156628805594ae01560d5805589b6015684d80559986015647f805591fa015671580278126009e76c802785da009e1cb80278792009e116802782b6009e61880279892009e8138027823e009e261802793f6009e18480279c1e009e54280278862009e138802786aa009e013805580a2015605e8055a0220472029cc5300a7161c029cc5100a7010c46540519d7e01461018ebc809f314c027c587009f010c027cc51119901362c78c528087314c021c58f188100fe804803f8a363fea01dc7d50077080c1194035839e1502019c19b187500b61ff83ce80570fc421d4029845a00a6263802c804f140c61840258006009661d8025830e0096117802584a600960128027804e00a662880298b0e314a013cc41004f30cc46640258b1e314a011c36702d9008603b802182fa135200fc069003f087c00fc09d063d004612f8c328007314c001c58f0005003e752800f9bee003e619800f9dae003e61c800f987a003e7a3800f8182003e0df80428007000c007c58718a5001607b850a8007000c002cc41000b3144466400380060016002800f8b0e314a002cc41000b30f4002cc51116d000e00180058b0e314a001c003000b312c002c58d18a5000e62980039872000e6208003825a000e0088003903a000e12780039866000e4118003800600166238005891e0016020800583ce001601f8005884200160c8800586aa00160be80058786001661880058056001619080059ff6001602680059e5a001687a800598a2001604f8005818200160df80059bee001600f80059d4a001686f800599ee00167d280059dae001611580058016001666180058af60016002800f85f2003e121800f8162003e0ad800f82aa003e0a9800f8552003e040800f852a003e14f800f804a003e7a3800f8c52003e11e800f8a32003e2b0800fa1fe003e07f800f8a76003e011800f9c56003e25a800f95121c0a002c03f000b3104002cc39000b04b4002c011000b208c002c57b000b330c002c81d000b093c002cc33000b000c002cc47000b123c002c041000b079c002c421000b0644002c355000b1224002c1b7000b05f4002c18d000b0f0c002cc31000b0c84002cffb000b0134002c01f000b136c002d0f5000b3144002c09f000b00cc002cea5000b437c002ccf7000b3e94002c22b000b002c002c1a5000b0014007c273001f013c007c54f001f1464007c56b001f43fc007c53b001f0084007c00f004f188c013c0270053039c014ca8700530c54014c3310053096c014c973005325ec26c40279866009e24780278082009e0f38027825a009e0058027804e00a66248029891600a65448029884600a6381802984b600a635f80298a1600a60148532804f30cc013c48f004f0104013c1e7004f06dc013c421004f0634013c3a3004f006c013c4a5004f09fc013c027006b0e1c01ac38b006b122c01aca89006b0c441b940279866009e099802780b2009e0308027808e128a007ced7001f06fc007c39d001f3ac4007c527001f0ef4007c495001f3cb4007cf3d001f0efc007cecb001f0e84007c505001f3ce4007c3df001f0864007c3e3001f3d1c007c4e7001f0fc4007c43b001f103c007c3d9001f37dc007cc33001f0304007c339001f) (ReplayFast.packedGroup 6 0x39615380e589a230fa071c3e901c70854071cf6d01c70f54071c1ff0781038661a80e18d7a09d206ed00701bb401406ec46d1fd1035e62580d7950e035a06cc58718a1035e62580d7949a0b7204ec2f1013b02a404ec19d013b042c04e40a1986a028605180a1814a0282067cc53019f30ec067c299019f08f4067c249057d03262c78c52818f30f4063c001018f30d4063cc3f018f0b84063c4eb018700641974095987e0256288809589de02567b68095878a02560688095802e025602980959d96025601080959e7e025674a80959d5a025676380958a8a025679d809587be02561f58095805602561df809587da02561f180959e6a02561ed809587d202562a980959fe602562068095807e025661e80959e8e0256060809589320256038809481270764049c1fb0a69024604880928177062461f40b989d6383a05ac459016b0dc411e40b1921202c648280af800230d2056c4e1033d02ae0f180ab863602ae7b780ab89a20a9a04dc2450135029e2878c52814330c4050c46b086502762648c3e81370e5461c4099988e026621e8099885e0266188809980720c72032cc4700cb0d3c032409388ce08c2048c7bd040d022622c8d02807f3fcc01f408185e202064928081923a02061378c3c80ff30cc03fc001118101f60f2807d83ce01f603f835480df30e4037c17b048d019e063826a80cb02ec623405d98720176039805c80ab14ec02a40618812015202fd02102410176257824680b312a402cc35500b3135c0a44055825a08aa029cecb005d013e1a981e4809b05bc1dc404b9d8e012e172804b8912012e0da82a68093314445b404588060972017c527005d009e2938026802f005c7584043873a3ac201dc151030900ce0b9843a805f074c24a4027877a1252012c1d10a0900861d08504803f045461a401d849e00ea00ac05d0041002e1bd8c3a800704dc62040018002000e62880038b0e314a000c001000730f4001c04f000730cc001c0430007000c005c033001714e402b400198a60006000800b8b1a312a000c003000330ec000c04f000330cc000c09f00030e04000cc3f0003010c000cc530003007c000c00b000304ec000c8ff000300cc000c001002b15a400ac30f002b013400ac12d002b1c6c00ac459002b247400ac57b18a9002e00f800b8006002e027800b9866002e00580158066005662980159876005604f8015830e0056155801598a200562b48015835600560008015808600566248015802a0076127801d9046007608b801d86ea0076618801d80820076623801d93fa00760a2801d848600762c68c4a802b314c00ac015003b16346254015809a0056012801598a600560058015809e005661d8015808600560138015803a0056096801588b200566248015803e00566198015813e00560018015830e0056155801598a2005600080158e3600560d38014804f314c013c57b18a90096624802598a6009601280278b1a312a012c003004b30ec012c043004b013c012cc33004b027c012c381004b30fc012c8fd0029007e61d801f809e007e619801f813e007e001801f98a6007e019801f8ad2007e1c0801f987e007e000801f809a007e021801f825a007e0ad801f803e00960128027861e009e22c8027923a009e2bd8c54804b30ec012c04f004b30cc012cc53004b04b4012c043004b0004012c01f004b0564012cc4b004b056c012c04d004b3124012c025004f0074013c459004f208c00a402598a600962bd8c54803f013c00fcc33003f30ec00fc09f003f000c00fc381003f30fc00fc043003f23f400fc01f004b01bc093401f8006007e61d801f809e007e619801f813e007e1c0801f987e007e021801f91fa007e0ac801f9896007e6248015800200564ff80159876005602780159866005604f8015800600560058015830e00566298015855600566288015806600562b480158a020056283801583e60056108801583ca00566188015988e005652b81448017002c00acc51002b161c629400b8086232a000cc3b0003013c000cc330003027c000c04d0003010c000c0250003000c000c12d0003002c000cc530003161c000c58d0003330c000c57b00033144000cc4b00033154000c0530003061c000c01d00030934000c033000306ac000c421000315ac000c1a10003311c000c0570003295c000cc3d00030e04000cc3f00030154000c001002b1c6c00ac2a1002b116400acc49002b01bc00ac3c9002b1f5400ac461002b1afc00ac6e7002b0e9c00ac3b5002b0cfc00ac32306610006096800198a600062bd800198aa00062c38001804a00060018001987600060298001830e00061268001809e000661980018842000662380018b1a0006625800198a2000652b800180260006021800180ae000661e8001813e00060988001835600060058001804e00060008015827600561ba8015805e005600f801598920056618801593f600561be8015802a10c2000c02700030154000c0530003000c000cc3b0003013c000cc330003027c000cc530003161c000c043000304b4000c57b00033154000c0250003061c000c24d00031084000cc470003015c000cc3d00030e04000cc3f00031634000cc4b00033144000ca570003004c000c1ab00030684000c033000315ac000c01d00030134000c00b0003056c000c4590003)))) (q (q (ReplayFast.packedGroup 6 0x3cf4009c0d100270f74009ce9500270fac009cead00270fcc009cec700270094009cf3900270f64009c3e9002700cc009c40f0027004c016c059005b0d9c016c411005b43fc016c055005b00b4022c455008b01f417b402d9ff200b6623802d92a200b6003802d81fa00b6625802d816200b6000802d898a00b6814802d986a00b626d802da13600b640b802d904200b635c802d8d8600b61db802d9fe200b6804802da03e00b60168045808a019e8508067880e019e1948067a036019e80280679fda019e2a980678b1e3e92009cc3f002700f4009c001002730d4009c269002730ec009cc4b00270294009c49d002730c4009ca87002701f4009c4ab00270bdc009c0e900272ecc009ca9900270d3c009c6b900271b0c009c30500270c54009c45300271124009c0e700272674033400f92a2003e003800f81fa003e625800f8162003e000800f898a003e624800f8206003e614800f986a003e07f800f98a6003e25e800f801e004e61f8013923a004e009809582ca0256543809580fa025617b809585f60256209809584920a6203ec00100fb30d403ecc3b00fb188c03ec7d100fb1b8c03ecc3100fb118403ec18f00fb029403ec1a10355004e4a8801381fa004e62580138162004e000801381fe004e08180139852004e00d80138846004e226801381ee004e18c8c30801f2544007c007001f03f4007cc4b001f02c4007c001001f1314007cc49001f30d4007c0ff001f30ec007c103001f12f4007c319001f30c4007c623001f10cc007c165001f0a64007c54f001f1544007c8b7001f30f4007c3bb001f0bcc007c261001f02a4007c19d001f0644007c3d1001f105411040078206001e0518007820a001e003800f845e003e43d800f916e003e61e800f8776003e051800f820a003e629800f800e003e43d800f8162003e4a8800f81fa003e625800f8206003e614800f8af6003e62a800f916e003e61e800f9986003e000800f986a003e07c800f845e003e00d800f987e003e48e800f819a003e0b2800f8dbe033a003cc53000f161c003c81d000f3a94003c0f3000f3cb4003c103000f22dc003c001000f38a4003cc35000f0404003cdf7000f30f4003c1bf000f0414003c823000f2544003c0ff000f006c003c0fd000f314c003c93f000f028c003c099000f0354003c109000f0984003cc4b000f3154003c4db000f0324003cfa5000f426c003c1a1000f02c4003c0ef000f1b7c003c461000f1f54003ced7000f0254003d0ff000f30a4003c269000f0184003d0df000f205c003c821000f093c003d0f5000f0e94003c007001f0104007c48f001f1084007c055001f01f40854007987e001e62380078026001e1408007801e001e00384ec81df0354077cc5501df040c077c8b701df30f4077c93f01df03cc077c10501df03f4077cc4b01df30a4077c01b01df2544077c0b101df03bc066410b8002042e61a810b8146042e625810b9852042e0c7810b84ee042e618810b8962042e0b2810b8dbe033a084cc4b021330a4084c001021330d4084cc55021309a4084c0a30213093c084c0fb021306ac084c18f021330c4084c6670213193c084c4b7021306b4084c271021312ec084cbb30213096c084c5870213115c084cc490213114c084c183021312f411c40d58af6314a066c44d019b108c066c001019b028c066cc4b019b0ed4066c0f7019b0354066c49b019b0334084cc3102131f44084c18f02131184084c261035503be12780ef903a03be07f80ef81fa03be62580ef98a603be4a880ef820603be61480ef803603be2c380ef81e603be00080ef986a03be45b80ef987a03be49f80ef820a03be05180ef816203be33380ef81de04266188109876604260c78109878604261c8810983560426623810988a604260d0810984c204262bd810998aa04260098109893e042622881098a5204263e781098fa61102082cc3b01e5040e62881038b0e314a07ec58d18a502660be809984c606aa00dc0b10037093c00dc8230037207400dc951003703fc00dc0d90037341c00dc93f00372f3c00dc8b7003730f400dc0f3003730ec00dc001003703f400dcc490037314c00dcc3500370be400dc57b0037163400dcc550037312c00dca570037291400dca4f0037311c00dc48f0037108400dc01500370f0c00dc01b01330b1404cc18d013330c404cc1830133188c04cc45701330264081caad01ed03f607980fd800203f661a80fd81b203f65e780fd927e03f668380fd92a203f605880fd98a603f631680fd8af603f62c680fd989603f607e81039512040e55881038936040e21a81038506040e08d84fa81fb30d407ec62d020502666258099986a0266618809981fa02660818099950202666248099828e026625b80998746026617b809981b60262081cc4b020730d4081ca8901f9040646680d881ff03fc080cc510203161c62940ff9866233207dcc3b01f7145c07dc191051502e605c8e1081e7230c06c40f181e603c207bca9901ef2ad408c40f38c460fd2078c06901e3188c1164051891201460288c3880473124011d029004503b679680ed87fa3caa075c4790195019613e8064815b311c056c6bf015b1b1c056c27d015b0194056c4b70159036606c8c5281cf178427440e583b6039606880e59d2a039675680e59d8e039617280e583fe) (q (ReplayFast.packedGroup 6 0x15c033cc3d00cf01f40e14035806a019e483802e8077079401dc08503dd00d661a803598a600d601d803584c200d201dcc35007701fc01dc09f00770a4c0c3403580ce00d62c38c50806730f4019c0bb00670524019c3550067022c019c1a30067034c019c08303d100be019802f987a00be130837e8047061c011c24f00470014011c1e5004707bc011c07b0047012c1aa4017878a005e0688017802e008e03880238076008e75680239d9a008e153802385ca008e01280239e72008e1ec8023818a008e01a80239e6a008e1ea8023842a008e2a98023805e008e79e802387ba008e10b80238056008e0288023804602260e6809280fb12040754067987a019e00088b080c33fbc06e405f813e0282008c0111875017604d8c38805300a461c404f916e3102025c05b00b901160448c40807b15ec629403783b6155a019c8b701b100b646580d880370e4402740139876004e1308496801f23fc007c8fb015d001e003800f98660402003c0f3000f0004003cc35000f001c007c71b001f312c007c58d18a5001e0008007986a001e61d8007800e003e62a800f825a003e002800f8162003e06c800f801e004e62980138b1a004e2c780138b0e004e6258013916e004e22c8013950e004e540801385e2004e48e801386e2004e61f80138026006e1a5801b8356006e05a801b81f6006e0c6801b8326006e0c7801b845e006e28c801b8ac2006e618801b865e006e16d801b8c46006e275801b8872006e17b801b8122006e327801b896e006e094801b89f60d42009cc3f00270bc4009cc3d00270004009cc35002730ec009c0b10027028c009c0a5002702a4009cc310027188c009c2f7002713ac009c09d002702dc009c32f002701b4009c47f0031003e61d800f8162003e24e800f98a6003e000800f986a003e61d800f800e003e62a800f825a003e002800f8162003e2c7800f88b2003e05a800f85e2003e48e800f86e2003e28c800f8ac2003e61f800f8356003e197800f831e003e618800f8c46003e192800f8866003e33384ea800f15ec6294005800a001e62a80078af6314a002c0f3000b314c002cc3b000b003c002c951000b001c002c0fd000b312c002c0b1000b0004002c4c5000b3124002cc35000b2074002c823000b093c002c4bd000b145c002c013000b0634002c18f000b30c4002c623000b10cc002c2f7000b0594002c01b000b036c002c93f0009006e624801b8686006e21e801b885e006e623801b8622006e01c801b891e006e1d184d8800b30ec002c00f000b029c002d0f5000b03f4002cc4b000b001c002c001000b30d4002c013000b063c002cc31000b188c002d0ff000b2544002c0b1000b1314002cc49000b12f4002c433000b208c002c005003730fc00dc0b30037018400dc3a50037146400dca87003702e400dcf6f003705f400dc5170037006c016c103005b30a4016c269005b093c016c271005b051c016cbb3005b0324016c457005b138c019400581fa001662580058002001661a800592a200160588005800e001661d8005802600160c7800598620016311800588660016543800585ee00160be8005801e001628b8005898a00166248005897a00160538005845e001600d800582060016614800584d200164118005849e001648e80058956001635f80059766001654c8005874e001622980058af600161c88004802715ec009c0ff00272074009c24f002730ec009c4210027003c009c5190027029c009c1a5002730f4009d0f500270004009cc350027001c009c103002703f4009cc4b00272544009c0b100270184009c013005b0984016c00b005b0294016c49d005b30c4016ca87005b188c016d0ff005b02e4016c2f7005b0e94016c4eb005b00b401bcf6f006f031c01bc033006f0bc406140339ff200ce7968033903a00ce7528033803600ce61d8033801e00ce0538033845e00ce0d28033987a00ce0df8033808600ce00080339c5200ce1e2803381a200ce74a80339d5a00ce7668033805e00ce79e8033801a00ce7a3803387ba00ce10c803387d600ce1f980339f4a00ce0158033881e00ce4a8803381fa00ce6258033820600ce6148033988e00ce01e80338a2e00ce0038033816200ce2628033989200ce25e803381fe00ce0608033986a00ce134803389b600ce4118033849e00ce46680339bee00ce0388033854e00ce0258033804a00ce79c803387b200ce1f480338aa600ce01f8033810e00ce0198037874e00de1388037828e00de5d9803788a600de22b8037872200de58881628067001c019c0b100672544019cc35006730c4019c62300670bdc019c0fd0067426c019c81d00673a94019c81700672084019c82300671adc019c03700670384019c3b700670d0c019cfed00671f8c019c7630067401402f402d985200b6477802d923a104a009c823002703fc009c81d0027093c009cc3b00271084009cff90027311c009c00f0027145c009cea50027006c009c0a7002708bc009c1a5002730f4009c1bf0027010c009cf47002743d4009c9510027001c009c0fd0027312c009c0b100270004009c4c5002740a4009cc49002738a4009cc3500273cb4009c00d0027040c009cc290027437c009c81700272084009cc3f00273db4009c4ef00271444009c91d00270f84009cecb0027014c009c3c50027) (ReplayFast.packedGroup 6 0x2c4019c0710067007c019d0df0067145c019d0f5006706f4019c3550067032c019c05100673db4017c2e7005f072c017d0ff005f0764017c055005f0e14017c04d005f1634083402d804a00b60c3802d80f600b61088c32803300b400cc019005f15ec62a402d8b1e00b6041802d98a208d2012c083004b3144012c58f0469005e61f801783fa000661e800180f600066198001987e00061308000801303cc004c09d0013061c004c0830013005c004cc31001302cc004c24d0013030c004c03500130594004c009004b12fc012cc51004b0a3c012c12d004b15ec012c58d004b3154012cc4b004b00bc012c371004b027c012cc3f004b01fc14c401781e6005e0cc8017986601ea004c24d0013061c004c07b001330cc004c00f001303cc004c42500130c64004c0a3001330c4004c0c30115000661f8001801e00062928001814600060548001814a00066188001813a00060618001805a0006004800180ce0006002800181e6000601780018a2e000601d800180ea000600080178ace01ba004cc3d001300b4004c5250013028c004c0a5001330c4004c09d0013003c004c0c30013022c004cc3f001301b4004c1b1001300ec004c2f301e5000e2928003813a000e2c78003801e000e02d80038006002605d800982d6006a001c09d0007163c001c00f00070024001c003002f247400bc03d18a900260128009811e002625980098a4a002605280099862002604e8009814600260618009806a00260b28009853200262598009804a002611980098402002605e800983ea00260468009811e002604180098a4a0026051800998a2002605280099862002604e8009801e00260618009811600260488009806a002608980098012005e0f28017802e00ce13e80338422311a00bc391002f029c00bc22d002f020c00bc525002f028c00bc0a5002f30c400bc09d002f003c00bc0c3002f022c00bc095002f00d400bc097002f02a400bc453002f02fc00bc259002f020c00bcc51002f027400bcc3d002f003c00bc09b002f02d400bc01700673124019c16900672ecc019c2b300671114019c063006704e4019cc55006710dc0234025810600966288025813a00962c78025800a009611a80258032009601e8c54803712cc00dc073003730fc00dc2470037153c0194009987a00260418009830e00266288009825a002611780098a4a00260698009808200266238009814a00266188009813a002605180098186002601a8009801e002604580098226002613e80098b1e00267d280099e8e0026076800980f600266fb80099d4a00260df80098182002605b80098086002602880099d96002601280099e7200261ec800980a6002679e800987ba002610b8009805600260068009843200261f180099ff2002620780098072002605480098966002604b8009a1ea00260588009812a0026004801b88a6006e12c801b8566006e178801b80ce006e002801b8466006e047801b817a006e00b801b8b1a312a00bc165002f003c00bc0b5002f05a400bcbb3002f04e400bcc55002f15cc1cc40098012005e61880178186005e75280178036005e2388017a1be005e0508017873e005e2c68017810a005e84d8017813e005e87f8017807a005e2a38017802e0152022c391008b077c2a4403b8a2e00ee0c3803b8a4a00ee0a4803b809600ee069803a802b30f400ac22f002b061c00ac525002b314400ac077002b06c400ac015008b0e6c022c1ef008b311c022c391008b034c022c27d0a9100ce2c78033801e00ce0028033808a00ce033803385e200ca025c517009730f4025c39b00970d540254001987e000603a800183ee000602e800185aa00060008c48806730f4019c26f00650066041801998a2006660d801980f600666198019801e00662c78019809e00660c3801980ce00661ae801985e2006648e801986e2006661f80198a4a00661bf80198032020628b8081810200ca05fcc53017f163462540a7845e029e433837e81330264053c58d1895027604c809d8b1a312a003cc39000d01b6178806d84c201b6473806d814e01b604e806d817e01b603680c58572031649280c58a563152053c261014f061c053c42d051101fe03f80a680f301a403cc0c300f1020e2c38c5280ff0924629406580ca01fa00bc083002d030e078807e815b02b403f40b981ae01fa04ec09d00fd02ae03f80ab810602aa05bc07f016f020c072401f81060a9a000c001003d02d600082d68167106c03f40b18a2201fa057c0010955029e209807e8143037c03f409f950e01fa04dca8900fd026638d807e812b1b2403f40938dbe01fa048c6bf00fd022e00082f68113000421a4035800200d60c58035886600d601a8c3e801f02c4007c00f187101ee03d80898b1e314a007c00f011330fc044c07f0113241c044c035187502162c68c4a81070004714407f986a0006000807f80fe020e62080f280ff163c629407980f230c2022cc41008b0014022407b82023102033c0c908b100860108067804a019e76c806789de3b1a032c6bf00cb1b1c032c065033d00c661d8031830e00c6619803184a200c624b80318062019e052806786c603d201acc53006b00d4033c58f1881012e04182b0806b314c01ac4bf006b00d4025c0a70097145c025c24d009702c4025c1870097012c033c54b00cf))) (q (q (ReplayFast.packedGroup 5 0x4e12780138a2e0162001c00100070024001c18700070034001c0170007020c001c01900070014001c24f00070094001cc5100073094001c07b000730cc001c0790007003c001c0a3000709ec001c0350007022c001c0030027005401d400b8002002e004800b845e002e1fe800b830e002e016800b988e002e006800b802e002e61e800b8106002e00c800b800a002e127800b804a002e628800b984a002e03d800b9866002e03c800b8a2e002e007800b84c2002e009800b8016006e011801b8006006e618801b8146006e069801b8386006e01a801b8116006e022801b8226006e524801b94a602ba000c00900030ff4000c18700030034000c017000330f4000c08300033144000cc25000301ec000cc3300030064000c0250003093c000c517000330fc000c0010037098400dc01b0015005e0418048801b15ec006c019001b0014006c24f001b061c006c4bf001b08b4006c069001b0e5c006c02d001b3fe4006c025001b3a94006ced9001b0024006c0ed001b003400bc517002f0ff400bc58f002f3e9400bc083002f314400bc00f002f315400bcc1b002f015c00bc07b002f005c00fcc3d003f3d1c00fcc33003f37dc00fc1bf003f030400fc043003f00dc00fc027003f3a5400fcf3d003f3ab400fc3dd003f3b3400fc021003f086400fcf39003f0f8c00fc3d9003f085c00fc0e3003f00ac00fc553003f103c00fc03f003f021c00fc033003f07b400fc479003f007c017c059005f0524017c0a3005f09ec017c05f005f022c00ac113002b024400a401f897e007e127801f800a007e041801f830e007e012801f8066007e0f6801f80fa007e7b6801f8b1e007e7d2801f9e8e007e004801f81da007e76c801f9d4a007e61e801f837e007e021801f804e007e79e801f87ba007e628801f98aa007e60d801f80f6007e6fb801f872e007e00b801f9866007e060801f806e007e74a801f9d5a007e766801f8042007e79c801f87b2007e10b801f8056007e071801f8aa6007e01f801f816e007e2a2801f9e6a007e1ea801f8156007e29a801f80c2007e058801f80e2007e00f802fa1be00be87a802f80a200ba019c58f00673e94019cf4700670024019c0ed00670014019ced900670094019cea5006730f4019c1bf0067010c019c02700673cf4019c3dd0067020c019cc5100673154019cc1b006701ec019cdf7006712fc019c3970067061c019c24f0067005c019cc3300670304019c03700673a54019cead00673b34019c02100673ce4019c3d90067085c019c02b0067038c019c553006700fc019c0b700671514019cf3500670f54019c0ab006714d4019c0610067) (ReplayFast.packedGroup 3 0x94000c0130003093c000c0010023000c008c525002301cc008c02900232c54008c81b002320b4008c0930023004400dcc310037163400dcc4b003702e400dca0300c9004600780118062004603580118022006e21f8c4a802b020c00acc51002b003400acc25002b01ec00ac009002b30cc00ac22f002b0ff400ac187002b00b400acc47002b005c00acc3d002b006400ac005002b009400ac24f002b000400ac003002b01e400acb15002b206c00ac82d002b003c00ac4a7002b022400acb9b002b02b400acc31002b00c400acc930021004e0c380138006004e004801387fa004e00b8013987a004e00c8013804a)) (q (ReplayFast.packedGroup 2 0x607980019876000662980018132000600080038026000e2598003830e000e00c8003803a000e00180058a4a00160d0800580160016007800588c224fa000c0150003020c000cc5100030034000cc25000301ec000c00900030ff4000c187000300b4000cc470003005c000cc3d00030064000c0050003) (ReplayFast.packedGroup 0 0x4001cc410007163c6294001800e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x1000000000000000020000000000000200020000000000001100020000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1000000000000000020000000000000200020000000000001100020000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x1000000000000000020000000000000200020000000000001100020000000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [41, 56, 60, 113, 129, 185, 252] 0x1000000000000000020000000000000200020000000000001100020000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 20 ≠ false
    have hv : Q7.OrbitH7.ext p d 20 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 64 ≠ false
    have hv : Q7.OrbitH7.ext p d 64 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 92 ≠ false
    have hv : Q7.OrbitH7.ext p d 92 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 126 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 61 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
