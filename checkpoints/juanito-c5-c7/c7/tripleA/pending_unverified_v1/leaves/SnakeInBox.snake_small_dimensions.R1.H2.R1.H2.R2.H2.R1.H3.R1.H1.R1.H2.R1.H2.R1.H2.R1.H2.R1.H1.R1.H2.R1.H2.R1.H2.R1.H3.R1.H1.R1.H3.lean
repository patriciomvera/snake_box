import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0xb355f2bc)) (leaf 0x15a2ac5182b))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x13a2644a893) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xdedb636a)) (leaf 0x1822e458841)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x1e23bc768d1)) (.fork (leaf 0x3105209411822042804) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0xcad8e240)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xb21240c809)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0xf45e13c0)) (leaf 0x1ea35469895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002403004) (leaf 0x1de3b4758e3)) (.fork (leaf 0xfe1ec3b83f) (leaf 0x112e1e26a))) (.fork (.fork (leaf 0x10210418821) (leaf 0xbdd742e6)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x1b22e44c895) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1c220430859) (leaf 0xe9dcc252)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x13a23445885) (leaf 0x129e4c496))) (.fork (.fork (leaf 0x1a615429813) (leaf 0xd5da4346)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1d638c35863)) (.fork (leaf 0x16a29451885) (leaf 0x154878))) (.fork (.fork (leaf 0x1ee1e43b867) (leaf 0xfcdf23e2)) (leaf 0x1be36c698cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(prev h 0 7 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(prev h 13 3 (by decide))⟩,(up h 96 [92, 88, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(up h 120 [119, 118, 104] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(inc h 7 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(prev h 19 4 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 4 [3, 2, 8, 20, 36, 68] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(inc h 28 2 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 76 [74, 92, 108] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 112] (by decide)),(inc h 16 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(prev h 34 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(prev h 10 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 59 [60, 51, 123] (by decide)),(prev h 21 7 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1de39c718a7)) (.fork (leaf 0x1fa1f43d85d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xb85692d0)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x1aa2d44a885) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xe45c124e)) (leaf 0x1111c5)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x19226444885) (leaf 0x125643274))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xd1d9c244)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x14226410819)) (.fork (leaf 0x1c23045089d) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xf21d432835) (leaf 0xf8dea25a)) (leaf 0x1c23646a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x1fa3c47686d)) (.fork (leaf 0x1021e430841) (leaf 0x11862926c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xc3d8023c)) (leaf 0x1ea2e45a8b3))) (.fork (.fork (.fork (leaf 0x1520a412809) (leaf 0x7c078)) (.fork (leaf 0x1762744d81b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xee19c31847) (leaf 0x12b8a6)) (leaf 0x1e234464851)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1f23a46c879)) (.fork (leaf 0x11218d) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x12589a)) (leaf 0x1822fc5d83f))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1f23a45c8a9)) (.fork (leaf 0x16e2a453887) (leaf 0x2b3))) (.fork (.fork (leaf 0x1f22043c875) (leaf 0x131832)) (leaf 0x3bc3f86f8da1ac3384f05e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 62 [61, 46, 126] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(prev h 2 3 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 14 7 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(inc h 9 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(inc h 20 6 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(up h 118 [120, 126, 54] (by decide))⟩,⟨(up h 64 [60, 48, 32] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 5 5 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 84] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 104 [100, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 124 [116, 108, 60] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(cycle h [84, 92, 116, 124] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 60 [58, 64, 124] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 111 [109, 107, 103, 127, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2041081101201401802003) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x10617b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xb5d642c6)) (leaf 0x3543a8570ac1562884502a))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x1181fb)) (.fork (leaf 0x1aa2744c895) (leaf 0x13866927e))) (.fork (.fork (leaf 0xfa1842e855) (leaf 0xe0dba372)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x400788ee1d83a068070)) (.fork (leaf 0x18e23c43883) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1961342580b) (leaf 0xce595242)) (leaf 0x1ee2dc59837))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x19e23c2780f)) (.fork (leaf 0x17e27c4d88f) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x12d8aa)) (leaf 0x1be35c69897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x114e22442))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xc0d7a2f2)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x60040)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xda19431845) (leaf 0xecdd23a2)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1f23dc7a879)) (.fork (leaf 0x13a2344280d) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xd85a9350)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x16a2944a885)) (.fork (leaf 0x16a2b452885) (leaf 0x15687c))) (.fork (.fork (leaf 0x10c177) (leaf 0x1005f925e)) (leaf 0x1fe3846f8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 1 [2, 3, 5, 9, 17, 33] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(bitC h 60 0 2 (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 1 5 (by decide))⟩,(low h 85 [86, 87, 81, 69, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(bitC h 60 1 5 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(prev h 13 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(inc h 8 5 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(up h 118 [117, 120, 126] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(prev h 17 3 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(prev h 11 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(bitC h 58 0 5 (by decide)),(inc h 22 7 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x1f23c4748e5)) (.fork (leaf 0x1fa1f43a85d) (leaf 0x10f617268))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0xbb56f238)) (leaf 0x1e2304588ad))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x1fe3ec6f87f)) (.fork (leaf 0x1ae2dc4b887) (leaf 0x143856))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xe75c7250)) (leaf 0x3a0680c918c31044048)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c815) (leaf 0x1161f5)) (.fork (leaf 0x13623c4688b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xd3da0246)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x19231c24847)) (.fork (leaf 0x1c62cc538a3) (leaf 0x152874))) (.fork (.fork (leaf 0x105175) (leaf 0xfadee3da)) (leaf 0x1f23846c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x1e23bc7586f)) (.fork (leaf 0x14622c42883) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x18e12423807) (leaf 0xc758730c)) (leaf 0x16a2944a835))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x10a20c02803)) (.fork (leaf 0x1422744d81d) (leaf 0x15aeae55a))) (.fork (.fork (leaf 0xd219424829) (leaf 0xf1ddc256)) (leaf 0x1b635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x1a62cc4a893) (leaf 0x13165b4b4))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0xdcdb224a)) (leaf 0x1fe2fc5b83f))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x119802)) (leaf 0x15229c44829)) (.fork (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x106605408)) (leaf 0x1c237c50861))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(inc h 27 2 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(inc h 3 2 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(up h 127 [125, 111, 63] (by decide))⟩,⟨(up h 75 [67, 91, 107] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 15 6 (by decide))⟩,(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 44] (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 10 2 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(bitC h 57 0 2 (by decide)),(prev h 21 3 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(up h 119 [120, 117, 55] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(prev h 6 5 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(prev h 48 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(inc h 18 6 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(prev h 36 7 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(pinD h 0 0 (by decide))⟩,(up h 84 [83, 68, 20] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(prev h 24 5 (by decide))⟩,(up h 112 [111, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1ca38c51863)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xb4561234)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x16a2744a893) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0xdfdb836e)) (leaf 0x19a32462885)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1e23b4748d1)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x139842))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x121892)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xda1341680d)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0xf55e33c4)) (leaf 0x1ee3646b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1f63bc758e3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0xbed7623a)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x5602c)) (.fork (leaf 0x1b22e44c819) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x12a824)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x10d1f7)) (.fork (leaf 0x15a2744888d) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xea15429845) (leaf 0xd75a7248)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x13225444885)) (.fork (leaf 0x16a2a452885) (leaf 0x15587a))) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0xfe5f525e)) (leaf 0x1f636c6989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(inc h 1 2 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(prev h 13 5 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(up h 120 [118, 116, 104] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(prev h 19 6 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(inc h 4 2 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 76 [92, 108, 12] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(bitC h 58 1 0 (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 11 2 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [66, 68, 74, 76] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(inc h 22 3 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x1f23c4748e7)) (.fork (leaf 0x1fa2043e86d) (leaf 0x10de14426))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0xba56d2d8)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1428d4))) (.fork (.fork (leaf 0x10915d) (leaf 0xe5dc4250)) (leaf 0x19231c43847)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1922a44c889) (leaf 0x126645488))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xd2d9e244)) (leaf 0x1f23045c8b7))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1c628c31823)) (.fork (leaf 0x1c629c528a3) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x12e82c)) (leaf 0x1f23846c8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x3d83c0768ea1c83305606c)) (.fork (leaf 0x108181) (leaf 0x119e2c26e))) (.fork (.fork (leaf 0xae12423807) (leaf 0xc4d82302)) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xf0dda256)) (leaf 0x1151d1)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x1a22444788d) (leaf 0x1306594b0))) (.fork (.fork (leaf 0xf21842c849) (leaf 0xdbdb024a)) (leaf 0x17e2ec5b83f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f23dc5c8b7)) (.fork (leaf 0x1ce2a453827) (leaf 0x2bb))) (.fork (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x105603404)) (leaf 0x1c237c6c8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 62 [64, 54, 126] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(prev h 2 7 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(bitC h 45 0 4 (by decide)),(inc h 15 3 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(prev h 33 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 9 7 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(low h 118 [117, 120, 114, 102, 86, 54] (by decide))⟩,⟨(bitC h 63 0 3 (by decide)),(inc h 30 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 3] (by decide)),(prev h 5 7 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 18 4 (by decide))⟩,(bitC h 39 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 72 [71, 70, 104] (by decide)),(prev h 36 5 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(inc h 12 4 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [91, 92, 123, 124] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(prev h 24 3 (by decide))⟩,(up h 112 [111, 108, 80] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1fa2043e87b) (leaf 0x10be10266))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x11b886)) (leaf 0x15a2ac4682d))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1fa3d47687d)) (.fork (leaf 0x16a2744a885) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0xe25bd24e)) (leaf 0x1ca35462885)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x1fa3e47a875)) (.fork (leaf 0x15222443885) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xda13425845) (leaf 0x122894)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1322540c815)) (.fork (leaf 0x1c22844f899) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0xf7de825a)) (leaf 0x1f23846c8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x1021fc3c841) (leaf 0x11662526c))) (.fork (.fork (leaf 0xca12422805) (leaf 0xc1d7c23c)) (leaf 0x16e2cc49833))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x6604c)) (.fork (leaf 0x13a26c4981b) (leaf 0x1478de))) (.fork (.fork (leaf 0xd219c31847) (leaf 0xee5d5254)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x1f23d46c8b9)) (.fork (leaf 0x15a2744680d) (leaf 0x12de54278))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xd95ab354)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x1f23645c899)) (.fork (leaf 0x15229c51887) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1f21e43b869) (leaf 0x1025fd260)) (leaf 0x1fe3846f89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 62 [61, 64, 126] (by decide)),(inc h 26 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(inc h 14 3 (by decide))⟩,(up h 98 [106, 114, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(up h 122 [124, 126, 58] (by decide))⟩,⟨(up h 68 [67, 66, 84] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(inc h 20 4 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(up h 64 [63, 60, 32] (by decide)),(inc h 29 2 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(inc h 5 1 (by decide))⟩,(up h 89 [91, 73, 25] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 17 6 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(up h 124 [122, 108, 92] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 11 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 59] (by decide)),(cycle h [76, 92, 108, 124] (by decide))⟩,⟨(up h 83 [84, 81, 67] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 60 [59, 52, 124] (by decide)),(inc h 23 4 (by decide))⟩,(up h 111 [112, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x1f23c4748a9)) (.fork (leaf 0x1021fc3d85f) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xbc571238)) (leaf 0x1822c454831))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x1422644b819) (leaf 0x146685286))) (.fork (.fork (leaf 0x10aa13) (leaf 0x129822)) (leaf 0x1131cb)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fe3e47b877)) (.fork (leaf 0x19623c45883) (leaf 0x128e4a492))) (.fork (.fork (leaf 0xc214426849) (leaf 0xd4da2342)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x1ae34c2b853)) (.fork (leaf 0x1c62cc51883) (leaf 0x153876))) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0xfbdf03de)) (leaf 0x3b03e06c8d61a83204c058))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x11a22442883) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1921a424809) (leaf 0x120890)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x5a09406805)) (.fork (leaf 0x1422744a81d) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xf61bc35863) (leaf 0xf35df258)) (leaf 0x1ea3646a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1a626c49883) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x12681c)) (leaf 0x1141bf))) (.fork (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0xb155b2b4)) (leaf 0x1722c454829)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x10760740c)) (leaf 0x400708dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 3 4 (by decide))⟩,(up h 88 [84, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 76 [75, 80, 12] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 16 0 (by decide))⟩,(bitC h 36 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 34 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 10 4 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(prev h 21 5 (by decide))⟩,(low h 108 [107, 106, 100, 124, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(up h 119 [120, 127, 103] (by decide))⟩,⟨(up h 66 [65, 68, 70] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 36 [52, 4, 100] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 19 2 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(pinD h 13 0 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 61] (by decide)),(prev h 0 3 (by decide))⟩,(up h 84 [88, 92, 20] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(prev h 24 7 (by decide))⟩,(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x2f43e83e07b0e41a82d03a) (leaf 0x10960b264))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x11a884)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x16a2644a893) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xdf5b736c)) (leaf 0x400608be1782e050040)))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x1e23bc748d1)) (.fork (leaf 0x3105209411021441004) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xcbd90240)) (leaf 0x1ee2e45b8b3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x11e22c0780b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14c868))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xf4de23c2)) (leaf 0x1be3646b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1da3ac718cb)) (.fork (leaf 0xfe1dc2f83f) (leaf 0x11361f43c))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x11d88a)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x42004)) (.fork (leaf 0x1b22644a819) (leaf 0x14585a))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0xeadce252)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x19a2744688b) (leaf 0x12a64d498))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xd65a5348)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1021f43c875)) (.fork (leaf 0x15a2a452885) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x12f8ae)) (leaf 0x1be36c6989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(low h 61 [62, 57, 53, 45, 29, 125] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 13 4 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(up h 120 [119, 116, 104] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 7 7 (by decide))⟩,(up h 91 [92, 89, 123] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 19 5 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 63 [59, 47, 31] (by decide)),(prev h 28 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 76 [74, 108, 12] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 16 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 34 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(prev h 10 7 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1021f43a85d) (leaf 0x10d613424))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0xb956b2d4)) (leaf 0x17e2bc5588f))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x16e27c4c897) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0x1288a0)) (leaf 0x19e32463847)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x15222442809) (leaf 0x125e44486))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xd259d244)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1422741081d)) (.fork (leaf 0x1c22844e821) (leaf 0x150870))) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0xf95eb25a)) (leaf 0x1c23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x104181) (leaf 0x13783e))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0xc458123c)) (leaf 0x1ea2d4598a5))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x2702e03c04005006)) (.fork (leaf 0x17626c4988b) (leaf 0x148860))) (.fork (.fork (leaf 0xce18c23827) (leaf 0xf05d9256)) (leaf 0x1e238468851)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x11718d) (leaf 0x12fe584ae))) (.fork (.fork (leaf 0xb215424819) (leaf 0xdb5af24a)) (leaf 0x1822fc5b83f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x16e2a453827) (leaf 0x2b7))) (.fork (.fork (leaf 0x1f22043c869) (leaf 0x104e02262)) (leaf 0x116a2b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(prev h 2 5 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 9 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(inc h 20 7 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(bitC h 63 0 1 (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(inc h 5 6 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 77 [73, 69, 93] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 18 3 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(prev h 36 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(inc h 12 3 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 60 [64, 52, 124] (by decide)),(inc h 24 2 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1ea394718c5)) (.fork (leaf 0x10a17b) (leaf 0x133836))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xb6d662ca)) (leaf 0x1622b45588d))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x1aa2644a885) (leaf 0x1408d0))) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x12789e)) (leaf 0x1ca33462885)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x18e25c47887) (leaf 0x12363f272))) (.fork (.fork (leaf 0xa21342580d) (leaf 0xcf597242)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1a624c29813)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0xf75e725a)) (leaf 0x1ee35c69897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1021fc3e861) (leaf 0x115623444))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x11e80c)) (leaf 0x16e2cc51893))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0xc3)) (.fork (leaf 0x13a26c4988b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xeddd4254)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1f23d4748d9)) (.fork (leaf 0x15a2344280d) (leaf 0x12d653278))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xd8daa352)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1722dc4c897)) (.fork (leaf 0x15a29442825) (leaf 0x188f0a612))) (.fork (.fork (leaf 0x1021e43b859) (leaf 0x1015fb260)) (leaf 0x1fe3846f8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 1 7 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(up h 122 [124, 126, 106] (by decide))⟩,⟨(up h 67 [71, 75, 99] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(inc h 8 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(inc h 20 3 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 64 [63, 62, 48] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 17 5 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 124 [122, 116, 108] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(prev h 11 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(prev h 61 7 (by decide))⟩⟩,⟨⟨(up h 60 [59, 64, 44] (by decide)),(inc h 23 2 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1021fc3d877) (leaf 0x110619268))) (.fork (.fork (leaf 0x10ca17) (leaf 0xbbd70238)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x1fe3dc6f8bf)) (.fork (leaf 0x1422644b895) (leaf 0x145683286))) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0xe7dc8250)) (leaf 0x3a06c0d019231862088)))) (.fork (.fork (.fork (.fork (leaf 0x1320640a809) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x19623c4688b) (leaf 0x128649490))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xd45a1340)) (leaf 0x1722d454899))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x19a32c2684b)) (.fork (leaf 0x1c62cc558a3) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0xfb5ef3dc)) (leaf 0x1f236464899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1e23bc738cf)) (.fork (leaf 0x12621441803) (leaf 0x1388c0))) (.fork (.fork (leaf 0xd212423809) (leaf 0xc8589310)) (leaf 0x1ea2d44a835))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x9211404805)) (.fork (leaf 0x13a26c4a81d) (leaf 0x14a864))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0xf25dd3b8)) (leaf 0x1b634c49853)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x1a625c49883) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1b21e42c819) (leaf 0xdd5b324a)) (leaf 0x37c3005f8ba16c2b84f03e))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xb0559232)) (leaf 0x1622a452829)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x106e0640a)) (leaf 0x1c236468861))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 3 3 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(inc h 15 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 76] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 69 [70, 71, 101] (by decide)),(prev h 34 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 10 3 (by decide))⟩,(up h 92 [90, 84, 76] (by decide))⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(prev h 21 4 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 6 7 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(prev h 18 7 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 44 [60, 12, 108] (by decide)),(inc h 12 7 (by decide))⟩,(low h 95 [96, 93, 91, 87, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(inc h 0 1 (by decide))⟩,(up h 84 [82, 88, 20] (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(prev h 24 6 (by decide))⟩,(up h 112 [108, 104, 48] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x1ce38c51863)) (.fork (leaf 0x102a03) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xb4d622c2)) (leaf 0x1762ac5182b))) (.fork (.fork (.fork (leaf 0x820840c811) (leaf 0x10f1fb)) (.fork (leaf 0x13a2644a885) (leaf 0x13766727e))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xe05b9370)) (leaf 0x1aa32462885)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e23b4688b1)) (.fork (leaf 0x12e23c43883) (leaf 0x12163b272))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xcd593242)) (leaf 0x1ee2fc5b8b3))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x13e23c0f80f)) (.fork (leaf 0x1be2844f88f) (leaf 0x14d86a))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0xf5de43c6)) (leaf 0x1be35c698c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1de3ac718ab)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x114621440))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xbfd7823a)) (leaf 0x16a2cc51893))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x5b036)) (.fork (leaf 0x13e2744d893) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xd219431825) (leaf 0xec5d1254)) (leaf 0x1be33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x15a27446885) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd7da834e)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x13a25446885)) (.fork (leaf 0x16a2a452825) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0xff5f725e)) (leaf 0x1fe3846f8db))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 1 3 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 8, 32] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 13 6 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 120 [118, 104, 88] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 8 3 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(prev h 19 7 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 4 4 (by decide))⟩,(up h 89 [90, 81, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 17 2 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 11 3 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(inc h 22 5 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x1e23a4738a9)) (.fork (leaf 0xfa1d43685d) (leaf 0x10e615428))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x11c888)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1fe3ec778df)) (.fork (leaf 0x16e25c49817) (leaf 0x14267d284))) (.fork (.fork (leaf 0xfe1842f857) (leaf 0xe65c5250)) (leaf 0x3a06c0d019231044048)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c817) (leaf 0x1111f5)) (.fork (leaf 0x1922a444809) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x123816)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1021fc2083f)) (.fork (leaf 0x1c62cc528a3) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xea1942a835) (leaf 0xfa5ed25c)) (leaf 0x1c236464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x14621c42883) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xce12423807) (leaf 0xc6585308)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x1422744d895) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xf15db256)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x1a626c4a893) (leaf 0x130e5a4b2))) (.fork (.fork (leaf 0xf21842c819) (leaf 0xdc5b124a)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1c2364688c9)) (.fork (leaf 0x15229c52829) (leaf 0x2bf))) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x105e04406)) (leaf 0x1c237c688a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 127 [125, 119, 111] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(inc h 15 4 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 76] (by decide)),(bitC h 57 1 2 (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [31, 32, 63, 64] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(inc h 21 2 (by decide))⟩,(up h 108 [112, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(prev h 6 3 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 18 5 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(prev h 36 6 (by decide))⟩⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(inc h 12 5 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩,⟨(up h 84 [83, 82, 20] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 24 4 (by decide))⟩,(up h 112 [111, 104, 80] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1fa1f43d875) (leaf 0x10c611420))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xb7d68236)) (leaf 0x15a2944682d))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x13a25442815) (leaf 0x13be70280))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xe35bf24e)) (leaf 0x388390660c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x15224444885) (leaf 0x124e42274))) (.fork (.fork (leaf 0xda14426845) (leaf 0xd0d9a244)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x13225c0c817)) (.fork (leaf 0x1c22844e899) (leaf 0x14f86e))) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0xf85e925a)) (leaf 0x1f23646b8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0440780b) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x1021f43c841) (leaf 0x11762726c))) (.fork (.fork (leaf 0xaa13422805) (leaf 0xc2d7e23c)) (leaf 0x3643c85b0b416628849032))) (.fork (.fork (.fork (leaf 0x1520a413825) (leaf 0x73)) (.fork (leaf 0x1b62744d88b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xee1bc33863) (leaf 0xeedd63aa)) (leaf 0x1e2384688cd)))) (.fork (.fork (.fork (.fork (leaf 0x10111b) (leaf 0x1f23d45c879)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x13d84a))) (.fork (.fork (leaf 0xb215c24819) (leaf 0xd9dac356)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1722dc548a7)) (.fork (leaf 0x16e2bc548a7) (leaf 0x158900))) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x1035ff260)) (leaf 0x1fe37c6d85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(prev h 26 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(inc h 2 2 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 14 5 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 68 [66, 72, 84] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 9 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(inc h 20 5 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 71] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(inc h 5 3 (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 84] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(prev h 17 7 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 0 (by decide)),(up h 124 [122, 92, 60] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(prev h 11 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(cycle h [83, 84, 91, 92] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 63 1 (by decide))⟩⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(inc h 23 6 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e23a454869)) (.fork (leaf 0xfe1ec3b86f) (leaf 0x13583a))) (.fork (.fork (leaf 0x1821041f821) (leaf 0xbcd722e2)) (leaf 0x1e22c454831))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x1b22844c895) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1c22043085d) (leaf 0xe8dca252)) (leaf 0x1a23344684d)))) (.fork (.fork (.fork (.fork (leaf 0x13216410819) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1962ac4788b) (leaf 0x12964b494))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xd55a3344)) (leaf 0x1f23045c8a9))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ca38c32863)) (.fork (leaf 0x16a2a4528a3) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xf21dc33857) (leaf 0xfc5f13e0)) (leaf 0x1101d9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fe3c47786f)) (.fork (leaf 0x18a23444885) (leaf 0x11e635270))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0xc9d8c240)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x6a0940a805)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14b866))) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0xf3de03be)) (leaf 0x1ea354698c5)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1a62cc49883) (leaf 0x133e604be))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xde5b524c)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xb255d2b8)) (leaf 0x3a05c0a914c29044028)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x1328b4)) (leaf 0x400708de1b834050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 116 [120, 84, 52] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [84, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 112] (by decide)),(inc h 16 2 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 44, 76] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(prev h 34 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 10 5 (by decide))⟩,(up h 92 [96, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(prev h 21 6 (by decide))⟩,(bitC h 43 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 66 [68, 70, 98] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(inc h 7 3 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(cycle h [2, 10, 18, 26] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(prev h 19 3 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 13 2 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(prev h 0 5 (by decide))⟩,(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x400708de1b836068060)) (.fork (leaf 0x1f61fc3d83b) (leaf 0x108e0a412))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x11a804)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x13225449885) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xdf5b724c)) (leaf 0x1822c450841)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x1e23bc768b1)) (.fork (leaf 0x3105209411821441004) (leaf 0x11f637270))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xcb58f240)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1322240c809)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xf4de2258)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x107109) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1fe1fc3d877) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x11d80a)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x1722644a819) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0xea5cd252)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x15a2744688b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xd65a5246)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0xf21d434865)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1548f8))) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x12f82e)) (leaf 0x1f637c6d8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(prev h 25 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 13 4 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(up h 120 [119, 118, 88] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 7 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 19 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 3 (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 76 [74, 92, 12] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(inc h 16 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 10 7 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(cycle h [50, 52, 58, 60] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1021f43a86d) (leaf 0x10d613266))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xb8d6a2d2)) (leaf 0x1622bc5388f))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x16e2644b893) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0x128820)) (leaf 0x1151c5)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1922a444885) (leaf 0x125e44274))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xd1d9c336)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1822844e821) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xf21d42a835) (leaf 0xf8dea3d2)) (leaf 0x1f23846c8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1e23b45686d)) (.fork (leaf 0x3004004087e0f81e038060) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xc3d802fe)) (leaf 0x1722d459835))) (.fork (.fork (.fork (leaf 0x1521a414825) (leaf 0x7f07e)) (.fork (leaf 0x1b62744d81b) (leaf 0x1546a1540))) (.fork (.fork (leaf 0xee19c31827) (leaf 0xefdd8256)) (leaf 0x1e238468891)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1f23645c879)) (.fork (leaf 0x11318d) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xdadae24a)) (leaf 0x1fe3045f8b7))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1e23b4588ad)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x2b5))) (.fork (.fork (leaf 0x1f21e43a859) (leaf 0x1318b2)) (leaf 0x1151df))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(prev h 2 4 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(pinD h 15 0 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(prev h 9 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(prev h 20 6 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(up h 118 [120, 86, 54] (by decide))⟩,⟨(low h 64 [63, 62, 60, 56, 48, 128] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 5 5 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 52, 84] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 46 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 18 2 (by decide))⟩,(up h 104 [112, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 124 [108, 92, 60] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 12 2 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [86, 88, 118, 120] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 60 [58, 44, 124] (by decide)),(pinD h 24 1 (by decide))⟩,(bitC h 46 1 4 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x107103) (leaf 0x1da394718a5)) (.fork (leaf 0x10817b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xb65652c8)) (leaf 0x1131ab))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x16a2644a885) (leaf 0x140850))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x12781e)) (leaf 0x1aa33462885)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0x14e25c47887) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xced96242)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x3205c0a813)) (.fork (leaf 0x1be27c4d88f) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0xf6de625a)) (leaf 0x1ee35c698c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1021fc3e879) (leaf 0x11562326a))) (.fork (.fork (leaf 0xca13424845) (leaf 0xc157b2f4)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x43)) (.fork (leaf 0x13e2744d81b) (leaf 0x15069928c))) (.fork (.fork (leaf 0xea19431845) (leaf 0xed5d3254)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1f23dc6c8b9)) (.fork (leaf 0x19a2b446885) (leaf 0x12ce524a2))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xd8daa248)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1722d44c895)) (.fork (leaf 0x16a2b452825) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xf21dc3a869) (leaf 0x130830)) (leaf 0x1c237c6b85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(bitC h 0 0 3 (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 1 6 (by decide))⟩,(bitC h 20 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(up h 122 [124, 126, 114] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 8 6 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(inc h 20 2 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 64 [63, 62, 60] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 17 4 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 124 [123, 108, 92] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(prev h 35 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 11 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 60 [59, 58, 52] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 111 [112, 107, 47] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x1e23a4728a9)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x10613f) (leaf 0xbb56f2dc)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1fe3dc778df)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0xe75c738c)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c815) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x15623c4688b) (leaf 0x128649276))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xd45a1246)) (leaf 0x1f23045c8b5))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xf21a42c849)) (.fork (leaf 0x1c629c51883) (leaf 0x1528f4))) (.fork (.fork (leaf 0x10a175) (leaf 0xfb5ef25c)) (leaf 0x1c23644c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x14624c42883) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xd212423845) (leaf 0xc7d8830e)) (leaf 0x1ea2d452835))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3205404805)) (.fork (leaf 0x13a26c4a88d) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0xf21a424829) (leaf 0xf1ddc3b6)) (leaf 0x1ae34c49853)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x1a626c4b893) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1b216424819) (leaf 0xdcdb2362)) (leaf 0x37c3f8600bf1742b84f03e))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x119882)) (leaf 0x1722c4548a5)) (.fork (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x106e06262)) (leaf 0x1c2364688a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(prev h 3 2 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 127 [123, 119, 111] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(prev h 15 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 76] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 10 3 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(bitC h 57 0 4 (by decide)),(inc h 21 4 (by decide))⟩,(up h 108 [112, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 52] (by decide)),(prev h 6 6 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(prev h 18 6 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(prev h 12 6 (by decide))⟩,(low h 95 [96, 93, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 84 [82, 88, 92] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 24 6 (by decide))⟩,(up h 112 [108, 104, 80] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1d639c71863)) (.fork (leaf 0x10117b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xb45612c0)) (leaf 0x1762ac5188b))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x10ea1b)) (.fork (leaf 0x16a25449885) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xe05b924c)) (leaf 0x19a32462845)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x1e23b4748b1)) (.fork (leaf 0x12e23c44887) (leaf 0x120e3a272))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xccd92242)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x12223c0880f)) (.fork (leaf 0x14227c4d88f) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xda1942682d) (leaf 0xf5de4258)) (leaf 0x1b235c69897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1de3ac718cb)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0xbf57723a)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x5a034)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xea1a432863) (leaf 0x12a8a4)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x112a23)) (.fork (leaf 0x19a2744888d) (leaf 0x12be50278))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xd7da8248)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x19231444885)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0xfedf625e)) (leaf 0x3e86f0dc1b63284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(bitC h 60 0 0 (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 1 2 (by decide))⟩,(up h 85 [81, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 13 6 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(up h 120 [118, 116, 88] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 32 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 8 2 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 19 7 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 11 3 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(inc h 22 4 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1fa2043e85d) (leaf 0x10e615266))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x11c808)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x16e25c49887) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0xe5dc4386)) (leaf 0x1ce31c43847)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c817) (leaf 0x3e83e07a8f21c83505a074)) (.fork (leaf 0x15226444809) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xd2d9e33a)) (leaf 0x1722dc54899))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x15229c14827)) (.fork (leaf 0x1c62ac528a3) (leaf 0x151872))) (.fork (.fork (leaf 0x1ea1f43a835) (leaf 0x12e8ac)) (leaf 0x1c236464899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1161ed)) (.fork (leaf 0x12621c42883) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0xc5d84306)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x790da1ac35061092)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x1576a754c))) (.fork (.fork (leaf 0xd219c24829) (leaf 0xf0dda3b2)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x1a625c4a893) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xc216424819) (leaf 0xdbdb035e)) (leaf 0x1fe2fc5d83f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fe3dc5f8b7)) (.fork (leaf 0x1622a4538a5) (leaf 0x2bd))) (.fork (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x105e04262)) (leaf 0x1c237c6c861))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 62 [64, 46, 126] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(up h 75 [73, 67, 91] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(prev h 15 3 (by decide))⟩,(up h 99 [115, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 44] (by decide)),(low h 122 [121, 124, 114, 106, 90, 58] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [91, 84, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 58 [62, 26, 122] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 65 [66, 67, 73] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(prev h 6 2 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 47 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(prev h 18 4 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(prev h 12 4 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,⟨(up h 84 [83, 82, 88] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(inc h 24 4 (by decide))⟩,(up h 112 [111, 108, 48] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x1ee3a4738e3)) (.fork (leaf 0xfa1ec3a86d) (leaf 0x10c611266))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xb7567236)) (leaf 0x1622b44682d))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x1aa2744a885) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xe2dbe24e)) (leaf 0x1aa31442845)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x1f23d4728b5)) (.fork (leaf 0x15226444887) (leaf 0x124641274))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xd0599244)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x13a2540e815)) (.fork (leaf 0x1822844e899) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0xf7de83ce)) (leaf 0x1c23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1021fc30841) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x18a12422805) (leaf 0xc257d23c)) (leaf 0x1762cc51893))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x78070)) (.fork (leaf 0x1762744d88b) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xd219c31827) (leaf 0xee5d53a8)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1f23d46c879)) (.fork (leaf 0x3183305609c1202344500c) (leaf 0x12de544a6))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xd9dac248)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1722d4548a5)) (.fork (leaf 0x15229c51827) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1f21e43b859) (leaf 0x102dfe260)) (leaf 0x1fe3846f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 2 1 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 14 4 (by decide))⟩,(up h 98 [106, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(inc h 33 2 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(inc h 9 2 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(prev h 20 4 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 64 [63, 48, 32] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 5 2 (by decide))⟩,(up h 89 [93, 81, 73] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(filled h 55 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(prev h 17 6 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,⟨(low h 70 [69, 72, 78, 86, 102, 6] (by decide)),(prev h 35 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 11 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [82, 84, 90, 92] (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 60 [59, 44, 124] (by decide)),(inc h 23 5 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x1e23a4648a9)) (.fork (leaf 0x1fe2043f87b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xbc5712e0)) (leaf 0x1e22c454891))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x1b22644b819) (leaf 0x144858))) (.fork (.fork (leaf 0x1c21842e859) (leaf 0x1298a2)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c809) (leaf 0x1f23dc738b7)) (.fork (leaf 0x19626c4788b) (leaf 0x12964b276))) (.fork (.fork (leaf 0xa213424811) (leaf 0xd55a3246)) (leaf 0x1822e454899))) (.fork (.fork (.fork (leaf 0x10a133) (leaf 0x1b634c2d853)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0xfc5f125c)) (leaf 0x10e1d9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1fe3c4778af)) (.fork (leaf 0x14a23442883) (leaf 0x11de34466))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0xc958b240)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x9a11406805)) (.fork (leaf 0x1422744681d) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0xf3de0258)) (leaf 0x1b235469895)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1a62cc4d893) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x12689c)) (leaf 0x1161bf))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xb1d5c2b6)) (leaf 0x1622a444829)) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0x132834)) (leaf 0x400708de1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 63 [64, 61, 127] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [84, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 76 [75, 108, 12] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 112] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 76] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 69 [71, 77, 101] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 8] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [96, 84, 76] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 4 (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(inc h 21 6 (by decide))⟩,(bitC h 43 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 119 [120, 127, 87] (by decide))⟩,⟨(up h 66 [65, 70, 82] (by decide)),(prev h 31 3 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(inc h 7 2 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 19 3 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(pinD h 13 1 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(prev h 0 4 (by decide))⟩,(up h 84 [88, 68, 20] (by decide))⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(pinD h 25 0 (by decide))⟩,(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1ce39471863)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xb3d60234)) (leaf 0x1d62b45582b))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x13a25449885) (leaf 0x13f84e))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xdfdb824c)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1e23bc688b1)) (.fork (leaf 0x3105208c11021441004) (leaf 0x11fe3846e))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x121812)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xba1340e80d)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0xf55e3258)) (leaf 0x1b235c698c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1fe1fc3b83f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0xbe57523a)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x4e01c)) (.fork (leaf 0x1722844c819) (leaf 0x1458da))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xeb5cf252)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x3ec3e07b8f21cc3585b076)) (.fork (leaf 0x13a24446885) (leaf 0x13c848))) (.fork (.fork (leaf 0xba15429815) (leaf 0x124898)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1fa3ec3e87b)) (.fork (leaf 0x15a2a452825) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0xfddf425e)) (leaf 0x1f636c698cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(inc h 1 1 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 13 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 120 [119, 104, 88] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(prev h 31 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 19 6 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 63 [59, 31, 127] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(inc h 4 1 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 76 [80, 92, 12] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 16 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(low h 123 [124, 121, 115, 107, 91, 59] (by decide))⟩,⟨(up h 70 [72, 66, 78] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [61, 62, 125, 126] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 22 2 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1fa2043e875) (leaf 0x10de14266))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0xb9d6c2d6)) (leaf 0x1de2bc5588f))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x1fe3ec7b8ef)) (.fork (leaf 0x16e2644b887) (leaf 0x142854))) (.fork (.fork (leaf 0x10215d) (leaf 0xe55c3250)) (leaf 0x1ce32463847)))) (.fork (.fork (.fork (.fork (leaf 0x1320640b815) (leaf 0x1fa3d45a875)) (.fork (leaf 0x15226448889) (leaf 0x126645274))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xd259d338)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x10218420821)) (.fork (leaf 0x1c230450899) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xfa1d432835) (leaf 0xf95eb3d4)) (leaf 0x1f23646a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x106181) (leaf 0x1378be))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xc4581300)) (leaf 0x1ea2d459895))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x670ae13c24045086)) (.fork (leaf 0x17626c4981b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xf05d93b0)) (leaf 0x3a03c0688ce19832048050)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x1622444788d) (leaf 0x13065927a))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xdb5af35c)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1f23d45c8b5)) (.fork (leaf 0x15229c43827) (leaf 0x2b9))) (.fork (.fork (leaf 0x1f22043c859) (leaf 0x105603262)) (leaf 0x1c237c6c8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 62 [64, 58, 126] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(prev h 2 6 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(up h 127 [125, 123, 119] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(inc h 15 2 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 76] (by decide)),(up h 122 [126, 90, 58] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [16, 32, 48, 64] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(prev h 20 7 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(bitC h 63 0 2 (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 5 6 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(prev h 18 3 (by decide))⟩,(low h 104 [103, 102, 100, 120, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 72 [71, 70, 88] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 12 3 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [90, 92, 122, 124] (by decide))⟩,⟨(up h 83 [84, 67, 19] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 60 [64, 44, 124] (by decide)),(inc h 24 3 (by decide))⟩,(up h 112 [111, 108, 104] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1ea394718a5)) (.fork (leaf 0x1021f43d875) (leaf 0x1338b6))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x11b806)) (leaf 0x1da2c4568ab))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1fa3ec7687d)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xe1dbc24e)) (leaf 0x19a31442845)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x3185309611021c41006) (leaf 0x13a844))) (.fork (.fork (leaf 0xba13425845) (leaf 0x122814)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x420740c815)) (.fork (leaf 0x1c22844f89d) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x108a0f) (leaf 0xf75e73cc)) (leaf 0x1c23646b8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1021fc3e841) (leaf 0x13683c))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x11e88c)) (leaf 0x16e2cc51833))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x64048)) (.fork (leaf 0x1762744d893) (leaf 0x14785e))) (.fork (.fork (leaf 0xee1a433863) (leaf 0xeddd43a6)) (leaf 0x1e2384688cf)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1f23d4748b9)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12d6534a4))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xd95ab248)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1c236450899)) (.fork (leaf 0x16e2a4538a3) (leaf 0x15787e))) (.fork (.fork (leaf 0x1f22043c877) (leaf 0x101dfc260)) (leaf 0x1c237c6785f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 126 [125, 118, 62] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 14 2 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩,⟨(low h 67 [68, 65, 75, 83, 99, 3] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(prev h 20 3 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [91, 81, 25] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(prev h 17 5 (by decide))⟩,(up h 104 [103, 112, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 124 [122, 116, 92] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 35 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 11 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 60 [59, 64, 124] (by decide)),(inc h 23 3 (by decide))⟩,(up h 111 [112, 103, 47] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x1f23c4748c9)) (.fork (leaf 0x1021fc3d86f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x820fc18821) (leaf 0xbbd702de)) (leaf 0x1e2304588a9))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1fe3bc6f8bf)) (.fork (leaf 0x1b22644b895) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1be1fc2f84f) (leaf 0xe7dc838e)) (leaf 0x3943a86d0ce19832c6108a)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c815) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x13623c45883) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xd4da2246)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x105133) (leaf 0x1aa34c2a853)) (.fork (leaf 0x1c62ac51883) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0xfbdf025c)) (leaf 0x1f236464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x1e23bc7386f)) (.fork (leaf 0x14621441803) (leaf 0x11d633270))) (.fork (.fork (leaf 0xd214424845) (leaf 0x120810)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x11221404805)) (.fork (leaf 0x13a26c4681d) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x12c828)) (leaf 0x1b2354698c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x1a62cc4b893) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xdd5b3364)) (leaf 0x10d1bf))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0xb0d5a2b2)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x107607262)) (leaf 0x1c234450861))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 16] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 127 [119, 111, 95] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 111] (by decide)),(prev h 15 7 (by decide))⟩,(low h 101 [102, 103, 97, 109, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 44, 76] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 10 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 2 (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(inc h 21 5 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(up h 119 [120, 115, 55] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(inc h 31 2 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 52] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(prev h 12 7 (by decide))⟩,(bitC h 30 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(prev h 0 2 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(inc h 24 7 (by decide))⟩,(up h 112 [104, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x1d638c51863)) (.fork (leaf 0x104a07) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xb55632c4)) (leaf 0x1d62ec5582b))) (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x110a1f)) (.fork (leaf 0x16a2744c895) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xe0dba24c)) (leaf 0x19231442845)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x1e23a4688b1)) (.fork (leaf 0x14e23c43883) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xcdd94242)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x15e23c1780f)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x1da1f43682d) (leaf 0x12d82a)) (leaf 0x1ee37c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x1f63ac718ab)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0xc057923a)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x5d03a)) (.fork (leaf 0x17627c4e89b) (leaf 0x1468dc))) (.fork (.fork (leaf 0xea1b432863) (leaf 0xecdd2254)) (leaf 0x1de37c6788f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1f23dc7a8b9)) (.fork (leaf 0x19a27446885) (leaf 0x12c6514a0))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xd85a9248)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x19a31446885)) (.fork (leaf 0x1ca2a452885) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x106a0b) (leaf 0xffdf825e)) (leaf 0x1c237c6d85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 1 4 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 13 7 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(up h 120 [116, 104, 88] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 8 4 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 54 [62, 22, 118] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(inc h 4 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 17 3 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 124 [123, 122, 92] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(prev h 35 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 11 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(conC h 2 (by decide)),(inc h 22 6 (by decide))⟩,(up h 111 [112, 109, 47] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1fa1f43a86d) (leaf 0x134838))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0xbad6e238)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x16e27c4b817) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0xe6dc6250)) (leaf 0x3a06c0d019231844048)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1141f5)) (.fork (leaf 0x11e23445883) (leaf 0x13b846))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x123896)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0xa213424845)) (.fork (leaf 0x1c62ac538a3) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0xfadee25c)) (leaf 0x1f23846c899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e23bc758cf)) (.fork (leaf 0x12622c42883) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0xc6d8630a)) (leaf 0x1ea2d452895))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x1422744d88d) (leaf 0x157ea854e))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xf15db3b4)) (leaf 0x1aa34c49853)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x1a625449883) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xf216424819) (leaf 0xdc5b1360)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1e23b4688cd)) (.fork (leaf 0x1722c4548a7) (leaf 0x63e))) (.fork (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x106605262)) (leaf 0x1c237c68861))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(inc h 3 1 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(inc h 15 5 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 21 3 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 65 [66, 69, 73] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(prev h 6 4 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(prev h 47 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(prev h 18 5 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(prev h 12 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩,⟨(up h 84 [83, 88, 92] (by decide)),(finish h)⟩⟩,⟨⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 24 5 (by decide))⟩,(up h 112 [111, 104, 48] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x1de39c718c7)) (.fork (leaf 0x1fa1f43d86d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0xb8569236)) (leaf 0x1da2b44682d))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13be704de))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xe3dc024e)) (leaf 0x3883906a0cc19031461044)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1f23d45a875)) (.fork (leaf 0x15226444885) (leaf 0x124e42482))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xd159b244)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x16210418829) (leaf 0x16e25c1b817)) (.fork (leaf 0x1c22844e891) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1ea1f43c875) (leaf 0xf85e93d0)) (leaf 0x1f23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x1021f430841) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x18a13422805) (leaf 0xc357f2fc)) (leaf 0x1141b3))) (.fork (.fork (.fork (leaf 0x1520c414827) (leaf 0xf3)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x153ea053e))) (.fork (.fork (leaf 0xde19c31827) (leaf 0x12b826)) (leaf 0x1e2384688c9)))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1f23a46c8b9)) (.fork (leaf 0x10e18d) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x12581a)) (leaf 0x1fe3045f8bb))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1e23a4588a9)) (.fork (leaf 0x15e2a453827) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0x1021e43a859) (leaf 0x103e00260)) (leaf 0x1fe37c6b85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 62 [61, 54, 126] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(inc h 2 3 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 14 6 (by decide))⟩,(low h 98 [97, 100, 102, 106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 122 [124, 90, 58] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(prev h 33 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 9 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 88] (by decide)),(cycle h [11, 27, 75, 91] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 58 [60, 62, 122] (by decide)),(prev h 20 5 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 64 [62, 48, 32] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(prev h 5 4 (by decide))⟩,(bitC h 24 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 84] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 46 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(up h 124 [116, 108, 92] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩,⟨(up h 83 [84, 87, 19] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(up h 60 [58, 64, 44] (by decide)),(inc h 23 7 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1f23a4648a9)) (.fork (leaf 0xfe1ec3b85f) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1822042083f) (leaf 0xbd5732e4)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x1422644a819) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1c21842e821) (leaf 0xe95cb252)) (leaf 0x1da3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x1f23dc5b877)) (.fork (leaf 0x3285509a11822c4100a) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xd5da4246)) (leaf 0x1f22e454899))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ce38c33863)) (.fork (leaf 0x15229451885) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xf21dc33837) (leaf 0xfcdf225c)) (leaf 0x1151d9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x114a27)) (.fork (leaf 0x11a22442805) (leaf 0x11e635468))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0xca58d240)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x11e21c07807)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0xf45e1258)) (leaf 0x1aa34c62895)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x13466127c))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xdedb624c)) (leaf 0x1822fc58841))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xb2d5e2ba)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x108609264)) (leaf 0x400708de1b836050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 64, 96] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 76 [74, 80, 12] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 16, 112] (by decide)),(inc h 16 3 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(low h 69 [70, 65, 77, 85, 101, 5] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [84, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(inc h 21 7 (by decide))⟩,(bitC h 43 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 66 [68, 70, 2] (by decide)),(prev h 31 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(inc h 7 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(inc h 19 4 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 13 3 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(prev h 0 6 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(inc h 25 2 (by decide))⟩,(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2a3c54f8a97153203842b689469f132b8456f8b251646295452b80e30ade251a7c1cf851f062c827c2cb131e962c527c1cf831efa3e045878b1115f22bec7c28aa1158237d45788f8795be268c5704df59bea2b5a7c2cafb15f22a5c4cd8a989f033df47c08aa69efb3df47b98a909efb3df46fe8a809efb3de47be8a709f073dd47c14f799eea3de452f4f759eea3ddc5254f759eea3dfc7b88a35146e28ac5168a1d1412280c4bb8a049f073e0c7bc8f7d1f023dcc6fe8af71bea2b5c57a8ae115be297c5388a8115222a9c5608aa115462a5c54c8a8f14fe29bc52e8a5514ae03942b989469beb3e047ba8f771ef23df46fe8f731cfa37d47bd8aa5146a2afc5258ad914be2aec5388aa115022a427c0cf811ee62a4a7c0cf811bfa2a0a7c0cf7d1f0229ca7becf791efa298a7bccf791eee29327bccf751ef228ea7bacf7f1eea287a7bfca171e8a28627bdcf7b158d3e0e7c18f731bfa3e047be8f771ef22b6c56e8ac71cfa2afc6fa8aa515262a0c5398a63149a28e47bdca2b130628b26facac7152e266454c4e7d958e2ab44ce8aae9f073e0c7be8f811ee637f47bb8f7515862b145568aaf1cfa29345318a7315062a4c5528aa7152e2a445408a7114be292c6fa8a1f146a02945154df5942e37d450c4e7d9ef23dd451c8a3b145a287c73e8a189f073e0c7b98dfd1f023df47bb8f791eea3dc45548aab152e2a4c5418a7314c2298c52a8a4d147228ec5158a21002a280c5044f7d9eee3df45274f7794863d1c5224f839ee63e0c54a4f73950e3d445444f839bfa3e0c5424dfd94ee3d2453c4f839f023e0c53a4f819f023df45328a6714aa293c5218dfd14893e0e7c18f8114d13e0e7c18f7314a53e0e7c18f7714813e0e7c18f7b14513e0e7c18f7f14293e0e6f68deb14013e067b98f7d14a13dce7bb8f73147d3dde7bd8f77144d3dee7bf8f7b14253dfe6f58de913fd3df67b98f7914793dce7bb8f7314493dde7bd8f7714213dee6f48de713f93de67b98f7514453dce7bb8f73141d3dde6f38de513f53dd67b98f7114193dce6f28de313f13dc66f18de113ed3db67b68dae9edf36b47b6c95d1b553d867b08c949ed73d846494f699ec232427b3cf61191d3d967b08c8c9ec7322c7b0c95319113d7e00489c100153d7600489bf00153d6e00489bd00153d6600289bb000d3d5e00289b9000d3d5600289b7000d3d4e00489a900153d460028995000d3d3e000899100053d36000898f00053d2e000898d00053d26000898b00053d1e000898500053d16000897f00053d0e4af895512dd3d064ae895312d93cfe4aa895f12d53cf64a9895d12d13cee427800a9e7321340054f379096002a79ac84900153cce423800a9e6321140054f2f9086002a796c84100153cae412800a9e53208c0054f279042002a792c81f00153c8e40e800a9e43206c0054f1f902e002a78ec81500153c6e409800a9e3320440054f178016203c0044f15801620340044f138016202c0044f11801620240044f0f8016201c0044f0d8f92001a785c7c7000d3c263e280069e0f1f0c0034f058f82001a781c795000d3c063c980069dff1e440034efd8f1e001a77dc78d000d3be63c580069def1e240034ef58f0e001a779c785000d3bc63c080069ddf1dfc0034eed8efa001a775c77b000d3ba63bc80069dcf1ddc0034ee5800e1dd40024ee3800e1dcc0024ee1800e1dc40024edf800e1dbc0024edd800e1db40024edb800e1dac0024ed98e9e000a76bc74d00053b563a580029da71d240014ed18c4e000a767c62500053b3631180029d9716e40054ec98b6e002a763c5b500153b162d9800a9d8716c40054ec18b5e002a75fc5ad00153af62d5800a9d7716a40054eb98b26000a75bc59100053ad62c780029d6716340014eb18b16000a757c4fd000d3ab627d80069d5713e40034ea989ee001a753c4f5000d3a9627980069d4713c40034ea189de001a74fc4ed000d3a7627580069d3713a40014e9989ce000a74bc4bd00053a5625d80029d2712e40014e91896e000a747c4b500053a3625980029d1712c40014e89895e000a743c49500053a1624980029d0712440014e81891e000a73fc48d000539f624580029cf70e040044e7986fe002273bc37d001139d61bd80089ce70de40044e7186ee0022737c375001139b61b280089cd70d8c0044e6986c20022733c35f001139961ae80089cc70d6c0044e6186b2002272fc357001139761a980089cb70d440044e59869e002272bc34d001139561a580089ca700241a4800a9ca300241a3800a9c9f00241a2800a9c9b0c0c0024e4b86020012724c2ff0009391e17e80049c8b0bec0024e4385f20012720c2f7000938fe16a80049c7b0b4c0024e3b85a2001271cc2cf000938de16580049c6b0b240024e33858e0012718c2c5000938be00282c3000d38b600282c1000d38ae00282bf000d38a615980009c4f0ac40004e2583260002711c1910001388608f80089c3f04740044e1d8236002270dc1190011386608b80089c2f04540044e1582260022709c1010001384607f80009c1f03f40004e0d80da0012705c06b0009382603480049c0f019c0024e0580ca0012701c06300093806000805f000537fe000805d000537f602480009bf7011c0004df9808a00026fbc029000137d601380009be700940004df18046) (ReplayFast.packedGroup 6 0x258441b88e4a23f1d7c3fc511d81de251a88dc07d00de3cf288cc6470d05445e4a6863f0dd21a7288ac225042e089c4b1894f11ea24fa7dac9610d6e3ed2889c85f12b5444613d8956a21f160c4a3510d88ba090a885c87310da3d0a884c1e71299441e2a7855b12cd441610e824aa207251c8558f3f0aae160a827c5d7209d440626184c912cd43fe2d285a1049143f67ca80810d0143ee316895aa1f325142678709090143de10e8248a1eb21dc4388f42a1df04a487750f38456087485690f18c7e253a877c12b025e2514876c5190ced41464a690510d3943ae4b0889711c943a628c85c90d01439e3db90e585e6255a871c1e512993eae7d58960a1c325144bd90df8036251286ec9570e12128c41f87590e5943468688d34a19f433c6c050dba1a234da86cd0d11a71435e8678d82a1ab251c869c55f0b0143466988f571a65433e6be8f5d1afd43364a6822503c9432e8558f3f2193190c340507b8c0641ea863c225129a089410e822b129e431631f869aa11f423c6a450c3a11e352a860d08f1a9942fe6ab832f1ab142f644b88992177072c4a550b9928e15f42c08ef11d3e3cfa85bc94721563cfc2ab857ea16b087412350b39eae3cf2858cf5b06a942be4a385630b0142b636a894ea157142428f8f3ea15307b44a650a79eaa0e6c16650a58eca1d7c851c28112ad42861e781b6a13f158406b894ea13b1d643fc509b84fe255a84cc2e505ba3cf284bc2e105b23cf27d7cfaf12c13f1e4a7894d0ca63f1a84ac5e502aa2532849c16f070a061a848cf5b07160d52847cd451eb2351a846c3a52117229c4a550258c1a4092844c951021e090a739c44b1ce6113a843c1a103a942164748960a10725140408135002d42063e98f3ea0ff258c49f893d1da23b644b3507d927a258a83dc5ff1e8541e64a5863f0cfd41de7ca85130a1e03bc83ac04f128941ce31f867ea0cf3d6c42d9066a0cb258c49c8f07127d418e10e8217043e41148319064a0e3399c7a0506f8f4e1e7479f506d862a246a835c033094a2512825c799209541a631e895aa0cf1c5440c506392c6225c4a688b712b620c447787992096172c4a6864320c61a6a832d045043e085c10e90651072256a832c963129a22dc80e90651e8623c449f886d12b541964b18897129a22dc47785e320ca1a74321904b92c61e8c825506592c6253477c8ef30d2e3c9c49c50639d3a1a0a830ceff20bf3a7479f505d929a1a7434b864320b73bfc79f50598f9a3cfa82bcf95205a071433b50559e7e190c291869aa0a704a44a45051a03a413e2f18f42a09b14b434d504b9e7e1f34824c8f31279411e41788351e85411635986a712a2085c4a650438f9a1ffa820c8bf117225341e58962a07f01ec0e5503d86320c544a384d712b140ee44b8920a07300bc04080bea06f252409e8184a06b0fec4828962a06725240c5903182d240be0b78f40a05b04bc2e98948a057253c47e856b0da940a63d887af0f5202fc01d8956a04f01644ac50258c1e05ac811cf431eba3d02810c1cf1295407e2278962a03b25342eb86410d39406e1c78863129140661418956a02f227c1d5894aa02b377c6f74f4f9e9e3442809cf4f1a1d40467a78d0ca01f3d3c6854f4d9e9a2f42806cf4d179d402e7a68bcca0133d345e550079e9a2f22802cf4d178d3e0e7c18b5c9f133e245a250039f122d0a800cf8916813ffe7c48b3e9ffb3e2459e4f859f0a2c7a7fdcf8516393fe67c28b1a9fef3e1458c4ff59f0a2c5a7c0cf8116193fce7c08b0a9efb3df45774ff19efa2bb27bccf7915713fbe7bc8ab69f2f3e5c54e4fed9f2e2a6a7b9cf7315193fae7b98a8a9bfb37f453e4fe99bfa29ea7bacf7514d93e467c88a5a9fcf3e4452c4f779eee29227f2cf77148d3dfe7bf8a1c9fc73dfc50d4f719ee2282a7f0cf7114113f7e6f089f49fbb257c4844fdb92be231a7ecc95f11553f5e4aa87369fab255438f4fd392aa1c727e8c95f0cb93f3e4ae84089f9b25742034fcb92ba10127e4c95d07993f1e4ae81b49f8b254c0084fc383a6252a7e0c02112893efe1dc894c9f7b07ac4a64fbb9296170c33b4fb99296089410e894d129e18fc33e4fb7842e07aa7dac89711d53ece4ae896111320eba7d8c75510f222427d7c89711c93eb64b086af1f5722dc4734fa9812e01ec16f80c49f4f176c2f48f429f4b255c3ae876512b2095413d4fa3912e22640e74fa191ea24727cfc85f10c225247cec1291f3706640c24f99929601ec0e74f4f9a0e3d3c6844f4d97863d345e24df597c206b45f14f819efa2bcc7c08df49f27026404d894d1e7a14cc7aa8f3e9efb3de47be8f929f033df47c08ac09ef33e5c7bc8a9e9efb3de47be8aa29f2f2a5c54c8f9580fe251c28e808512893e4e55e8ad315aa39f455b4f799ef23dcc5474f799ef237f453f4f799eea3de45374f759f223dd452e4f9194aa295c7c5cf8b128e134426c894500ae25227c5c05300b6251426a89489f073e247c18b469f132ce47a98b3a9f073e0c7c08f7d166a2c8c7c78f8915ae2afc5608aad1542028c54b4f899f0a3e0c7ba8f791bfa3df47b98b351f1e2cdc58f8f8d16162bc47c48a5d14de3e2c53f8a8f15453e3e5928b2313422b1a7c6cb2516462be44d28afa9f173dd47bc8dfd1ee62c945918af115e62b7c5708ad3157a3e2452e8a6f14fe)) (q (ReplayFast.packedGroup 6 0xef41f952958b1215f492b810500f6253c12781f320414a4e7568f3ea5231ff4947c57d0b023c24855528d842e092a945cf5d1e854a2642e8924a50f07cc92752858c6e090a941c217043e258c4a688b712794a067608f42a4ff21744ac527d8b92170c2e689451292013c0c3527b929206240c2813b204949e62af90aca4ef1f343fe527592961a0487485c3206e2512939c94b2216494c938c6410d0149be79c8f42a4db190433d526b87f2253a8a3c96105e2107420c895b07de271c8a3924f24d311044b19249239d451e4b082f1083a10641f4895b06da0d9c4e39147129e0fe41fe89631e823d4c8858859124a228c4a581a9232604943168948a28f10644ad914703fe493a8a3c96105e2107420c895b07de271c441863d0c6e493c49282430882451c774923b12c63bcc3e689371e7e04144a392570b06499e75190aca4cb3a9475490aca4bf497c4ac5263820a01ec05f52618c7e1a028a3c44112c6451c924893ca46b01cc91a525f855209dc153525d92b225244a2803104aa0a9c73b92551e81496e7038f3ca4b31d748b3825512b1495e2ab855f1e7d419e2e79066a4ab049c0c38e210039494e2e585bd221549360d4924ca4a304d44a2524f8c7a18dc125524d824a464a925c4851289492611386f11299491e4b0837307d149164a68f43209e195434e52438c6a256a920c5c70b8642ea8cfc959061a467c91fc2850512259291ece411c9a03da91dc10b0b4a251a91cc3f7089d48de4a5868113ce19e291ac125035e07527f9c5a10b4a090a7c0c51123713f863ae895a9ee33a9479f517d928e45f407a8f8581a63cf27bbc9450aca3a2c79f84871dde12227c8c1a1035a253435688b71f1b413c34e4f7b9ef62b3a7c1cf831f133e247c68f791f2e3dcc6fe8f751f223ddc7bf8a3114563e145988b231fde3e3e0548aac9f1b3e347be8f8516623e3c5674f8d9f0a2ccc7fd8b311f1a2c1a7bdcf7b1cfa3fbc5684f7b9ef63dfc5188f771f223dd46fe8f731f2e39f45594f7f9efe3dc47ef89f313e23f84501897114093e167c28f811fe22b8456f8ff315f2268c57d5233a46625243178bd2a46746c45e95231a462253c919895118ce087c6325231a462258c63386eb18c948ce633918118c948c6633917f18c948be6938f551a5148b66ba8f5b1aed48ae6c3895b107a3612914cd8d1ebe363a912cdc91b964894913c8ff129d48966e591551b91488e6d8922312c242346d952239b6222646d951f99b7236ec8fc9201a28e258a8fcd1f924022582910c1a1039d487e18c891ca43b06a40e6521b8396252a90cc5031e7d485e0928f40a42b256c41b8890a427053c0a48964a423325c3858c98a41f32bc65887290e4a259a906c09101262592905c69b129948264a78567240f19248565205848e2542901c64503662532900cdb9077636ea8ffc681129547f66ec8ddaa3f743cc4a650ef825243bc4a551f99b7241046dd51ef876a47ba8fbc961077e0fb28fac211129d47ce4a88461048547c60a2814112c947be1e091c4a3db09b44b251eb828e05447a051e993be22428f3c3891e8147967a28966a3c7118422d896123a347444b151e1969204e45a551df9d0a259a8eec46112c1476e0c68989031547665af85e516c1475e2f08966a33b25248ce818aa3ab12044a251d3843a085c10f8963129a474645b91c4a39f258c8a391c4a39b0924230883912c1472e13e8975203147267bb8f90a38f258417683eea36b251c02791b4a38b24fc4b151c3929606848b851c1929604a48c951bf992e1c5c64c51bd995e32c4132827112c946ee0d08fc2a35f46bc8d551b98a4614a479f51b7916e250a8dac089223946ce4a08962a363067431c8950a35f25644e78744a35b258c49d89eb128146ae3a18958a353087410f91a79276258a8d2c5671e7d45f64a38075019a03d28c0d18122f9468e1d2839d123d46863af87f8a33f2564154897b055d46764a489790311466e36f86e3129e06844a6519986560cb479e5197929a1a744ea8694a32b18342ff89490332062a8c9c1d1129543b62e490eca2af455c04b80c0a3231d4c8c7c7d50ff946364a580732041462e06580cf1e7946260a581431e81455e89d80bf1326455a8c3c3b907d546160d081b30d01460e4a581a103a1460611686e1129d45fe115822f12a245f6372894ca2f701640775179811a01c4063503b91ea40ea8bbc8ed12c145d606a909f1e7945ce3fe8ef30ff145c60948fc2a2df251c078899701e545b64a284891396120a8a3d147118a25328b5c9e3112145a64a3805101e1459e3ae876522cb0a944ac516385da25828b0c1571e81457e2c38946a2bb0b9c79e515b92c2025c0468f3d07360b9c1f750f1a1e225328acc07122af020c79e515591ee100c4b1515390a224828a8c96110724104475514f866e25928a6c2a712b1452e8178210a29323ac4b05147a0820f144b0514581f2251a8a1cf0d1e7d45063b082bd12ad380e7198e431c063cf289fc9610f6e448289ec8e512c144ee0608973018944e60f4894ca26f0fbc4e183eaa26b20f441c913387d62582898c20f129d44be42e895a9f3725240958f9aa25b256412e82a4a02f0e7c80b8960a2570954152512992c608941dc901ea24f1e843cb8f3ea24b251c2c189cd0b01448e4a48185031a386c7388f40a243) (q (ReplayFast.packedGroup 6 0x4b82916cd7124594b9e97392e2a5d34ba4972522fa45e4bfa973d2e721814ba697490c2a45f48bc84752e7a5ce350a974d2e91a8148be9178d3ea5cf4b9c86c52e9a5d2436a917d22f21a14b9e69292e6a5d3348c974522f9a4248ba7b1cc771ec54bbe97792d8a5e34bc497552f3a5e64bb2983d30726054c269849230a6034c046209304a61730649854f4d9e9a4b6a806d00d25f5402e80592fca01340249885007a00e4c4a919d233175a40127fecb271ff93fd657e8ff49eeb3dd47cb4fe99fd23fb27bacf751ee53fa67f48fea9eeb3dd46fe4fe99fd229ac7f38a2f1fc93f8e7f18fdf140d489e8aa92269eef1eb44ab5291a522251a8e6d1cd12a1432e865894a9d233a447bb53d58c7a256a999d333129149462879250a577143c95d5283843a4a0a813c85f204d4f4e31b895aa2e345c44a550eda1da252a874d0e9129544368868950a7a344144a85093a12625227d8cfb112b54f3e7c584dca79b3e2c26d5073a0e6252a7d2c75f1f4948f691e8946a2d745ac4ad5137a26e2582870d0e11f8139ce7398962a7973d6418253c98426253a9e3c20d129d4f162258962a7871b644a753c18e0a25429dfc62112914ef6448895a9e973d2c2ca53bb8d9e253a9dcc6d1129d4ede369894ea76b0aac4ac53b3830e25229d8c27d12ad4ebe1f48960a75b24e44b153ab8b06251a9d4c01912894e9e34b894ca74b239c4b053a391da25829d0c6d7129d4e7e33d894aa73b1a544a6539b8d3e25329ccc69d12994e5e34c894ca72b19fc4a553938cfa252a9c8c57f128d3f268208fc89e8f3d1c25f538f9eb21f2a9c6cf530b754e2e7a884fe9f27023c7c953899eba209a9c3cf45092d4e167ab82d6a70711344b153818416253a9bfc44912c54df62288962a6f71d144ac53798e66255a9bbcf5b10314dd624189449e933d240305373831625229b8c24512a14dbe0c68948a6db06144a4536b849a25429b4c24b12a14d9e1f68960a6cb0fc44b0536391ca25829b0c24312a14d7e1248950a6bb16044a3535b8afa251a9acc585128d4d5e2448944a6ab121c4a2535381e6251a9a8c67912954d3e33b894aa69b03d44a3534b855225629a4cf5505994d1e1578958a68b0ab44ac4fdba0823f6a9a1c01f12894d0600b8944a67f1cbc4ab533d8e62255a99dc72d12ad3c9e79c8f26a04b05d48125339834e194c4a65337929e3b0476186d6a66b3fcc3fc5333826a0612998c949253206140b78169265f395c7a0532d923a24b4401532b929a1a8c80e532990ea259a993c74112b14c960408031017d40d68aa9035129d4c8e44b891aa64318b44ad531f811a025c79e531d9eaa1e0a98dc217044a253c47a8962a633085c112894f1f42258a900c87910f6259a940c96108b20ee49594f279e4e4a02820d04124014c5e4a5850f0d6a3eea7bfcf7f14654c567bf8a30a46748cc5ea5313a4662f5a988d23317b14c3e6178c32a61b30bc61a530b985e30c2984cc5718b54c1e62b8c5ca60b315c62c5231a46231aa981d23118d94c069188c68a45f48bc69552ff9a9e3542916d22d1af148ae9158d88a45348a46c85223a44636d28fcd1f91b7948969128dcca5fb48cc5ed52fba4662f7297ccc2f186d4bde6178c38a5eb30bc61d52f398ae317a978cc5718c14bbe62b8c62a5db48c463752eba46231c2974d22f1a594b9e9178d2ea5cb353c6a952e39a9e3552970d22d1af54b7e9158d8aa5bb48a46c952dba4662f7a96cd23118e54b5e9128dce9f133e245ac52d5a44636da969d1f91b7d4b467c48b5a9f073e0c5ba52cf8c0e18047a152cd824604cc7a04e3f9c7e38e40625041877641044b052cb87260e547a052c99f1601640278959128a1c243a050279292218442e902703094b1e238846d12cd4b1601d803d0e594b0e4a48059071a0612960d18b041d4afe80b839d11c94af64a3830f019e03d295dcf950a3202fc0178944a573043c08889ed24ee449a95bc5c90b8625144a4804f206d4ad64b18ef31dee24f2959c3ef12c14ac64a58f9900f6075c06252af907a256a8a3c3e912c14a9e95391b1228e256a8d2d0ad205646928a3d147128e1064956c1050c6e090a955c8b722914aa60eb894ca54f43ec4a4525192963e54286925103954a9691d8f9ea547127c4a2529d894e126c4b3525d916e258a94dc5bf0bf9451e8a387af0f621e8c4ad89c72536252c44b892510ba2164428885f250a497291dcf8b00b215f2942c94b0d6e43b292ec94912b2252c44b841f083a10844a280550d6e49747ca8677236240da92ec9591292251402a8255054e3924018894b01860b3400b801f027604f4703925d0cfe3cf47ae80971e8619044a6529ba28e1ebc3d887990f46256c4e3929b129e495c94289450062020405f923b020a16047c5929d026a18b44a4529d928a42f400b892504aa49fa942d1470f321e8c94d894f24ae256c20c92851fe64a748d88948a5433c9c7a15285a24a04148349284a53f44942c089451f164962943cf8b099a49644a25295810e3cf294dd14712b6106494d9063249d4a6e8a3929b253a46c44a44fb79f6e253294ec63512b54a6e3cc87a312b6106420f841d1fe64a6c3188ff312b64a747c592951f2a4a1c810529d92b64a640fc924ea537092c12181f303f204148108f95010215f44a28f8b099a4a660c48948a52f) (ReplayFast.packedGroup 6 0x2d840a68b5ea3db098c8f64e3792ae4ec488882671c6d41663e89058a12b42548b04e6581663f0a838c12520e239947a05071824a41c47de512b92b20154895545395c2034456f5451996209bc657544fa27239ac854512ba256256275ed10b239d3afe75f8ebd2741513675f8ebb2731416e752905aa8973b0c9d35449928a492c4e79356a88f22dc9055445a6724e8270ece1d20e1509e7c59426a887068c7e154418346464aa1fc8b71299486628a9218a87b4104884543ba2164ef2a1cc3bf226550ae4298f42a86b355ca1a8d58a1af226c4a48963129e19a409493a126e6183c30692ff9e86442c45991c4a86b1f7ca1a4dfd86e20dac7a052dd9b3e21f46ce4f7f9ffe3dfc7fb900116a64b747fe8b7f2606401c6fe900316aa2db45c28f891ff62dcc5c38fe717424b8c9ec92ff173a433c5fa8bf121ae30346048c0525da4bdc97c930d24624bac96c930927ba3dac7b48f65194e328c6508cbf197632dc66a8cd1199a4c446768ce9285550de88591a6a42722ec7a151f1a3e2484c7a054358fba3cfaa19c94f286340949d0542d998232f49f0942ca85f22cc8a4542d99aa33446758ce728574bf4a14d2fb1a3634649f18fed1ad2401271bce371e79509e30e936ca84b00d44a2542387864acaa10c9611c7e507e16f9366a83b0bc43d889609eeb332c67253ed999633827b1cc9d19653d9e64e8cb8a6034c047b350d1a1a23d8a914d3011ec54c36600930ca61730049855233a4662f9a86bd0d717d94b7e96f8b94a4572dec5ca50c1a5be2e6a981cb7b17353fa65a78b649ffb2d3c5b552d5a5aa3ff27facff51ff94c169828fe92606434686890c3a186430497fd2ff21af435c91592dfa5be3ffe7ff9228a52345cc9484fff9ffe4b7696a92dc9d2315a474852d59ef64b52946d28d12a13dfe7bf93eca62b4c547ba53e5a62a4f927bcd3151ef1488e98a9222a8374c549f65305a62a4c127f4d3151fd14c0e98a9302a1a34c5486850c3a62a430a860d31521814bfe98a92fea1af4c5486b522ba62a48aa96fd31525bd48a698a92289fff4c547ff52dda62a4b7296ad31525a9472698a91c8a3f34c548fc4f7ba62a3dea9f4d31527d14f9e98a93e6a8331bf448854178fca1f8aa0ac7e50f7d504e3f28722a8231f943b4540f90fe1ce2a06c87f0c25502e43f84e2a813232c456540791961c82a02c90f1219500e11a83d0a8030ce419453ff8672027a9fec39702b54fee1cb8042a7f30e5c00953f7879e0ec29fac40f01bd4fce48588c8a7e3242c37b53ef881a102a7bec40d01b93de67bc8f7ca4473de491153ed9ef22ba27f7cfef24454fae7f78ae8a7d33de49f453e79fde4f9a9f2cfef27c947268e48ae4a3f347e45724f759eea2b929f4d1c915d54f9e8fc8aeaa7cb3dd45754f7b9eea3dea96bd2d71ba93dce96b8dd29edb368c7b652e1a5c2366a802d0051b354b9e9738f72a6274c4c7b953e3a5ce35827a7ccf11e9d4c466789310a7c333bc98853df998a33629eeccc319b14bbe6628cda9ec33d846565231a46232aa97ad2f525dd436e86d92eea5db4bd497653dba1b64bb29eccbf918214f5e5fb8c109fbf2fe46094fe597ee304a7a6cba51e993f9e5d38f4ca5cb2e9c9724f839f062e327fdcf8317153df67be8ffa9fe33fc47fd52239efa488a6fecff1244547268e48aca9eeb3dd456551f99eea47e27f5cdd71bb53f8e5018fe2a5a7280c9694f97940a4b4a916d22d1b314ba69748f969ee74ba46b14feda5d23572917d22f1ab53e5e9178d5e9eeb3dd45594f799eea3de28e4cf7523914b5e6e392d6a44b37149124f6d9b523db27b7cda71edd4b866b792e0a00b35b497052e79a3e4b9a989cd1d25cd3d3e6828f4ea623340c7a750139a02404a97eccff2025404667e9010a5f733ec808500f99f2403a96dccf7201d4c169828cb49fd33fa464f53059fd2326a7b0cc871ec148c66428f609ed7320c7b54f6999023da27b3cc7f1ecd3d9663e8f66a6074c0c7b24f6398f23d927f4cfe91ec54c0e7f48c7aa5df315497752ed98a64bba978cc5125e14bae62792f0a5e7313497952d998964bca983cc49260d4c266239306a1a34344984530198864c227f4cfe9260143467f48c44a5eb30b497a50db98564bd297bcc2925ed436661392f6a5f3309497c508f98464be2986cc2126194c3e60f930ca187430c987530b98364c3a7f4cfe92615430e60e8fe99fd22ffa860cc031fd33fa45f252ff9fd22fa27a6cbbf1e994b965e08f4ca01b2ef480652e397764032805cbb92015433e5db900aa0132ed480450079766402286bd0d7200d48ce5d790069fd33fa491950d797623fa67f48b92a4572e5c7f4cfe916f14b7e5be8fe99fd22d8a914cb671fd33fa45a64fff9fd22d42801cb2f200540065969000a5bb4b747ff4ffd96523ffa7f4cfe91ff94b767f48b2a9ff72c247fd5223960e3fea7fccb051ff13fde5818ff8a5ab4b547fb4ff595fe3fda7f4cfe91fe94b565808fe99fd22b8a7bdcfe915cd3de67bc8f7a9fdf3fbc7bd4fe99fd22b228fccacd1fd33fa455851c99fd22ad27bfcf7f23914c5698a91c8a02b377480a4fe393e23f8a969c9f31fc53db67b692d29edf3dbc8fc4f6d9eda4b527b7cf6f24454b8697092dca45b48b491452e1a5c24b7a916d22d24554b8697090d6a45b48b486752e19ae6)))) (q (q (ReplayFast.packedGroup 6 0x1ea44ab87990f4604144a3891b123e21744308959293e5334a6c9124a9b725444b094db29aa20e44ad54d592c6258444b894b112a043c082894729aa4e9482187ff1dfa524c92b94d929bf085c4a754d5912e252c44a8105128e1e64a499257129e085ca6a54dd899e4d62a6dc961112e252c44a8951021e04144a3822512b620e4a6b93a50ffe524c7848efd29b3495c4a78f3f0342156489854d7912e252c44a89470f32524c92b894f29ab068489894d38ac6156479f54d19e5a4742a67c02d12c953364a2803104aa015484154cb929e06a4a64c16923e9531e4ad87570ffa3b649de54c590a2216482754c3928a251ca6084c1098e259aa60c945128e141c9ac8eab26ad52762a6949ca97f175c88554bda74e3aa49cc54bb8a0e4d62a5cd1ed2761523e44b894b0102523aa5bc9470a0e13049ac54b5a35a1f9c9de54b3a6d626b49b054b19eda3dcaa57c17923e940be4a7894b232647d40928137205d52b62a8855d12cd3e3e24c8966a7d7506c9f58f8f14554ab664b8257193152865c88171171d52762aa8966a3af18ec4ad548592922584a4291d7229e44f441c895aa29f25344b08951229e043ca4e8963116e4e9441c895aa29f25844a6941712c63eac41c895aa82f256c8bf895112c2225441c93a51f5622f431491b10c764dac0828103021a251c3ff946129263ae478492571e7e253c37985550ab21bec4b393c7282e3d140b68167229e1f828ebd485129a25244b091d7294225849568963116e452441c895aa55b2544087949ca94325844a4948523ae2534a508963116e452441c895aa94345fc4b087a912ae1e643d1894912a2256c41c9149294222ec3468693255a04148d8936aa55b252448d891f10b2218442e8f43293e2564a4a8f3f23624ab2a55c25500aa4d02956c947294644949ae89451f164ccaa51c94924ae3a7c2ac8eab129e48ec9e3936d02e204e49c651d792a2475c087949d12c649248d8936aa93b25448bf845b26bd475e4a891d712c64924a4e548d929a3c344788f3f209e3a949cb549d8f32254444b894b112a224c46688d5129a256c8d8936b020a251ca499499290e21448279397111a3a9493b8f3ea3af1e644a888971296225444988cd11aa25348bf895b23624dac082894729265264a438851209e4e5c4468ea529121ff2a43d493112a224c4a6891d290e413c7868f71272d524e44b94931295524675293aaa90f251c4ad88971296225444c88fb1e6a23e44a793bd1e7e42e431d86290eae521c7ca85072921521e4a3894d2756521c7458ea50a9a475c9cb548592922584a42949d291a25344b0891b123e3cbca518963116e52a68a4904b106a20bc92254a3923625843cc87a312a2043c873894d08b6528c45d94a910b2256aa54c95126be0874a5451e392b6116c4b188f110da478aa46c951112e224c4668899291a116c8d89088a93b2524a42894d12c2526ca4e8963116e45248258835105e4ab2a4ec94912c25214a4d87a912ae1e643d190e7129a528c45d895b12a2527410e94a910b2246aa54c94f294225344a8904f1e86525432794a52735529e9ea9360a94b247c47e8f3f1d3a14b475293ab020a01ec06254a392c2452441c895aa93b256ca4e885912355276a50894d293a52547a154a192b6214448d5495929619042de9394a93b256c4a6949d292a246c48f885110c2413ca4f8f3f1d3a3a8c9cd549f928e3c1c786929f0ff952764a8810523624daaa4ac94d128e246c48f93ab10a25264786904f1e7e3a949cd52ada48a23c448f549b8f321e8c4a8889911aa233444b8893129652344ad91b1293626b410e92ad2929526e4ad8951112e252c449936b020a251ca4d8f9528fe42f479f8135128a4494a4c8f090aba525c3b187fca937251c4ad935b27563a2ca4c863b292d526692b894f035a3ab489885631e7d525e4ad894d24164e6475a85dd0bc2413c4b388510eae21bc9de5495929e251c92b9493a75644947ca9491928a523e09a90bca91b1e8c4a6896328f2412ca3f94872732413c47891d11e5a2472a3fcea328fd521e4a581ad1d5a408403d8583128d52164a6896112a2256c41c93a5227a22dc4b1948508b646c4844548b81022512a42c951112e252c4a68895117a52147ca90bd026a2514a458105290d522e4a385070ffe4494a44cf091e7d52164a888971296253444a88bd290a04d44a29483020a521ea4391b126c1520e4a689470ff21ffca30935b27561d8c2608eb91e123cfc7569482a90f22dc4b18951135a46c49b55485912e252c44a90bd290a01ec4a7894724ae160aa42c8971296225444c894d217a464c040807b035a25144a387f90ffe51849ad93ab0ec6130475c8f091e7e520e752939b290317748eb547f9d3a482aa3ec94d117a3bfc9d3547b8bba1784883547992c625344a788f520fa41643289265241551de68d8cd128eb4f8c673900528e74bec6b48d191fd951c68d88948a8df251c8c5934ca0ef41dc2878946a8db3cfc328939aa8d7094c8584e119f6e44e46f98e1112c951a6307860d1e85519e2e68139129551961289348a397472c4ab5463928e1334286935aa8c31d5c3fc545fa0b21ffaa2ec947098a4d642aa855d1e7d516e8bf8962a8b32e449678b8ea8af02cc85d50758a1e144c83a8946a8ab2f849018be2a1eb367c87a8d9ca2c3) (ReplayFast.packedGroup 6 0x4b1444b903b22a6217442c902712b204a48168059223a3e5491b86471e86442c4599114a58b251c4a5812900f646d488e8fc3128a01640eb895929da0314063895721ce20dc3ad870925895436284851f20e242aaa85d12526ba25147c58f9a9bef416445a907c9da752144a489610d6e1ab44a68ed31bee46c44a58951128e041403d911d1c52256a733c7590f521fe2a83d06b145938a64a8810526d64c6c4a4805912b221744914df7929252144b086b713c21ab476991b11c75389e4ac934b22ca094491f4e559e7a4c7c0d291389cbb043c08180b1015e028ca7290a9289e3d0472e8e55213644447138df712c938ee4a6895129f238ec4ad4e6391ea247a71dc94b129225844a8936b020a043ca72895726fe246c430885d12b2533489294bb27461ffc3fc8efd24ae146c98e923b0e36459aa5dc7990f46495a9bfc10d0206043c082894d129625244a794cb034244c48fa93f702da059c0b7894522824dfca5d8f41026e0eb472e8e551cb23f0c9b68f95016202bc0518f8b213644e49ac8e3b22e952ee4ab894d289e47b404980a901562594a5d93b11cc6397c7de54bb856e0ad43fc917324ee25643d184cf297541c63cc945ea6ff25244a5894d129e06849fb894523ea05bc0b3816d2262532c082937f20e23f0c7ca80a326b2513c7c584cf1e824db4708c38b12b141c64a681a1026e41c47a080ab289d4dfe4b1894f129625340d091f502de059c0b691312996255c06b80d5213241c47e18087014645d41e49138a0e3258c4a681a112ae0434081813720e23d041e3944f23da3edc9bf8e110152398c71493b0a283252c4a6894f034240bc8a090209da725248d88ed2aa0b069c0d093b8aa07069c0d090aca47f024c048923f263d3b4e4b09485119e1ab44a689511da64dac88a950326d54fae9db8ec72159540e4a893191106256a7f7c49d09324802769c961112a2364356894d12922544082810f128e524c7698225042e258c4a7855728bd3b4e4b088d912a2043c08289470ffe252435b86ad29263ae4784894b243604dc09281390ff23b4c6b28af91a7a225444c8b7723c23e247fd8c17129a2ff45928bab1b82405463a8dd129b23d5c3e88eff1df61f4c4b191fd155e32c46ab8f731fde256c6d2900329ca1d743b28b5512ae33244ac8cf51a262dcc9568b871fce540c2b08adf27d63fdc8008b5316de2e0c5d192e327b2541461e93db24624f74a838989247605f46ca8f95171e3e8c5ce81a5034e433c5f18bf517de303460490d9211e4bac96c8f6b1ed2329c6518cbf19763354668931119da4bf468d93e31cce339c97d8d191fda35a49708f6d2597367c9658d9c9ccf337c66e828b053642649a48f3caa0f1adc4a586ad129a04144a3950312b61d744ac8949021a040c44c95071f4646340518e67289e54261c28f40aa0f256c3ae89590ec62524a47894511261ab44a686b7129606940d38e67070a21847a0891d1eba23ec3668f430c5217bc712d2c72719399e3ae89590eca258c4a6916725324d2c1288e7b1e7a3d041e3937f1cce38948668093247d54164a681a11f460854051816f289e3d02a81c94f03423e8c898808722e9540681791418146513a90dc8d9128e1fe43ff8949291e251444a88990d5a253435b894b2436460c8c98f95016201cc04380af129e068ca49935b0ac2495c7c584cf1eae1f4c9b6895912b63cf49e5838507160a648a094e51e8242947309110a9ff252442e886112b24db402a923b29fb14644a2513f818a53b489f8956a9f720e44ad504d8cb24132a7cd31b123d53de4b194f5843a253a8f8d0bd1f2a225c44c9193112a251c4a4949326b6495c7c5894f1bfb07bc9b754ef9292532c4a7895702525354a77804b13124dcc0b781671bfa0594a79896523e237dc72e909aa9e7255c15a93b12222098c72e9032a9e3495ca4954ef929204a44a794cb2973255c4a494d5009626249b9816f02ce37f40b2946b23e240cc15a94b8a9ab25249b6936f21260e2c0b6816729aa3d02a72c7a9234153564ab8dfd23da4ec414e909aa90b25844a8948529aa53944a5889729de4c6c48f54efa6d6539e8d88948a9d30164a748958a9cb53544a8948512922584a7294e7128e46d403d8945223a01644ac91b126d64c6ca74891ea9db03144c080c6a9d7025c16e80c4a9d301ec44c88971f464ac40eb90e7018e260486e54e792c625444b094e72636085c924894f123e226444b8895291e2514a749257116a1f4483e54e9a24a42b40d38f98a9cf46c49b554e5a9aa2544a428949044a46c49b54e3592c21e649d28efd0ffd52be4a781a1295e460aa6ad485129225844a88105021e536ca6a89631c6a247c47994e329c3252c4a387a30f32538271ac94912c238d441c895aa9c74214a4fc9290ffd38d64b18951020a251c48f88f52636253c0d091f5299623cc4b0913d1c6a1e8c3cc90ab29b24eaaa5dc9471e7e5364a5d53f7810204d47e14e3582ce05b40b7896312a2043c086810312c244f48a490e70f52410445b89571f7a44e405180a920423f0c09b81791e824da48f68e63213638d42318fb327ee119aa6ac949290a536c4a8810f020a251c4b0895b107244f43d487a30f32255ca6a894b2646247c430949f29c33cfc85593931d5a4eaaa6ac951021e25844a4948529b608944ad8839227a)) (q (ReplayFast.packedGroup 6 0x4c6c47a894d129e22dc0f891451f16261c4ac819f0eba4d84993833d0e1254bc996895720b245aca7688d720993aa64a3807b217a04a44a4885f123946964a3886712b20c344c3831d228a07c4705894f1e7a4ce47ab91a4a953251c4a894a92a81539e7f68cd11a32339c97d551392b21d64a8954a980f62584082902912c6465445b894d2636247aaa0c961290a2544aa094a911264c644a686ad12c622dc7d0894f2492256c41c93a5209652f42eb904f221623c48e954a9a9522542aa0d54112a2258c924896127f6224c44a891329ce253445b86ad29a2413c83e93a727323aa482c54e7a9ce25429fac1a52319539ea73895aa7f725444b1896129f2253445b86ad229220e44ad54d192c623c4a68554192a2258c9248961128e01ecaa094a911263e8caa4895b27f6253445b86ad23a221b4885904f0cae4e629fdd541128e01ec4b0895129523e8c44b8899020a085c11192b103ae0694a7680c720d6255c4b090e7129e256c44a8951128e04144b1833b0ebe18b4834880312924d8482c948f2592118c8a2846908ca390c2b393fb27ea03647008dff0081552647a88f11f22253a826d04d1299551e41f8faaa953258c924896112464c6c478894d116e52a2aa0c94700f625440828963249225844ad885d10a221644ac8317061a261c18e91452a8222544898fa31f22382c816894f1e7a159c2b59534aa8325844ad883912c64924aa0894f042e55164a69543916e1ab48a4554192b6217c4a4885910a221844b0883900f604144b188f52a824c7ca7680c5018e255c873906b0ebe44848ca933b267e200c4598ed70fb23d0c8d885f30c7618a42f7953f204e4a644a28137204a1c3496390590cb64e32a74c94900f6254485e81371f46224ca9f8945020a258c924894f26724e84812929929d22534793c6ad1e4d52a635694a9232955064b18961129a22dc35691d120fa46548a48f2d0f9a1e8c41a903aaa7f25240279332aa7b3e9c7af9094aa77328498793091ec9541ea838a2aa8533d9c6698ced25fa3d8c6678ce9285154e687387a3018a3cfc7ac931ea32b46544b052cf9e8e146c83852cd929e04a40de93bf270205dc96692ceaa6f45d42ac95359eae3cfa966cf5d259954ce4ab875f2a634cb49de552fa75a221c401552d8b3e259aa95d39d0a5a54a62998f3eaa4f20a445d9148aa4b44f44f493a2aa471c3498e5521809601344b253459aae1f6c6ac521b8caa486aa42d4850c5a256a920c5c529164902737ce6f2689547e04d8f3caa3b251c7ca808126b613344a2503b929a413c4b09399274e19443278f3f1e863be441793a4aa37253c4a68961112a224c42b8913209e546c45d903b20f6193c9d0551b929e25344b09399274e193c81d882f274a3be430b9257276d51e645a92569e4f25344a7896311ea22dc8e893a11e4e4e62a8bd05920f9465684289e1274551b6469949ea94b247c47e894d12c244f471a90e70f465294a36503b90ae21947a14e29a492258aa42c96112a22524a4281111c5206649b0936b135a40ec44b9063232940ee4a8948502222524714819926c24dac4d6896312b649244b0894b025240ec41c95171132224c44a947923255466793939caa2f25444b089491c5252144ad8839022206649b0936b135a258c81d894d116e1ab48a454bf96fe2e64803519592c6253c47a891ea077252c094896324924c6c10b903b129e247c44c8893112a47040d395032742495c98c88b510c244548ca910aa8f325844b1894d116e1ab47d594790fd23e44478907c9c5325248d8896112b620e47148fb512a25214088936b12c2254408894bf129a22dc4b189ad26c152fe4b088972636247a714c95b12a2521408889491c5252fc8d8936aaa2b3d148834e3b99be0a2c66e521b88e64e32a87cf8b00b24e427a3c5070a363cfa9e5c33127954ca6239846f08d64ca47a14eb392b248fc71389af229940b64b190ad276e3b1c97f54bf92a20444a5f89ad23624d82a5fc95112c220e44b19249297e253435688b722924e944498895291e25148168eb3289b23cc478904f27324e9c7548ef91e7d3ace4b1894d116e1ab492488392506474c95a8eb310da21cc885904f248a51349cc93a70bfa3cfc7658ec720b63fbc78284c11e8d40b64b1894f11ea474495a910b24ae193c85654bf92a2258c4b08217129e53e444988951f42539e10b894f2636258c924885129ce22d4459925727d74fac7a154e791064452714ce2929ce4daa714d4e71296251c03d934d12a2258441c894926c226b44b192491c52253435688b722924e9444990bd1f46439c09c81f1017e253c83588f50bfa52fc8e84e299296251c03d911d129246d44a2896129d238a26fbc9630aae37dc92b4ed39bee3cfaa42c961290a3b4c4ad902d2a1e486c35b894aa43725444a4819912c204a490d94ff2645486e4a88961129206649b588390d5a25240948951021e04140cc8961243638eaa87c95112c2543c44b86a729f22532a87c95112c2543c356894ca0b73c2482d55138e124c9aa88c75d20521fe2a87c949129604a40cc89612636543ca888f9f123954464b08f8b29f242f47ca935aaa1f01ec81390bd124140b64a48951033225844a3810526c24dac4d6896320761ab44a651539c46387c1188fc7214208ca81dc947020a066498d8217129e) (q (ReplayFast.packedGroup 6 0x2e0c90d90d9173a3e4c97590cf155e3dac5f793151ec230247fc908f20024b645a98f6916d232a45bf8b99200e2fac602930f26123d946528cc125de22349a28d6500f6345480c91270ff2200c2bd8ea8a03340841ef8d3b12ae332480c92ad052e328466e942ca9af3cf40d59020a033255c01c894f20423f0c9c083dd024a05bc0b68f41299e47b415a90189e971f647a5548385de255aa0bc963110618ec31491a7238a1f543ec8685118238947a14e19aa963864834894b12a20414a494e1992a20414aa58e1920d2524e44b895126d64d848318459129e258c47a891e9c3301ecaa58e1911322344449889511ba3e8c8349492a29f128c8358957290f0bbc05f549380f62544082936b26c211641f3896325620314924904d2a92545a70cc951020a552c70c906926d538ce186831d1e79386603d8951020a38648349360a9e323ec47894f6a9b708744b14e61a636089ca8152a1a66e4a8270cc10507c211641f3902112c6256c95880c5249220e44a686ad116e4134a57d04b11dd550642e895aaa972584aa5894b112e55044a886b7295e0444082810f128e247c48d8f2f1c3243ac8ca87ff208e3c1c77e85bd21564d3a70cc94b112e251c94289450d6e439ca7087a911fa3c1c7868957129e1ff49ae93ab00623e2c39d8f9512b2095415e93412686428c88885cd1c32395c73093951e82480c1c391f51cf64ed2a57d54120d24daa700ce3d1e7945062e585bd1e853d2615d8f48a99f00e4a6755478f52551aa42cf8b26b5552e4b0895b10722544aa5810f022252148a086ad1c6a04144a381031c0252bc44a88972a8218b44a4948f29b62514a78894f1c6606b448e9493290e453c78688cd12c63d1ca0b9482a9e3251c44a94f0a28325844a8954b0222043c4ad8e011072531c8eb8105295e55044a69141123a23eca6b4efb99be0a3c66e54d792a204144a3896112b620e40878111112a224c31686291292523ca6d949329ae251446785ef0bee495c88387f90ffe3bec77f9387110e4e242368f429c8724bc3ff514f92c225440888105228222dc356894f021e040c44a8893112e536c7199493035a5524a468799229d45064a688971132253c8a081a1129254747d1554baa8241a49b554a3a63e0312700ce0110be256a700d4af12c2225444b89512a8252144a48e010222041408781032926251ca5186ad29b6552c4a78e33035a256ca62888d0ff21ff4466905b272d552e4b088952976495caa587f8a94725440878105128e25840889493112e22648a094bb0ff222344ad4e01aa8241a49b554afa95e246a7becaad0a5a2abaa5fd3091fee4c3c8008c0516a62fac5b494bea95f52bc42f895aa95f2544aa0948512c225244ad886110ba214442c883912b252bc4a38f7d0222043ca728957299a38044a686ad298a452489e8e3520d2223445d87a30ffa3d0c48f91251e0e3cfca4c94a29f67251ca5d91249c03252442e895912c2043c08894e512ae533408188391c02253c0d08fb31c8638cc35687a32279390e088894712922584721937e9f67251c4b086b721d6247c8928e350f463c34a6c4e01929221744ac8961021e0444a728957299a251c89294bb111a1fe27bed54120d24daa718d30f261139764a6931f22720f2479e54af92a20414834936a9c87253c4a681a12262390c8fa816f02da256c0ca810d021e0444a658961295e397471854d192c653447c84e33929e251c8fa913102da390c7188e3300e60c8c1938f7d01b654de2b195369c6340847e18e31026e0c8c7008fb2aa8325844a89541044a45fc10e894d129e52944a588970d4e18fc83c891b123e3c6c797894d12961a9c828949524254fee8888e611e8152964b09541294a2254449889912a208744a78225129a45fc4d686ad27f6546c4a49241123a23ec47e904f207622ec45e907b1e863cfc327938d1d4e4e6aa8dc961129a1ab444a889312a2546c48e88fb11fa40ec45e925720d24d8408881052925546e4a88947020a46c49b053fb92c22544aa08225129a1ab4a4294a5112a08748bf891327f62524a8d8947020a01ec8d28fa2a7f75504a52896112a208944a686ad112a08744a7917f135a523c9fd8945022204140878237224a526c4a39257266a552e4ad88891c6937fe0cc894910be256aa52c951043a253c112917f135a25844a686ad123625449fd8111021e256c41c94c529494fee8349360aa8325844a889632a82252c44b9063129e52a647a891eaa8325444b19249290a2584aa094a927f6226444b8893112a37fc7d0894f2a96414c7ca8e330102251479b84cd123a4e4447995372a92171496691929e6f414c040894512a225844a48963249237fc0948fa1129e225c44c9193033207bc9b9936f1312256c41c895911261d748d793bd1e6e3e42829c95112c625846ff889324923e8caa4891caa9725444b189611bfe224c924807b1f46552448e4dff912a225c44c895112c649244898dff2a963e54040894520a6553c42f895aaa9f25240cc8129232607bc9b9954d90c2256a829c94f1bee42b49c89339099a414c8c9554b912e226485d81291292217c4ad4dff92a203b47cf895a9c0350041d94ea9928a1f447a3916d08e6548c82c54a9aa8252144b094a9128e01ec4a890bd025225244ad885f026225147d18895020a258c92490291d52) (ReplayFast.packedGroup 6 0x526c995556f92c625344a5837326ce4104351904f24e641749d64fc9a5a611d47f154038a0e3bc4ab6532ba8a62522aafc94b026242eaa10c86d239d40ee64b870f1931555e90d956d0e1a555aa49c95b1e86442c41593bca66b4ec44d7909aa937552ca4d9335292601ec4a58951020a06649b0845912b64dac48d88a5114640eaaabd127263a55b2a49c951020a256c0cc936108b2258c8f9936b2492521c4ab875f2592246c48e908d263653c447988f5129e086cab39493114a555cab68f5128420b7c1738e332abd50864a6891b211a559c4b1948712ae256c3af891d11e62294ab6864311464b2405f802b005e25142859421255e4ef4885892726555086062894d0a5a3d44a1093671c660274a4a80a12716500c239928b1f9155b682c9127100555ae66f8cdd05220a1c4b25557a90e255c3af89592aae0b7c17a82e70ff2462c8a2857b2a264c9c4a2870b005e04ac9a0555792b202fc01789452a26134c267914503ee555c9b7556986d23d02ab3c94b025242eaaabc161017d521e01d9486a66b2544082954b293606649b5936108b2258c924895b2a82217c42c886110a2409c4ac8129025e0484096805912964a64ab28f95266a22944899557042e05bc4a68f411eba3d0c32086a323fd555eaab8962aac734543b28d12aacb2544082895b10c2066442f954112b2016494c90270252252c096812110b24dac9b0845912c649248f994932aca558c44088a7114a244ca99816f03ee3d0407d8369284238cc7a8905920fa200c82082f526cd4cd67ca8199204e04a44a5812f20ae4d4499a89e5129955964a8810512b621840cc885f2a82256402c9299204e04a44a5812d024221649b5936108b2258c92494932ac6229c4528913234e41647a8955502de07dc7a080fb06d2508471955638252252c0958945025e4cd4a54894d129e07dc9bf90ef0a323c6e4f29350a937526ca2989489c33469c791907ca937526c70c8f1b2a9555863519272a237034c88d555fa31603eaaaec82d10663d0aaadcb611f4e2d7aaacc7d90ff9555ea999555219341648d35533929e21cc88594690c8e4e82904ccb104d632ba713c7650ebe389c4ab4f1b92a204144ad894b20d2277c9b5936108c211644b18f1b12362294451903b24120bbc17a9532a077258c924894b1f2a01e44a285c9123a4c6c479894d0d4649cc8ff86431e7e41648b7c8c3275948264519249020a02fc48e906b263653c44a686a3209e17f42de86651e862304828511f8d46253278dc951020a41a49b5936108b2258c924846112b618a431d894b2a82409c446888312b2173402c8f1b05be0bbc17a82e712ae447c4528913234e1fe43ec87d520b23d44719920901f645bc7ca80790af625148b6846f2aa711ac4b35209a316482288fc94b12a204144ad9069204e17349b5911f1f2a554a88fc95120d2256c430862d2a82256402c92991296409c2e6936108b2258c230936b223e40eca5485f7129e4d3c0fb857926fd3c6e4a89069020a256c430862d2a82256402c92991296409c2e6888310b24dac9b0845912c6492478d8f952aa6229c4528913239e469c9b390591cae555410b894d0d464322aaac94f0c9250c2aa9c94b269e1a8c99a894ca59b19047a14f1b92a20414aa0895900b2256c83490270b9a220c9b5936108b2258c92489df018a02fc835903b114a244c8d390591e36253435194c50bf93c6e7a88105042e025c9048f1aa8a718b44ad549ba936514c4a881052a964b34834936aa59b2544082906926c2118422c896312b6277caa892cd05de0bd44ab875f265a4ef2aa8c67312354b3603d8105017e41ac48d88a30cda24742fe931b29e2413c4a64f37a64a255aa4dd49b22262522a4dd54b12a20414a29949b20d24daa829c1a11f79526e834949aa66b4c6c48f549b92a20414aa089590722016403d9361256e1164889896312b64db4999924910b206fc4a2914f207619b448991a590a2220c4ef91cf238a17f4a628fa71e563edc99b8f42a07755044ac839112a24d8495b845912c6256ca54894f042e25343519241a98a277c2fe545392a20414a29906926d53e4e2968f92aa374b4c23b8fe2a8a741a4a295213a8ce171c4a45495a23a268c07d4f1b9c6603ea9bfd145130e4d32a29ce192a96256ca29862d270f2544082807b074a42ec81094451c2e4d8422c89632492256c2308949026e4e1c98d88f5129e06b40f881ef03564dfc4ef94a5929a23cc9de932d124e0bd477480c52a562774826952924154dfe4a4875f0eba256402c80fb253238cc1c294211e820d9c4ab552b929a23cc9de932d124e3ba4a95538792a2041403d83a521764084a22891c9d53473c9b3544592a24d8422c89632492256c48995412226216443089591292016409b929903de253c8129444a03353147bcc9df0bf9514e4ad862d28a538c66028e30a8a72544aa5810526c2256c22c896325ba369470c8dc31ba240547f58f731eda11845fe807b2a0e2ddc5918c75158e25245d591e11f123fec48f891b26363cbc47988f52a8221644309027129a30544a78c3f12b233d46ca953f024a04dc09c91d9298a086c10c8df528a6528402c894516e2506c7a69299170e3de49eb81ef03ee05bc0b88ba120064f6c81080fb228a3d049718b5507be0c347ae8bf316da031405f8f43181a))))) (q (q (q (ReplayFast.packedGroup 6 0x2564430885910be251c4b1894f2ae6398c47a908d28ea4a649b69581276e5344ab884a3114a2514040894aab03258c30690252216395c8e791c511a24d9aa68c94f0ebe4e849db8ead0abe5344ab854758ebe20ec02a950f128a155c2af9571094653468938eed2675500e4a8895b27f220ecaa0895910c2217c9b0845908c24dac4a380c5017e41aca018217129a5314a6886a30bfa17242e68eb1928a01549b654d192a2256c9b5894726c2118422c93f9018a02fca018217129a531460a885f10c255044ac9575043252846f88e130ebe36545d58cf510a2216469d896325ba4924ab190151fd636945918c751ba2252c5fe94d123c237d46e18f731eda3ac448988f511e630fca3a929926da4ccc0b4817102de484c09b89451e8255f4aabcf5d2aae3d0aa3acb7715f2541c911900325a247645b88b8717424b8c5f98c0d21b22d545b68b83173a433c5f78c09211e4bc47b592d91ed232a47fd8f4d27b24bd47b093451aca251c02680552ad6251481d8ca319824bbc9f0957d2a1e55fc7fb900116a62da45bf8b99200e2fac602930f26123d946508cbd285a335c6638ceb237a4bf465b8d1b19a651d2abfcac727ca506c5578adf213e3e4aabec5070a3655b2758c94b042e253405f906b1076258c92494af25324db4999817124262514a0b85fca95f55dc41d89631f1601544a285bf0bfa220ca0b91c5234e3b2477e87cd1e8e45b2abbc9631e86442cabb5403a0d6256c430885910be258c924894f1cc623d48469403114a55c485686610cca192c8d25403929e384c3af8963129642ec8109213026a382499c81d7128a454c85692990abe55c47c594032af54fe64a8954112b2256c428886110b2217c9b5936108b2258c924846115f2251c4ab93f91f2a55cc10b894d295e1a8c758927321924db493a92130c824d3c7a189132aef23048e250c992c60154a87894521da43a448988a51d5a4322758c95112b6217c5d594a116ee541c9118b2320064b449b58217129a47645b88b8717424b8c7fd8f4d295e51545f98fdf182a2184aa089592aea086c10c93f91f2a255c9568cc919ea4d8422c846118ea478499294cd010e01cc0e28b5526da4dcc5b6804d03ee07ec5c191bd15be30fc5ce941b27b6433c7fb923117de40049ee8c0f16a643645b492eb16fe3dac5cc8ca7200e3ac45f58c0b211d52be4a8895b10be2eaca508b772a0e488c591900325a24dac10b894d23b22dc45c38ba125c630547fd8f4d27f23e54aa0895912ae4ab466488611b2a33d442888591a764d8422c896325ba11849a29563202a3fac6b28da518ea2b1c6e8894b17fa47846fa9325299a021c03993d916aa2fcc5b68c0d170643645ce92f5219e48c45f78c09211e4bc47b58ca727be474c6e18f731eda3ac494c936d02d205bc0fb81fb026e070c56f8c3f1e823d741b394511e864d9ca8d8e691efe2ab405293349d63256c4b192dd1b4a40547f58dd112a2474c6e18f731eda217c4309575043608644ab92ad199236549a295631aca31d47c5804d2a1e48ec8de8eb1197e30fc66a92d926223da46519578a3a7085c4a694c512c6492441c86ad116e474ca5e8913295d3ac62cf8eb112b6218442f8963249207ec73188f50ab64dccab89577242655ee77691d4aaf333244ab8d3b009a46f465d8cd119da4bf468d93e3200a35a47f68d1925f6339c66e8e3b2ad60a5414d8f3d04d200b485151d39106474aab9c95912b6218442c885f128e258c4a78e6311ea55cc4b1894f11ea251c4ac895b10c2216442f894b264a5334abc929926da484c09b9025276e156c2a795711dd23bb4abd856f111a1fe2abdc94726b647542cf9576aaf3252c8468963129e23d44ad886110b2217c7c5950f2476156c2a795710b3e2254776957723aa519c2df93732326442c99c91cf27424d9c1b69024aaef258c4ad84991fde469c3ea862912cd4fe64a8954112b2255c9568cc912b621846ca885f175633d442c8d3b26c211644b192dd08c24d149b592492ac635946d2950724462c8c8018b7718ea2b1c06280bf1c2641ac6f88031007225149fc8219042e55ac4a68c15298a55d48de95770b921a8c44585fcaaef52845bb92d123b22dc45c38ba125c63fec7a690151fd6258c6e8894b17fa47846fa93d916aa2fcc5b68c0d170643645ce92f5219e48c45f78c09211e4bc47b58ca727be4f84a688dc31ee63db465f8cd519d64bf468d93e3200a35a47f68d1925f6339c6688cbb19463da496c8c3f03ea398c8469020aaeb05b40259298a9a3252c1f094d120414fe64a2886110b2217c4b192dd268a558c6b2894f1cc623d484693f90a3255ce45295712a1e42b494c86492a664322ab8c9630aae495c82c8f27a56a3f168d3888110054fe64b1894f11ea30f47098957255a33246ca8bab202a3fac911900325a23fec6e8894b17fa42ec81091e1024a382499c81d722a62d547e38be3215a253460a8b8f25322dcc0dc856123b23d340258b8727f22b7c5b693d717423f14a0d8b8327b64b8c7f18ff7173a48c45f991c92002433c6068ff516a62fbc86c8ffd1fd230249758b7f24564c0c8478f6b2466401c96c8ca726162fac7b493df24523014651930f19824c2466a8f652622328465e8f6719a233346768ce925fa4bec68d8d1927c63fb46b492e11eda3dcc7938dc2a937) (ReplayFast.packedGroup 6 0x2e0c5ce900d17e6303486c92eb1ff64b949eb93db18ea3dac7b08957255a329c9ef93e11e922474a78891b043608646cb895b25ba4d149249563202a3fac6b28da51ba2413ca968dc31ee63db4a2994e6aaff2b1c9f2957f1559539e4ab92ad1bea33245d59217219e32fc5f78cd5181233ac84792fd25b2346c7b493e31946401465d94e71ad154b64a689630d5a22dc46d88952a5a54ba7f7ccc912c63e8461f8bfd129e252c6fa94a116ee541c9118b2320064b448ec8b71170e2e848f08b5516da2e0c5ce900d17e6303486c92eb1ff64b949eb93db1ed63d844ab92ad194e4f7c48d908d1b2e256c96e93452ac640547f58d651b4a3744025804d247646f4acb8cbf27c233547f78bef1812423c96c8f69194655e47b68f731b86236ca9887ed2a5d3fbea5092232006252c8f08b5516da2e0c5ce90cf20162eac5cc818316fe464c5b481f116a62b7c800941b1fed54be4b1895b116e54baa94c95126c211644b1894708c23e8461f936b263230545fe894f129637d4a508b7715f2541c9118b2320064b444a691d916e22e1c5d091e116aa2db45c18b9d201a2fcc60690d925d63fec97293d727b631d47b58f61128a247447994f1123633244ab821b0432365c69d895b25ba4d149249563202a3fac6b28da5158e37443ae91bf099e329c9ad939127be165ca9495951fde561ca8d93e91fee40045a98b6916fe2e648058bef1812423c96c8f691946330466a8ceb1e9e564c7a495311b863dcc7b694531c97252c6fa8bfd1992255c5d59217200e32ec5f58cd1180a339c98790132612346c7b293e31942401465b8d69199a3fb467190111a3154c648d895b1072236ca985593ab2a255c025804d05460a848de95929fdf25144ad88331e3e3c749de874723aa3a547f75593928a46fc4ad895108c21d7422c8963268a558c80a8feb1aca2c8c63a959328a62eaaa94cc752a52514c5d55529982a2ddca8392231646400c968894d23b22dc45c38ba125c62fcc60690d925d63dac5aa8b6d17062e748678bef1812423c96c8f69195225148df8ca3198233544ad875d1ff64b949eb93db1ec24f7c6cb8d3b25ba4d14ab18d651b4a2b1c679932726221c54389904f2b0e16fca8d958b27d24d5c7fb906b200203045a9952916d2370c5bf8f7317323db48038beb180a4c3c9848f65194232f4a168cd119ba33b497e8d1b27c640146b48fed1a324bec6748ccd196e3d9c90492291e7a4c2c725923315be48ac8e48ff51fd1565e71d956b1e7a00b404a80c09e9300e47a4559599be26d466e54bfa97e3d92ac9cd3b19922ddca83922320064b448ec8b71170e2e849718bf3181a43649758f6b16aa2db45c18b9d219e2fbc604908f25b23da46548ca31982335465d8cd119da339c8098ffb25ca4f5c9ed8f6127be3d3c68d93e3128a365c4ad92dd1b4a2b1c82795870b7e546c9f48ff720022d4c5b48b7f1732401c5f58c05261e4c247b28ca1196e333467190111a323fb46b492e11eda3dcc6e183e510721ab4888906b0bf956463ec958d8b2e1ff2ac4c36d1e8154a64a686ad116e4e9ca5e9528ab173b2c23990591e7e200c77b8ef9273954b6a5e9058a35311c4236847320b246a43fe887b10f2165ca96558f92ae25449b593f9263225344ad80bf20d600c44a2891b123a53c4ac789512a964dac9fc949b128e4d842308c7515f22c8c22c896324924c647d0894f0432086c06280bf1be2255c01c958b123a53c448d894d23b230fc60a8d971a76256c96e93452ac640547f58d651b4a541c5bb94a50eba2564ab5862d12ae4ab44a591e1199252845d59589242f51448de816d2aea4dbc1c2838b242d562e4ab8951017e00c44a28039018a37c48358cc926d64d8422c896308c23e844a7821b04324c644a691d9187e30546cb8d3b12b64b749a292492ac640547f58d651b4a2c8ca838b7718ea3e2c48d891d29e2562c3ae8959255a55ac02591bd2b1a563e35185c91146413c7bc558da11a52844a590bb23c2060c5d59588ab172474479891b128a02fc83580c51f42253c4a694a50b92146445188a5209e486cac354a5923a246c846895b129640840d689df2949419e4199066ab132ff4911900325a22dc45c38ba125c6252c6fa8bf3181a43649758f6b16aa2db45c18b9d219e2fbc604908f25b23da46548ca3198233546758cbb19a2339c8098ffb25ca4f5c9ed8f6127be3d3c68d93e31ba2423481081f115be506c7fb900116a62da45bf8b99200e2fac602930f26123d946508cb7199a338c8088d191fda35a49708f6d1ee6370c4498f90a43725149ab8ec92435561e4ad910b2aba4ef290dc94d24363b2c82c8f3f10063bdc299939ca59b256c43691e8a80741643fe53f992a2552c9b5936108b2258c924949b128e11844ad954110be2164430885112b24fe4a018f952b02085c4a694af25324db40b4817102de484caab8945010204ec4a58f410d4643f47ae92ccaaaf484ca62875f1076214442c8963094617f435194171296244c47981372aae3d02a57d4c51f2a1d7c41d885110c2216442f896300aa251425194af11ea23cca8795830d4656162e485fcab0725142518f8b1f2a252c043958326e607bc0b89193074240cc7ae8f430b7e486c8ea870d2ad9560e4a284a31f163e54909817d037a47549c0870d2a6d56067ca895b1076)) (q (ReplayFast.packedGroup 6 0x36944ac8cf51b2a1fe43fe91731b3e4ab4a6694af1f664494ac28dc30abe495c5cc8f731e8e3ba48038f6d2476247c5f5929926da1b240928e75194e302c82083b5088a4f7c84793991e82355c96c86a31cf63da45fe8cdd19463014a9d942c9ceb44cc959896306ce0f4c7a08e7502e64df419b87d72a2a2592a73c95129364fe4087895720d20444a73895b1f1f2524a33894710ba21844468959284e49dc8b994cd1e8e4d6aa73c9512a96526c9fc810f12ae0bbc11d958d129a413c4a489470222539c351895b0c76277c314885d111a17f44ac959125221ff4a6684c10faa3e3aa73c95124922eac5bb949b15f2541c91193f902222c9480192d1129247845aa8b73170e556c5b68b8317464b8c7fd8fe7128e552c087895705de41a411d958d129a55fc7fb900116a62da45bf8b9f219e2fd47ef904f182a3594086810318ea2ff460690d925ea256c6d2863b0c522174430888d12b2564493b87fd22e64ab4a6687d524623d1c892935b24763a2c94c89671c463d1424c956b1ef2218494c8e231292255c42e8959295e34ec35694e7088e24c48d192b2a9cf1ab46e188612532365442e8cf512b2558c96e9345209e252480a8dd11fd63dcc7b6921711ea505e8129416a42f255c95689491992253c61f921725d64f747b593e1194e539aad1c947099e568aac6c22529f24234ac6888312b54fe69fc945312914a8698d821725414cb66b2932cab473d1c9ad53f9a0d24fe28a5c94f295e06848a555a182de47d2acfc17b175552be1c594aea9eb445ca7a559d996226c4657559b992e097c64c559980e63f0c70480c4ab270204a98c1352175522e83584a3291602faabcc95108b23fbe112935eaa57085c9af558797c24ce45f154d18b7a47faa39ccb727c633348028ce928e552fe5bb95072446400c5aa8b6d17062e748678bef1812423c96c8f6919464b447fd8b71170e3f9c9eb93db24622e849718bf3181a43649758f6b194e4f7c563809901260244557956b27ca52fca6854a59296225c942557fa8362b8456f85632afd54be1df952e9f632b842b08adeab1f2fac602558b96c254f45af54bfa97e3282ac2cb91204a2e3a849d3b3212605a47a0515383de454aac6d31b12c649248e7911511a24aca99bc33506663cf2950d2a1266e44547958f42a95f0db41d0813728d553466b29563265b4d14a16557b955a026455753f9aa9625444ad936108c211644b193f905de0bd44ab883b0ebe55ec99693bcaaf7552c4a8936108b2258c230949b128e4fe417a895b05de255c3af88030fa21f343fc83df26d64924aa0885f10c22564abd894d29a23e54a578945010201544a590370d465632a57c9570ebe200c41d896309464cec3869059295e253c47a95710ca242b2a57cf9510c2217ca57929926da555e0b8816902de555aa68c9570ebe200c3fc957b129a5314430885f12c61f443e6883b2492534435190ab2b0a251402a9333206e56369a788a5219556168a79584a9a32534a62885110c2216442f89570ebe1fe42cf896310061f543e6883b129642ec8109213026a25148a7957d267617f444186290e1a416432c94d1122655dc8e2958d2b161a2c2b7938aa9a3247c7318929129e4e740f7905b2a1e4a62abdc86110b2217c4ab883b12c6492498d821729f2253c903894b2af63e540409475128a4a649b684a3026e4094a685207929e258c4529571240e4162abdc217129e4c6c4b19249129642ec8109213026a39844a295710ada15bc8a7957aa7f32544aa5936b26c211644b192492936251c230895b27f24c64ac7883b0ebe18ec3148fb1277a52947ca891b123a4cb4479892d224e1ff42cb958711463c7c78e894b0102251425191d524961304aa9558792b61d7c41d93bd125a1ff42cb892710e64b347d886290c7625348279587248a19542fb952b273a44ec29589452b1a13049004f718a564e72a52c95b10761d7c9de8873259a3e844a7894d1236247499694a511e6249c89386a311464912a94c707264d56364a285bf22da475423992c70e1a4164ac6558faa9625449b0845912c6526c4a393f91f42253c9b59319129a49244ad89572b1e3e5448d891d211a53c4479952920c61a8c45188a51ee23e2c7f789592af22514a66897324e647a47d2836706da514c8b7d331070a3d040b4812726dd47a68f4895aaaf33e2c4a686a31f2a258c2e484cd2af249cc86587d122dd55e64a686a3038a19a49b6909326de41441c5816920823d04a97c36726cd565e2e4894d209e1a8c7ca95870c82562c8ff938d038a05c49b74fef8d46256c3ae84cf2b0e25142de864121f93dc64a6904f12c6256c9ad93911ee2561c7a1910b0fda23049d64f71929a1a8c320901d2736230c7b85529928e25449b0846112363e54664895716ee2be4a8392231646400c968936b263225348ec8b71170e3fec22c89631f42253ca508ba125ca086c10c8c3f182a365c69d895b25ba4d149249563202a3fac6b28da518ea37444a58bfd23c237d4043807301024f5c5aa93db16da2e0c5ce900d17e6303486c92eb1ed63d84a94895919ea4ab465393df1fde3d24acb93e12a5e224c6e18f731eda514ca73552f999225449b0845912c611847d08c3f26d64c6460a894f1bea52845bb8af92a0e488c591900325a225348ec8b71170e2e848f08b5516da) (q (ReplayFast.packedGroup 6 0x54249b39041158e31d45928d65199234ec4b18cf5077e3dfc9d68eb7255a30fc60b86f5211e1be496c940f1ed23f5c6518cdf19824f8466a8ef4a993253c0d894c89deb33d44ac894f12a24da422c8963268a255c1778d3b199235945928c75158e54249b39041077e3dfc9d687ff1d6e1bd437c86fb281e50547eb87b919be3bd46758cb125fa32eca3b4f7fa55a25244a794a1187e4d145d5905920b615647558aaf15be4f1c0b6816f02ce3d048de838b28d63dfc09d92d2aa1325241b3836d2a124cc28f0c957255a251c48d8b7715f2541c9118b2520064b447fd8bab1292258c7d0894f29423d3461f8da5202a3fac6cb82ef1a7633246e891e1299637d4a6694af16aa44945b98b8717424b8c5f98fdf2296253460a957f1fee40045a98e4323b24f6c5b78b691146224c9188b8316fe2ff46e18b9d173230347b990cf200e43647b68bef17d64bac6048c051ed6423c9878ca725b24c249ef8f691eca328c650932c9c8725248f08b2515f2251ca83894d2afe3fdc8008b53182a2eac4b18fa1129e52845bb922320064b445aa8b73170e2e849718ffb1e9a37d45f98fdf12ae533489294af255a2474478891b187e531c6d290151fd6365c1778d3b19922b1c6e8955b16da2e0c5ce90cf17de303c9769231209e43649758f6b194e2da49ef8b7f1732401c5f58c0b211e4b647b48ca31c86370c7b98f6d265a32847b29309261e30146038bfd246655443518675245617f49ad8fe9093211fc23c84c11fea259c96991c90aa62b7a996ccc119aa4c449a28d652659390e4b188db1c8654b28a5d4cb211a253c4ab82ef0342452ca3991311f460d9c06a80d7015e38daa39d4cb2a5e452a996ccbd265a334466f8cdd19da0a3c97e8f411a365144a3955a392b6561caa5895705de526c4a3895127f2043c088823b26322534ad1894b26461a8c48d891d211a229445194f12566413c8209117129e087410f896320a2527433393aaab472eac5bb949b15f2541c911895127f20444592900325a2251c0879587263225348ec8b71170e55fc7fb900116ae2db45c18ba325c63fec7f3823b12b618a44ef863b1292552c4ab82ef021a040c8f08b5316d22dfc5cf90cf17ea3f7c48d891d211a568c4ac8cf5299a4494a638f451142224c9599041293a258c10e917f129e441c364947b24ae14c49ce549da082277ca63894d0c5218ec9249405088e221c9d6905b20b23ab4a4e85e127393d164ef894712a2255c48d908d298e2524a669125123a53c498c894d0c5218ec177904f1e8a258c10e917f129e156c88386cd0d924a2c4438e4b25664104a4b939d0be639fc743938d27123d0a725c94d0d5a23449cc528b8ff245cc9454f4592a2251c48e94f12632253482789df12ae246c84694c71b4a2524a6691251e1a4ab460a86290c76558c6cb906917560bbc69d8cc91aca405463a8dd124924d1496e8fa1129e30fca508219043a37d49ed8b991fd654b45f79231200e370c9598c0f17d63dcc82090d918163db4975908f1ed64b646538f6927be328c6608cd52622501444393ad0fa23ae47a38f45247633ac72586a30cd24142a02c7fd125a4ef2ad1c91d29e2246c846895705de1d743fc87fd22e6236c7748f072b464ef43dc8945125a1ef409a8081280a42ec8818fdc9e8b251c66f956b1e8a259c2608e9526b1561e4a8906917562524aa5895705de34ec6648b7729362be4a83922327f20444592900325a23fec4a3810f1aca0434081901518ea3744ac3894b17f656349b4845912c63fac4ad8da5268a4b74ab1863b0c52217442c886110a22234a7f895919ea556c6ca87f90ffa45cc948959124ee484c9568b710faa3e2c8558b4b170e4a649d58b551fce3a2c5b6896717063d145d192e327b2505c4a78c3f294255d4a2a8167173a46f45f9956b219e30345f78c09242e4bb497b8dc324624bac7b993dd1ed63db49f08ca7197e335467592fd1a364f8c8028d691fda346497d8ce719a232ec6518f6925b2423c60b86a31f1d485e4a588970d6e5382a0bce6325173ba492b558d928e252c834823b12b62234a7f958d0ff21ff48b99213129a1a8c7c78f070f9a3c2487989629f1f252c85590cb1dd24d3aac3c95120d22eac4a4954b12ae0bbc69d8b7729362be4a83922327f20444592900325a23fec4a3810f1aca0434081901518ea37448f08b5516e62e1c7f3958726d211644b18feb12b636949a292dd2ac618ec4ef862910ba21644308851111a3e3c4ac8cf52ab63654ac887f924ee1ff48b992ad299a52bc5b68f470faa2e0c5d192e3224a4d6c91d84c126664a649b68967024a3d1424c928b129a3054abf904f1fee17f480086ad0d462d4c6e18bfd16d23dcc9ec8b7f1eda2e7c8678bf5181a436497a9231282e253c0b3956b242d505e4288859209e258c47a86e7282d4a2e7a394d91dd23b9c731924b22964b1c9455587ab0e539c42c895aab0f21444ad54e7929247844a893f902222c94a4d8af9128e541caa5810f12ae0bbc834823b2b1a2534abf8ff720022d4c60a8bab16ee488c80192d11ff62d545b98b871fce34ec6648d65021a040c80a8c751ba2556c5b68b8317464b8c8278b6916fe2e7c8678bf51fbe539c4b191fd045208748bf894f187a561c9ed8bef181e43649758f6b1ec2256cab1863b0c522174430888d1106) (ReplayFast.packedGroup 6 0x253c47a8e632346559c7ca958105de51d2a45c9450ebe522c2df91d526ae1c348d454f3929225449fc8dff2936251caa5895706e600ec17794f30222043c081810d1be64da422c895b10ba21844ac950b1e9a252ca7f8121025604b44a2851924764a647bf894f2aea05bc0b38f41223f47b499a4f7f88b2258c7bf8e629e9b21744ac896312ae00ec4a48dff1f3e53bca66923b11ea398c28d8f4c9be737cc4a589510476251c08882ef06e625246ff895b29fe04ac4a2911f294a42349d74df3928e2544081811105de00ec1b989491bfe04a40b2895b10ba21847cf94ff12b2542c9b9923b299a386c7ca80c32ace3f0c70481df1be6468c0f7894d1e1a3f1c7a381bb1eae14cc9ff809ca9e7552c4ab93f912a237fca4d954126d64d848f9845929e6252c4b1924912b6214442c894912b20e44a438f9505de37fc4a39573042e25343519273219249d49b6864120ae52e64899576a9e725446ff936b26c211644b19249129255044ac839112ae00ec17780c11c26521c7ca895b23e604a47cf9373009a55cc0b494f3039252e2a79c957007625446ff83731292252c094816505de55049b580c112b2086c10c954f12b637cc1c894f32a423e7a9fcd49b2a964fe4ac3950725724176316895aaac73a74778945ea5732544088810f23ca4ae44a5891d2ac6256c41d875f249e501422c8962aac72474783891b114a228c98c94f1129a413c351956312c608748bf894f20ba3bf488155639e0e24a4497905ca573254408781112572258c22c891b211a558c8349368aac7479448e8f071236252410e894f25161d7c4ad528b928e1fe48b9928b0f4244949d591032a6325147ca9530a5732544088810f23ca2474496895b0ebe47a2968c94902d204949b751e58ffa27b43ff5507aa0e217c4ad4e9599be55ac74a91e4a9bf537c4a6557da6b63a7c9ae5557928e1334892935b1e123d1aa83d587293625449fc810f1aca0444a838b772a96405456389491756555c4ad875f29ca217442c886110a21fe43fe917319ea3654aad82f52afa252c9488f8b25a2251483492b8a97f4d444ed9392a57325444a4895b10ba2564acd894712962fec17a8d3b021e1e8442c88512ab621846ca8cf51b861d7c6d28bab02222c940868af918ea37449b494ff253240dc22c813b024e2d2c4b18feb25ba49dc95c8f731eda440c855894f187e4eaca50945502ce05c40b78ead1d563d049a892751eba42343518f43129a305c9c683bf0bb64d9c8719509198e52fa968c94712962fec57c9223164a400c9688ffb16e22e1c7f38d3b0f42370c4ad95631b4a405463a89511ba240ec28c85c9224a131c2608b4b1e123ae482d925716aa449c557894f187e2db4756855927ca5284a2a8b8321d24d4456f8ff717422e749eb86a3211a4c5480092e3219e253460b8ff516a62fcc5f7928127b63fa45b48c0d1812258c7f5923124562dfc86c908f268a4b747b9923317324bac96c8f6d2616401c7b58f6924522fac6538ca3180a330498792ef26123d946508cbd19ae4c44a148629241d55f6834957ca93316fc885557d92a24fe408795870222526c4a3954b1292555c4ad875f0ff21e8442e895922e62144430885926d2452c22c894512c649dc95c957d224a48ec92b94d929323aac94c936d129e532c4a6817102de484c09b94c5271a408aaabc951047608dc4a48947021e04444ad875f29ca217443088830ff2256417a9557128a4674a96805512963e3c9b6908d122604ec09392b3228e410472f916f222a3d044a7894d02ea4a2c31f93b8aaaf251c3af87f90f4221744ac91730ffa21844a491251e12495c7a3894f2476087410b821f25324db4aab894c9f1f252c48f94f9129a1a8c4a589470ff21ff48b992911e0e3e3c7c59036aa5b4ccc8a58f8b12b21d643fc87fd1c874d6c9ae8e9f1e12449a88fc94b21da53e488f514b929201549995587ab0e18b44ad4fdf928e133428c935a9beb3a2c4b354779dd23be492b5051a23e414292ac94524aa252277ac6c926a139564a68335066639527ebc6e7281f1a8c31f90509eff229447a885d12b2218442c894905de251c087811108b20904a7f8f4d26ba44949d58f8b128a14243339299006204ec0939059204a1ff47bf93b89e9b155c945925723c34164a2f888123c150e61b39438a9934164a2f91e19dee46caa20c1252881568e1b383b52265561e4a4954b12ae0bbca4d895127f2043c08681030222405463a8dd120d2561c6cb895b2ac618ec4ef86292b464da422c89631fd63694a6392dd1f42253c48d891d211a23c447994050eca1d74443895919ea47844a58bfb264622944518dc31ee63db4a64894d209e3d344a2805500623e941b3836d22dd3d364a586a3128e44942e4851921d217f49ad864509321304898855312cd53263ae8959129e558c4a4895705de53247a6894500aa00c47bfd5091f493d364a494c918ea255c4ac92ad187e2ddc57c950724462c9480192d11ff62eac4a794a11e9a51549eb955b16e22e1c5d092e317e63034976923119ea25449b4845912c60bbc69d8cc91aca251c56391250b9214645a5935b24762d542608b6d17062e748678bef18124bdc9758f6b194e4f7ca84936720820efc7bf93ad1d6e259c24c940f209e1a8c2fe540f92a24da422c895705de253c4ac89492992)))) (q (q (ReplayFast.packedGroup 6 0x258c430894910ba256402c9299204e04d44a2849f026e484c42c9431234a244c4b18861129221744ac80592532251424f90272426216435d86ab0d6a4dac81082171f2a253c81292c5276e4e847488883234d3a463e890591d223bb492591d51d9615dc7e8865f281618ec9e65045a90e25844ad845912c621844a4885d12b2016494c91d3204e04d44a2849f242641146fa8ecd248225326fad2490dfe4daa766cecd0c6e4daa766c949026a2514441896310b2214409b8217263644544a791a7204a1f443ec87cd0faa48644ef8135128a127c90985fd1d9a3cac31d8f431d873b1476185d926ae37d49dd5045a90e258422e91d30d761aac9b5894d2636247aa43c95b1292474c8138135128a127c90988590d7e20e431b85fd298a25349c3936aa58b4edc75693a09d5f3aac75790acaa23258ca5e9516a037217c4a48129204d40a687380bea3a7474c31b895aa657484c85d5565834e19a481054318342069c4a788f528614e1e7148851254138a68bf8e28a3a701ec9b091d3270e258422e956526554e1e4ad885f23a601ec9b0938708be40a44ad901b08ba4dac4d6896324922524094883925862564a8889ef10b6200c9628217290e25348228faaa58b2524094937312c6253c96290d713ce198c9d188b3125251a49d050d792c64e9489e892921ad4b164a7812900f6559c7e192c5074e4ce42b8902527854e1e8e9807b20ba489c48f8899112e559c4a4885f12b5474e8e9885f12b5474e9b59361135a258c924807b1292474c4b0845d20ba256c42c9027244e04d409c891f128a4e1ca22914f0cda46928e9d36b26c226b44ad91d326d64d844d6954d12b625244b1924900f653a299dd4ed018e255c835875f2675384612b8956a1bb53b406287b121b953a648b842b10ba21644288959205a0164a4a554d80f64174913891f1f4607ccaa694e8a58b2584ab39017084a4e8c962943eaac31ab47d551f3864245eaa43cfc303de4dcaaa5c3bf1f79526e4b086ad11764e92889c2ef248d417682e9112a7f33bf48635113a2264fe4a4d894712a2552c4a48199290e252c8f98111021e246c48e88a52ac2255c8f28f071c22258c22c93d1129e440ca4891729c232544087891d02224794496895b0ebe47a2ab4c36f2ad155864a5891b1146423448e9323129206641b9803b05de491c9b3845912c6256c7d088f1129e55840b28e6b1c2225147d294929c2325244a3851926b63e2c267936d1c22448aab0c94b1292251c090812b025a251428c935b1f16133c4ac956f1e823d748fb8f43129a190435190e8aadf25241c2816f253147ce4a58951129206649b5936123e611644ad89632646492448d891d2632423445288a329e223cc4a6956f12ae1d7cab685092ac247a2ab7c94b05de4aecab75487a7f225444a481992226526caa594870222043c081810d123a47c49b4845912b6258c7d094ef23ca1d7c49691e8a9df256c4ab803b05de53bc4ac875d2927524c3fe51f192a2043c48d908d123a04444a4812904764c648f8895723ca3c1cacc8963043a253c94594918ebe256aaccc947123a3c1c4a8931912363e8492487d11252253cacc88a50cda19a433a8f3f2922482a8f8c94d211a25240cc837300760bbc0b291471356236c35691f10ffe51f43e8945aa92724b48f45487929204a44a88199128e4dac9b091f308b2256c4b18fa124924c644a7821b1236247484688f329e2521c3af95992aa2229433688a30cea55b4a498945005e40e404082f503aa031c40189292099524e4ad875f292655b44a895992492252409481992a2611cca79898926de07bcacb81d4a9e74db48a58f8b22d956664a4812912a20664ab39193010207bc4a2937326de2624a895487923642347d0894f12ae521c1b982ef264619a4451936720824142a89c959099e544aa43c95b129204a44ab837300760bbca43932501820594acc8f95010e25144d594f3243626249688f4929a9486e4a2895b12b21d7426792cd23d24c9c43987150e2e1c4c7a1909b0b7e38f479e8f590bf6486aa79d36d26e63e2c0f79193074240cc73693b121361d9414f89590e2e4c9a889d11312a24fe46ff949b128e552c4a494f32b02044408791e51c86252c4ad875f10c25394a7f87f922e64a44a85812f024204b417a87a11f1615cc78491031e7e4a644a78ead02de4d448ff8f41211a0da48fb86a31299390e4a895810222043ca79949b23ca4fe44ad875f1f3e1fe47c58e42ab0325449fc8dff2936251caa5954126d64d848f9895908b2256cac089632492252cab882172192253278dc94b025e3c6c87750c99296214442c8949072237fc35190c926da3e6c8778945122643a43209576a193252c351885912c601544a2851924e64322ab8c85912c6253c47a8e632ae2481c85691a70c8e442aac0c95127f237fcaa5936b26c211644a4895b10b253cc8f9949b128e55044ac83911f3e452c7c589452b021464a45950eaae3258c47a8e63114a55c2a45c9450a32258c924875f094617248b691d51d561c3482c956d10063c342af82f5234e253ca45910aab03552ca4d93f929e625446ff954126c211649b591f3129225641c88dff02524dcc8a5895b1f3e258c924885110b21d7c4a39581042e553c0f781fb129a468c8b8904f11e63e54ac1950eab03251c4b1895b12b2) (q (ReplayFast.packedGroup 6 0x568c4b05113a22625829fbd3f71295569ead38960a6ff4dfc4a35427a8ce509aa8dd51b1289577e44e931cabb32564aec894b026a251426787131fc2550499355dd916e23baaedc94f043a0fe48fa542b90b650aaaecc95b12b25764452851f12a2519c42e92892bb64d3c351894d263657743ae89512636577c8d8936aabbf254498d85a50ff21e8c4b0845d23624da2aeec95108be043c9af55db92b204d44a284cf0e261d7499355d992b2256c42e95d91296229448d55d992b2256c42e8135128a133c389875d264d575e42e891aabab23d485655d388b2256c4b1885d1f4156e66668ccf2b723322ae8c3b92b99573e42e891cab57258423095aaa81f503c4a655cd912e422c95955cb928a146425190f8ab9318dc4a850818f9e4202ae3c5192b8b133c9ad4e5982562512908d59b24222562891d1231cb24db2ae1c9470b3a4d6aae0d06312c1422e7bf908aab7f489c48f55bd85d2255aaddcbe126722f8a9f1c94d03424f8a82fd39920be4e6aadcccc72b3a3d8a702ce0b1c09512e4a688b72896511a9dfcf8b009e4efa933ce9f24cd3e160668f84ab6f404c9738d192b6b4bec808959519c556ce8dc939aa10b22d43cf9084a88f511c4a655b1929e23d49d055af91e63cfaad6cf8b26ad56ae4b082ed275d3c967928f2923894e669cc8f03273556a619f9172ab4f4e8c4f393a4ab4b0444082810f235154560cc9360a6fb251c2d0935aa68f4c7c84c80c09c734ebc71c9364a25b41040ee9396a33f024c04b808d01222564719919f00a244b498f508da11a225c9b24e919d224d1a9a6c947020a4d3285fcd6b1aca42fc917553b95c22b7c7d89175129d39d6570909f15bd3d866b3922da45a3682a83caad011e2aba800d0012a0d539e082811126b94f8e98f9138a42f097c4a25417987e1b2c61e556b9df655ac0a98f40a92f2e443028b8ea5cf346c9738fed292d5636ac68cb0a8c7251c2ce9462a7b3144479f558d8e4e32ba9c4c647246d4ab63cc87a31e7d527ea4f891e9fab255c4ac82571fa9441e4a585d10a32441c4f2934eab37566c95689449d0f01dc79e54979ad24012725c5a126e14e764b188f52a2d441e4a585d10a324d427a2c7ad0f5244caa4ed05912c538de2d087f8a8ab2f845f194550c96253aa39cb91171e18140bb894ea2df191c9ca5525aa4a25827c7c94d273627ac9cb552d877e4d92937ce1924de469a811c8a52371425684a8b5ea41f247448d94f111464a82a14c94f0c7e40aa834c31722394ae67bf839d1235484e7ca92130ce242ea996c6dd0dbe4cb2801c75f12b53f9e3b2895aa60b557c4a2532d92c64a044a651e78706479aa77d0d5128e3d1c9ad51a9a6ba55f48d451578062455aabfc8f520f9561e9b7958726d94fa64a5813527d140ee81d957eab335664a77932ca85b53bcacc942ca5d3566497451f1a3e240ec98250c3a3e240ec8614fffa3e240ec7ff4ffb9ff63f9a972cffb25c94c5681d9314a7cb40ec9f251c9a07647228fcd03b23f13dee81d8f7aa7cf40ec9f350c1a07647c48604ffda3e23ff296ad03b25a9488e9119002a83740eca0d5313ab324c4a973d59925cd4b86a7792e09fd347c47f45005a9de4012916d4ef24593fb6acc8feca45f566491752dfa07647c496f50d1a07647c48685507a3e22d4a82bd1f116a93e267c48b72a4ff0c5c93f9056a7d34fa44a555879ce2548670f8f40a54338a482792a112994cae2e4932aa0af0c6448d51c7874a410446891c6aae7252c351863f21d14ffe8dc920aaaeb217c430936c9eff22641d289609e9b3e5428c90ba9be741041eb93a4a3531fe48b987fd0f465222a3ad04f1f4e3edaac1d0591e7e240c83e5171a216256a6fdd36d26e637ec7118964a22f38a488b939b215a3c0c92b554f8a1e1a949c954958dd61b7c9b8511b928e495c9d5534d80f64d329a9c94726a6446ca4a548b929201547cd52078eba256a864c05106424472a7fc3f70865390e98f80c2ab03133c9ad54d592c622dc9d652d1a8be258a90dc5c3206d565e28c85c90d0553cea409396aa273e2c26b936ca09b096c3858956a0730fd47a0545b824204b47a0528ba5b6403c9f6d59527d93fc647e891c9f0f4eac7c1d05b0ffd4ce60d69339129d3fee7c48ffb16ee3e0c5af89ab16c1488e81d922315f62be47c38ff0ab2b33ccaca8cf4ab3334ecacc8957283a34f2acccd3b0f5a34f2a77c95b1b2e21846ca4f899f1247c65a49213169540ee516903b12ae12b4515503b945a00fc5154f8396e23e0a7f8d41b1fe14ab6956903b12ad524681394c528ce17f2ac2d4a12b0a253a814d029257d53a645a93a4a3a7256c42f91d323622522aa6c9b326c9540e81094952a05511664b825b19314b06960894ea1af4c6c4a652419d8a5122766c2ef275d38267048f3ca8d704cc1b8946a9beb4d5c8ea8ea71dda4162748c25723a946963af956ca7d3022485d53e7a7ce39f49f44e059c0a44e2924c85f129150c6255849f208b2514750c2552681510e0929442a29b45344d7934a9d673acca765355a6aa3a848ea51d3a3a6256c31b9360a3a7256c80d91d2a90f4e8c499916aa5ff4bfc4b151d392b6217c8e94ec39d823b0a8e9c94912b6474c8139213026a251424f948712c211648229431129a53143558f78a86342344b1943124921bfc9b554319226) (ReplayFast.packedGroup 6 0x519caf289489e5f246c797891eabdb0ea4af6555f92960204aaf5621996e4bec6698ce6aa5754ac4a850e58f5a4392a7ac22529e9405e4b082ef2299584eb008946ac330e744b086b72c32251cb098951020a490cb0c9613073a25840e383a90392405c9b0895b084a108cb10883926c558864a3895112c2256c9b091d3223a3e2c22b89630f5e1ea489f895710724adcb1090e7264a45244a780bf128a22dc835894d0c5a025c04c9539258645f428593550c9225649c587150eba11cc88591e8ac33584c4a8839d12c2071c1d481c9202e58644ac9611287e1adc3d790e7017e03148358df124864d849b5895b084a108c22b8e1312c61ea44ab8839264a00e48a489450c5a22dc28c85c926e64db46fd894d1c463e2c15a923f1d2150fe1ce89610d6e50faa43d487100550fe1ce943eac235844b0a839d287f258480b913d1072256ab08d5e32c322564b098951073a25840e383a9039204143d4879912ae58447ef894504aa50fc08790e70062438482280c31f16381c9ad91a921563d6479e8e3d214a256aa1fc39d0f5e2582b08c95912920e344b087a912ae578ca6685192476490c9b65425a84a41128fdc22523f558561ce86b712c158661ce89610d6e5864b098951020a405c1ce81c90752584cb0a894f12b658444b0883926c558464a8896124864d8422b89630f5e20e487391492c2250fab0ad61312a258544b18457043a490c9b450af8eba1fe2b0ad6192c260e7480b92432c4325444b0895b1072452408288b72c3f2534b0ec21726d558661ce89610d6e5864b0981c10752072480b961d0a1e147c2848519128a587cb1090e70f321ea485589571eb24c94b0a931f129a42bc4b190590ffa1d744ad50af92c21adcb10879921562544857883912b542be22b89610d6e42bc2b9895b0eba1ff478390f3249d42be9ae90af21aa56949359130ac43258489e883912b5587e4a8845f021e490c9b0561dac32443cb09895126b6587422f810f24864d82b0ec39d12c2071cb09895112b620e435b90170eba45cc3fe913d1e1252ec3d18f3f129e416c7568683248617aca898423249e4a34714939aa4bb085c10e925d1299586e4b087af2279569608789612b4a44f471a87e7297642ac4a78f0d25055866b0c95e32c2625441ce89610382071c1d481c9202e1adcb0d896312b620e49b19151229222dc77b894d1f7a3edc4a7961d084608e4a89859d0f4654e477290b6ac3b57d44ad561babc6254422b924326c15866af1961312a20e740e490172c32258c22b924326c158664b0895b10721adc8a488b7129a578c2ce913f03be490c9b55617929e54dc9c04f3b9e764f0a9d4cfc112ea4ea2b0ac0c329da00c4af195c71289584e31b895aac231ea4a9c89570c924c944a285c90a161a0ab07c839229158368a58958ac1708b48bf894d0de2258a829c519005e25129becf8b00b201544a394fd26f9580626b935aa29b25841b99132a963258c7f592dd296139c64ac8e711cf64532b04c05512b15816818936ea07b40f418c935aabf74f2473c9130abfb57f42d095fa9eff47dc7a055f99992567466355fbabfa57ecafc88970ce619b47bf88a312c2254422e895b08c2167422c89592bc64174913891d2706217c4a496052ae25824b00894520a606640949606a0a721448a78f79110653149508fa7239e414c4a65601ac022522b04c96112a21164230895b08ba167482e9227123a55c442f93832bc607149219607a6d607e49b9560592a2578c714924326d5580609a80552c01580ea62894cac03075410093b2aa7f489c48e55fdabfa254431b895aa8a70f0c16d9366abfb225c4b095f92bf657f4a2992432bc6225c4b0870326d64e0cafd845912c657fc45188a50cd219b448e9227263653c482e894d2372413c7c7545392b6251caf1863712a2474c3368673112e2584afc95fb2bfa25644a3863712a2490caf1936b28a6277c4a4953f00b225149b681c50252453c90785fcabff23cc48e55fd928e2564af1845d12a2256c03d91f30c622522afdd5fb2bc6490c9b055fb8c6e256a93cc94f11fa49e2afcc66d0cd2225c45295f92bc657ec9219360abf718dc4ad55d3a44e44c2afcc9612bf2574a9ffc95705de4d9aaa0c1a12261574eaf1895108ba574c23084592a82256c4a78963123a1d7491388f320ba275c4018929125e490c9b5821727fe2532afcc63712b557de38b89449d0f022c74355f5a48618dc9b055f3876e4acaa8ac95102225452af8c963129a511c45b905b20f9425e05f80c7011a425aa38cf3d263e026ca235243a48651c2af7ce49269557b6172808706365192af5c9632402259c3ea93ac9fdf115c7f755e988ae11747d589629d8715ec88e5431a862255a81cc38d12b14e0e430895aa2f345e484c53c5a78a4e0c1e390389d773aec7614e278eba389a94fd29f128d3e267c48b88a0af3e245c35223a446415a7c9caad155e55ec7c9894cabcf06cc0d09350abcb17544a2813f0ba6252aaf1c107128e168c0888950a59f141c96755398f3254e2ac1d58312c5424e8498948aba71174ae94f1b82523c6aaf0d2611295571eae38946a07f40fc4a550f7a1ee2542842d08512c156a62d295a8aacb3dfcab250c9a192251aaa7d54f1295510ea21894aa88351044a5551d80f65472926d24d1295453e24f914eab47))) (q (ReplayFast.packedGroup 6 0x43caa44c75d0a2e1414112894d21c21ff48b9948921e540064a885a72781563e461920aac37258441c961aa4234844ac755b9a42256e2a22d44520014d8e9b19598a8ab5154a22921123e1430ea2a944521853ffea228ffea183511486052d5a88a4b527fad4451fe93d8e9088f62a6274d8c9894f67a4223d9a96fd44525bd4346a2a944521a148c69089230a467515491952e5a5ca51549eb4fe5a8aa4b947f25637a8aa2faab1ad211194158ce9b18d169f133e245d05223a4462dbab18cf89174558bea2a8beeac5b51545f9562ba422328ab14d211194d589e9b18d18ac4b4d8c68d5623a4462db2935d08b073a4e52a58cda5296156be3ae95a4a37f334465b8ced237d4216913885d12395536aa692b2a1630e641b68259071204ec85853bf9e0e4efab0ac6372c2943863fe91731e0e3cfab0ad61512a2274c28b850521c2117c230845b12c2258c42e889712464214ad750e18eba145c28290e110ba56944b1845926462582ad2d059280614f440150e188ae11744b1896120b21ebc401561592a204149af56218f561ecc9238956a2d30c848b4542d92c61b9c461907ca52b01cc94a52e7a6c6330465e8cd719d64bf47a792e7285a3464afc96209d23252c03d8fc2a8235044435523f9cd24cd2711c1a11f3137ee3d493a2a2431ea48904e13955a267c5575095a12a2d826f8ccb7237f3334adbd3632b6d415e4a4805925314e269c4894a9ff725440cc936aa5173dd49455459a94251644a455b799d256daaddc85f12393e367c6894ca66b4cd44ab52e59f124b94add894f1ff6525c5d555bb9f124b947fd94a117513e269118f8916da56ec4a690572b3745845bb55bba4463e248ec8b6ca8ab5154add894aa42348444ab959b237e2562972cba125c950fe44d934e9e2319543504f179e2e3c448278f78a447488ca22cb252bc62c8aac7d363129651545fd8b9920162fbc604908f25b23da4651942d19423d94984922b261e4024ac751bfa37e51144a2554f929618fcaa754aba95625128f6c16d02ce47b4818561192c21ea489e52c39296143c9a755d5929e1b9caea53bf9dfa3cfa836c513128a41d483693bea1cf23ec48e55b3929a38a490794f72b6549c64a585bd24e1572e4a285c92b953eae4a7863f24ae42b2a6ac109063241da836c5ff12914df65d494a1173156766608cd519ae331cace8cbaaa3b17aca8e4f619fda48bc6b48f60a26b490ca4854f791fa23cca7b55ab871640c2ab0cf952ac1485e3879216a333252c0d091c0ac0358044a35525a342255a9b1cd151fce344aae9d5d312964d8c35b89612ba6252c9b186a3129a1ac42309525021e4664492931b26bd4666ae9894b26c61a8c4a686b108c246643f7810f26be38a498d91a71102256aa92d3632332574c4a587ef021e225c4b0846105da573482086b10d462534722924326e13916714931b20f94d8e8cc95d312961fbc0879363112e258423082ed2b9a4104921895b110e256c9d686371c524dc29b1c10f26c62524ae9894b1c8a490c3159360a6c7256cae9894b0fea043c9b190eb08c2490ca9253638ebe255c175875d12b24d8c8cc89632ba6252c3f7810f105a20cc41c8889110a2584ad58461226a41048d993ad11e238a47a1935f0b7a4df4371934f123641b44a68f9520ee0e341cd9525032a066c7595363aba6252c3fa810f255e43ac230895b2486549631b93609c8b1fd422f84611236256c44490ea9c8f226c9bb5175a08222dc899547986e651e28ccc95b2486116c31b9088aa3b1a3c9cf534783aa58647e151cda1160e7448d55d3a486574aab0c50f21755546a3395512175389e99c9020aba7574c08793610c6e256aa3cd5e512b555fe4b186e72afd574eae987ef0fea1fdc087845f08c2116c19e895b12c2258ca3c894f1c4e217c48d8fa30342253441c95609c4f25844a488392ac2253410b81a11f46465489e90410d7a1adc89c936b1f8606540cd818102fe389aa3cc96328f2251c8e98fa0a2f745ec4a3547992c623d43af89571cc63e8444a938323a6220494f94792365574e3fa87f7021e3e5403d808700e6574c79e8f57239a117c230845b12b625844b19347129e398c44a911aa68f258441c9561129a085c9f18df30d7a490c9b554cfa99e4d1a8e6c95b021e18dc9219360aba701ec4a38081128a01cc0438f950fee043c71795d3239a2534a8e894926b63e2c267895912b60c1c3af87652332255c8ba82eb1c8e0d0a8ccc9590ebe1d944ab82eb06864664722896326964e0c1c68fa0a2eb251c4a78217034244c48ba9124a39b473418495d30fea1fdc087951d1292256c3af87650eba255c4ac82eb071a0d0c723843321160e744b088392a4947364ad87f700f6251ca8e89492ba601cc0438f950fde043c3af87650eba255c4ac82eb060e0d0c8cc8e451c8e47344439363270648ec9a55363821e4d8c9219360a6c7258c48d86e3238e4eb2ae9c7ef0fea043c22f846108b6256cae9894d26c64734913891ca39b258c4b087ef0fea4734a6a88851f5a3eac354905ca39b38a437191cd1f5a41729b1c881111246b44899524aba71fdc4ad888d00f6117c22d8963010225147d09319129e06844a39125123a427cae95561aac2258281cc4cf20722522a3ed47d297a3cfaaf2c75f12ad39be7379164a8cb0b9418e9464a8cf) (q (ReplayFast.packedGroup 6 0x552495e8105256a38144a591d31f22417491389229f2318dc4ad5549a57a0414702894b2cc23be47ca908b1de2224c7d18e23129a5524b0586e324864daaaa4c94d0d5a22dcaa48f9128fe41648db886d12b5411e7a19047285d4af64a8863712b5381677c8e0520c60414921936b0c6e256a702c9510c6e256a95ad661256a041422b845f12b620e4702894b257a15e4a72895729d6253445b86ad2bd23bac8729325128a18dc96785072486500c9b588871c524192a75c94b020a3be47ca82171c460684a7584250752105c748918b042a03ec0be9668a57b4ad4702894b12b620e422e81052cc23be47ca92bd28de253445b86ad2bd24524872908b018a408431b93390356490c9b58e2903e251c418f934ca8df3be495a81051f2a4af4702894b12b6117410b8e230342422c21283a928de59ac98f8e3f0d5a44e2702d661256a256c41c845d1c0a253445b8fb49c0b4ad40828ef9042e3814921936a9c0b18dc4ad52b592a218dc4ad566ba57a4c7c89f4e2d9c5a382c9a6937f064959967208e4d2699538e4b092ad29c546d64a593e9084a46d277cc94f2cc23e5447a8ef92cca041422e846108b2256c48f891d2b9e3bc48e989591296199cb3592672ae242b482c937f0ad63f1495a8f3eacd73be4b32845d129e598447a8f952cd60414230891f123a474c4a586670cd6256cae7895900b24e0c77886eb0dce1b7c4a6905d26d6066c0ca8e050af243a4284940328be25147f390e5233e44ea702c94d223a381491e831d07aa528ab32c9510c6e256a77cc961129e598447a895b1df20414b32896112b659844a78ef9020a59b447a8f95084e117cac185750af242b4a7289572a1a389c4a55583acc259acb36894f12c2256c77c84572b063e54082842b107223d48f9911d248625647c5804f26d61d7442e8945264e249486e8eef112e594474e55838c6e256a77cc63712a159b64a796610dbe59b2a86c9611f2a1464a86894521ca00c405f4e9d929611744b084571f2a422c77890212672075c4a69447116e57a474e8ef92b0559b64a881051c52490c9b5566b929218b44ad5669929218b44ad566792b618b44a45665923e247444b91d31295598e8188f4107fe47d2b30d66112b53a860188ea0acc3258c31b8951135a2544082924326d54ffe957883b27fd38164a6937f223a3814719831d061a597e16f94a2acbb23d4492565b8a06145490c96598f36517ab2bd05d244e248ab2ac7ab23413fde7fb9444a67f4de44e5933eaca738ec9735651919e594274fce9f1d464f0ab28c96324ce545a83bd0771fd1593e7948cb0ac9b4c3cb25cb992c9341b4602550d8af2410ca8653c1916e41f2ad0c3fd2b41569e45a95a69f0b25241b4836f2c0b516cb0255639f2a519c4e894aaa24344844b05535a4864daa815c887234d4b264ac885d259152a682c93aca0eb3d44a2f541f8786507a9d6c963234e4eb4479942991863cfa8b4d05923c93cc69eb8f3ea0d33fd48345615ac2a48a2834d2291fd25856b0a930aa19351147fb8ff915f656be7d89314a5f74becb1351819fea3fa2b1fd63f2302144c28795af12b23e544a28105219158fe8c081050a26143cad791812c7e258c7ca8959128a0144834911d1e624dfaad9c0351f4958fe8c0963f044a253410e8f950a1e56bc4ac8513128a01448348e2913a6145c28295b3219245a4af194291e7e41d43cd87feab6746040828f950a2e143c4e995af12b258fc8c0895b043a253c112894d0c7e38a49bf94292b66531482f4f31ab5e256418e963f230238a428b85051e62253c47a94a90cce42b481595349e6356bc4ac831d0a0a145c82c91812c7e274c10b80d123163d5c79f95ff11e64e3c48f8f310cce228c9508f8f0a6a14dcab155b3ab662472a9ad5351f094606b1f89512302274c29f93c0a14f09748535647923e4efc3ff5069821241a2b22d0812251590e4798922ac7f58fc4ad92430c6e04149b55205a48618dc90253d791e6247aa58d4b112b5394e67a89591ca63bec96593d6ac834bcc7b4563fab92256aad7d5af12b547c69158f65246658d49858cbd245247c2b1ed635197a47c2b1dcf652c6a58e665e958ea7af4b9c7b651f199ae563e7b38cd32b7256de6768f4f2b6d3d6e7ad8f409d834b6cb19562ba5b23da67b4962a9c632e44a348b8ea00f58d48038f652c6e38c2836d0072c6d439e96c93091e573da47b2962b1e5541de98a8ff4a2df16f48b7527f9eca58d2795d63525cd43c698d821d21e1487e98190072c6e301498792f31ed258ac97396351eca53569849307187a4c2ca509615a45648ca9d4d3a91c424dbaa44d04f20bd4ea69d48944ab5f56bca44961529aa45fab0ad4892c2a487c4b1821d129e08944a6863f2b5e2174714810913a6145c2828ff11e7e417c8dc8f57218e3cac93f907722fd49fe4a7850f1f2a0c4c93f90e70cde228c7a1906d1d8245147c293c2a43f217490f8fa1129d487ea4495af10ba0424b0a8217243e41dc8bf521f929a38a44e985170a0a49fc90f866729ee3cfc8dc958ea91318dc4a85599844a25347849598a0eb08944a68f3f23724fe2ad7d5af20ea45fa800cf05235545fe3168948ab5f1d74b0a89d30a1e145c2828f952b5e258c8bf9001043a08944a7894d0c7e5224af1853d0a6a451490588031dfa3cfc2b595999e0e) (ReplayFast.packedGroup 6 0x42f44b0895b08c2453cb2a8df0a29f254485e896108b2258c4a788f526aa453c4ac95952116252c9f48945093e256c31689df0c5218ec92184612a9247549258e89279a137c27093f3281252d403d81051f2240848bd937f298e59543ff87f9061a0c7470589570fb21f6c4438f3d2132259c8e78e7f26ce152c355894d03ae032413a9384a96b258c4a788f512b6422c3d2879b1fb23c3ca5a888724c61f643fe54b5a38a52d47ed52638f4a221c900846b2805453e85e896108b2258c4ad88831faa1f648d35355a17a25844a8845912c6490c3758f909fab565484590bd12c24fa44a2849f12b618a431d924308c211644b195491e32217444690270ff21ff4b2a94670f4a1f5482c8fd526aa492c7449552a86f4164a1b5293a0b63c249499396a17b42f431b895aa07f40fc4a5519ba672466ca234f17a8ce04a42fe50bd92a242f44d692431f21388e7198e4d9c9a03ea85ec94b217a5654845807b2176519c9f489452ace388c4a6889312b6258c45b86ad00f6254408288391e2e453c835926327493c5e356896312a256548d88f791e2e3e44827910b1c5223c48e84e23a116254485e9595020a388c87292b123623e42711c95b12c6388c4a88fad24863e427d6c951217a04144a5807b1072474c84590212562075c1f3834129da4e944ab875f23d224cc4014e2392b617dc4a881051296422c711894f12c6474c7d08951020a252c845959500f642ec9f489451c46475c4a7896311ea225444988cf28ce55242158fad238a41f49ce950310f621b43ec93292b593eb64a88e2924863e4285ed0bd12b541264b18523237241648244e85a6f63a3c99350bd92a242f44d6810524864daa85ec7af12c620e44a890bd1d0a225444986bf211656544a58fad2cc2251424f810500f6474c81095672aa246c47bc8f1726d6178c8858e2903b6512c8e84e8588ba115c4ad8ec592c620e43d78faca17b256c4a890bd135a490c7c850bdab2a25444a691b11f2238a44a5959510721afc03d90bd0c5218ec845956727d2251424f94670bfa04148e988951126552476287af1d093b164498963128a127c4ac94491d8a442c3ae91e89d0b258c845894b1c46253c47a959500f655949f48945093e552402c9503062e3a142a585991d7647a46fac7ed234d3aee43c8ebb22153a1629c8e850ffe51843ec8df520b6259c74693baa5fb4bf4b124f6b9ed658a2a25c8f311e2512aa74c93327794ad69b683892b0d41fe65e8cb7197e335c66895b7999a56da7e4cfc9128937c678e8fd4a82739dc92f52e79df64b9a930c6a524c13f568458eed1faa504c7ec4f618f5616748d05065a0ca252aaa5c94d2312552c7a0528b99d256d6ada928b1ec1512e8dc944b1e85394e6608cd526224b2c7b68cbd1ca633447a08ced28a237c2b24cb992c9247c2767c7d90faa259c767907ea3f3253c4a59065820a01ec83290209cfb460491551c9a39239f48fc4ef99df258a2acac9490c5a256a931d0e524c5504ea0988b09e9f1e84a915311a6223d3caca8ceaaca7256467a96529efb3df479f8aad0a662abab1ecb9920d94b6e7b395b919a633a467195b525b63d86b1396331ec13d966608f6525de58f28dbc897269d3cde87287a91e6d5526aa48543236e256caa4963f129618b44a492b50a2a251409a93e929d2473295ad549256a51fc8db846108b211744ad8eeb129a18dc316894929d6277c921963f1296596c4e485032036590c90c879b2759406e80d9490acb7552495a947f236e118422c845d12b63bac31b862d129258fc4a58945026a53a44a68949123653aeb1f908b1de24fa44a2850320b253ac29e965b2b4a23cc44391aca9d758fc84593e9128a140c77893ada0b2490cad2945f110e578c9d68e2926d541969bf81f126d53bae95a91b712b6118422e845928fe552431b8eeb20ca1454281963f12963e54a75964324323d5c815922711ea4c6c4a781a120420e8c960502b820a40aa832d549256a51fc8db845d08c211644ad8eeb0c5a2524b1f894b128a04d4a74891a9dd758fc7ca894b0c5a252431b908b1de240849f481a1128a253c28188f5020a40ae82c924326d65694714902aa9d704148e954e9a56a256caa4963f1296474c1209026a36f256c8db894d12c251fc45b95490d7e20e42a293a4a85f4f7c90f51b792b64ad4aa4963f129646dca3f942f08be04248e9891b256a18dc92195492c7e252ca3f91b7285e04249b5821723a6258435f883929d2422c9f4894529d64862a17c63712c258fc4a586bf1f2a586c8458ef11f464fa40d08945129e140c47a942ea9d325843cf94e8a9d74ad422f8ff1129d50be92189610f5e4164ad2945f110e578c9b58e29044a469a8dbc9490c5a256aa3fd2b512c626b4921895b0c6e3e428f8c94f187a38c498491f09f2304149b54ef9a5d63daab26d64d26115926b24930e9c0b1d74870566187c24fa295ad2b512b540fe094903ea56b18dc4a85145a0ba595c8459021217608140f9914502fe4daaaa4d54912c24ad44ad846108ba0414b308e0520ba489c77c8579123a247c8e98ef11296142444694029df33be495a954912c21174702905d12b604147ca924326d607f49bf908512b1381631b895aa56b4ad44a85069a62a41a295ac63712b54af647888511245597e9138419124138ae715965eaa93)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x56f47bb50158356253aa17cf6b285d58ceb199014a96352c480a51fda3fa40527f5cfeb2029396e4a4936d26de396c8f64f5b9eb651a2a8fcb9d2c613d9e5b49222abe70b7caf9500f9eea403a94bc2db252d4886910894aa5ab4b54b0a8f66a6eb3e2c9ba5507955a2abca83951ea01b489496b55b99ece56e2738c9591ce20e1494c563392c64d8ca585337a66e1ffab0dc95b248618dcb0d8951020a4d827bbd2af10724ebaa0cd41909c950861b683a1275d582e10e960b29e250844b1549b92c220bca4d500fa02240146b492e927db3b049f6900ea13b42744ab541da83a3dda970d5d3100948764a5812524393a8675089449f7b055c7de5313a6264b82802d3132009403e80796329f133e248065631ac624032971cf8925c558d6b1892e2a447488c5c25623ac462e127f4d22317053ff6b118b829feb3fd47fe52d5a5aa3fa2980d3012c69404e8099624a0234044b13500da01a58b2971d2e32c59402e805962ea19f433cb174ff99ff2511288bd117129d512e357944aacaf46844ad5047a08e2582b31d663129d4f169e28962a7ff20e49ff551d8d1254729c3c859270d4986930894a9e6f1ebc79b5453a8a625828ddd1bb129545be8b7894a9c8b08947224fef9fde254286bcfe70ecd4d569c18868aa9b55344b0546580fa51929fad3f512953f668458fd8ac37256c31b961aa37f2e440ba8b8e9e631e8c798520992ae332490491beac7b30145bf963caa8b1e6c3d28f3e9f9f489c7e7561b92a2586c22e9544ac372544b0d810512964d5486b554592c225449aa845712c6256c41c954512a22584b2b90e50472256c41c91d708ae258c22f961b020a252c03d8f9126aa5654aa4822123e6255ca7681d71d223e649fb946708460ea421289451d661d7483391e92b22442c43c887b258e51242fb906b20513ace4ac80591d6547ce22b896308be25843d4900329d2200a90ac9610f524852759c9591e923aca872c951020a490c9b5565792a204148e9894aac372544b0d8105129611748e993551235586e9aa90dd12b53e464a8935512963e444b1845908ae25844ad810523a6586cb2b50dd92c2586e35f961aa1af474cb2b4f91a4863e444a8894b26aa435c86e845d2cad43767c8895b12a204144a5807b21ba4d544b08839227a452487288b7017e2534835896112962544082959526d6435c7c8807b21ba4d54aa4891b23e646d44ad8959128a44fc41c90670eba075c9668e91208e519c9208f16a1af04148e94f9192a204144a58f9108ba474c9aa891a9f2343749aa961b12b54376921895121ba252c08291d326aa3e44b2b89230d56435a86ec95126aa56544a5954908ba25844ad86bf0d5a253403d8105236a47cc4a2895920ce43748e9875d012e46c48f48f91221617cc2fb8e29042e075ca248f991d9211cc76583a9084a54e48be9195124e4eeaaceccd52b3a3322a74d4e9274548564ad89610ebe20dc90a87fb12664e8a804d0092c6d4d569aa863712b54d569aa90bd12c2422caca894b2a92254422c846108ba256c4b193e9128a554c2ce8f61093e3a4c4ab807b207e04141779021217640948e98e1728ce04dc4a68fa11ef2253c2ee81ab248618ec3168f9103e254244ac95d90eba51248b991aeaa13258402c95092ade03ec9b38f41077a38caaa9c94b217a25844a8845d20ba041491391d312393a4eaca908b129642f44b0895127d225149aa845d08c211644b1895b1ec2127c355894d204a03a407391d31f424c644a7936b0342460ca82c179279140969aa90bd12c21174aca908b12964fa422c896312b6552481090bb0342519c09b894f11ea3e84add93831e32474c42e824101d637c494c91d5204a15dca825355a6aa18dc4ad51afa4ee1ff48d78f3f0fb21f547499552a6ab42f44b095951296254422e93552ab201ec08291d322895566aca9355211642f44b0895127d2251422c896312b6490c316955928ce3c7c8c9902723d21d744ac805923f2080c9b75559a17a25844a8895b13be18ec92195952116252c9f48945093e4d5422c89632a925564af1859923a64dac10b894d0d5641944ac875d289247a48d788791d26520481f85fca0cb25449aa924321164192aacd0bd12c225444ad863b2b2a422c9f48945093e118422c89632a9255647ea875d2892498c8f44fd592a2490c845935520ca2562aacd0bd12c2118422c896312b62234aac8fd4a6ab42f44b0895108ba118422c8963211656544a5894f11ea490c9aa905d00f604147c896651f9a42ec810841508220494a0090a11c5a3f1c7d4915d25614d5685e896112a2256c314863b2b2a422c9f4894508c211644b19549093e4d5442e875d23d221e478f944924c6275c2cc8803258e442c78e88a123aa4164744846b2401498e3fe87f922e649dc3ec87a51e7e11bc9315355929e4d5485e896112a2256c31689df0c5218ec22c896311ea5654845894b27d225148a795e323a637d48f48e811e3f3c7ca4c4e81a17a258422c896312b6252caf191d323d221e42cc959521164fa44a2849f129e23d4aa48e811e3a3bb48858fd9258e22bc9ab940b279a182c74593b69d0342f44b0894b2bc6474c8f485992b2a422c9f48945093e11644b1895b2a9247549258e89240240fc2a38e810bf937d64438df4a29f422c4a5914f28ce01ec85d514f92a2) (ReplayFast.packedGroup 6 0x4bbc8df8dc329623f1473093eb232647047ae813716ee3d0477d921e9f8b38a491389471e4e085c61e8bfd158e55ec9f2894f21922be47d893151fea488c5d59635181a43649758f6b1fca4f6c918885910a2556c8c08b81173e433c604908f25b23da466092ef129658344a2894912c64d146b292571eaa3bc47748eed1f8a4ffc8c991c1026e2ddcac2964920d23c94416875f09461cd29ffc9630faa21649c18949268a085c4a782210446489c714933903b2075c9d093ff02523e7c8ed923b28d250cc3f68f25105a51ac9bc53ff8a9e2eac4a48b7727fe4cec90f81bd2aea476c91d804d0c12167c74a4f2792c61f4479351bf923a216444a91bea57b251c4d6895b047e4174913894d042e38a44b08893112a46fe4a7891d1bee2144816520992b6482484589ad12c608fc11c823b1c5246fc4e294f91cc6253c10d92bd2b7e417295ec9c521164af442c891aa57b11844a389c51ec2255c2ce908b12c6398c4a792bd07ba0f7c355904911823d0c82794431fce1d744ac9445128a143424f85bf25863de401d93b12222095c8ea8f8b099a3d244a481291cb5510e3fc87fd0f4a14ec82c86551f1d41264b18947257a3d844ab859d20921ffc3fc90af20861f447f3895927b2510c98e82572222413c7c68ecb016a00ec0188f79128a519c2e48fc32672252aa21c9630b3a517c82794bca093258c95e87a52092413c9d351bfa11648244d6896312c222dcb075473a8e646fc4a4560f92c21ab4b075209929a422c21394f8a53f1fcc94f5653ab3a4c446648957129633d44ac8d65197a594c9b19209252a510a973c95919ea4b9ab24c94f2b1638c48c09648a7d3452c35b894a9e032b84a698adea1ef2544087845b21ed4fae489885127d545deadb8f6caa471e9ca91506f92ae20dc2ab855f20de45dc7808f4727d156be9f28ff716d22dfc5cc930329424604ad7894ea5e74b649798c3d261e5284b2555b7997e32dc66a95b6ac633ff49f28ff716d22dfc5cf9631181a43648058c09211e4bc47b5906d180a4c3c97990bd1e55428612e8083269150066698cd12bf232da7e6d17322353bd64a589470a32449477a935aaccb509c9a84ef5a84e3bd2931c90321593dfe4b095691efd54b64b095692a5a3d027eacc3f175625244a794a115f24f947fb8fe9173a433c604908f25b23da45b48b7f173241b4602930f261249fc65e934525c6303486c92eb1ed63f949ed923119824bbcace8d65128e41a4ac791e5234258543e6912723023f247bd50658f4246829c5c30b0865508e4b082df28453abe4a78eaf24ca4e2a8fcc5092576147c0879402a717495c9c551459cb2544aaacc02f0256059284bcf950a1e425a72cc4d7099e39644a45239865648e28d7c31b1e79576699c9192a0ef506c7fb8fe9173a433c5b48b7f173241b4605908f25f2305460392332af641daa26d44d12993a8e7518ead272158564a78c3f29425852adfd08b083a56fab1dd229260e58eaa84c959057254229ecc50127b150c62549430a04b40944a355a1ab42253aa84c959062a44aa834d3e51fee3fa45ce90cf1812423c96c8f6916d22dfc5cc906d180a4c3c984927f197a4b8c60690d925d63dac97292ed24623304977959d26224824ac7953b20d1385e76e911aa04b495c9ae503f9d0e42eaa9bd53715bd3a4e7108fc0aaa725f481053e9aa46495a85ed30929aa30fcad79180ab8b57144a350079ed2217442f96531756401a869d0d3128d5556786935ca5931184087824ea26f18dc4ad51dba3b62522acfd59f1751468e4a38edf1dc6140488d4e9f929e1e5c89387a11d3e446a70cc94f24ae3cfc47e93b69c27384c98a559d99825672b06d38310be2174b06529786ce4a5a766c96106e63b327a2cf0f1e263c54abb4f219e2a3c3c78992ff12c621cc8e7901712ae1d7c8e28f2112c23c9499f8f4522d6490c9de9383283a4acc70c87eb0f421fa43e68efd1eba468c4a5913722064a444a78f8b266144de78a8f0f1e264bfc4b089631c3221cc8e790171e4a4714790933f283a4acc8d1894b12ae1d7c7a2916b1292490c9de9383226e1f3489392c912923d7478793312aaa4a6299fc9570ebe4cfaa17d231285d589689981650b865892b1bc0b922654e2e324938aa7771d7c4ad5195a08241f2761cf8b1d8545f6a1b894eaa7322744774ecb893e00dc4a2526d8b7a49b28dec16d23794906afe8682a59b422cb0c934ea82358649c95077a0ee48aa802cce724564bec9199005261635a4914941125d144fe5cc9181170146d631b895aa05322eca5e4ea1a8ce172475053559f2a01ec9a754119d8256e4671509da83a0bbc84e548991f623f4a444fbfa082192431f8fbf2739435e86b941126a94b1e3a887fc9cfb4c3c9868c172466476473e54d18c8e5342964c75f00b24b22833cf5d2061424612990909e9f14847a74f019e024cfa759c6410b8247faad5c94900b255bca2d95aa9f332144478891c9d23049c09d8f40a3e7519c09491fe9f2322343fc543792c6191c3249436ab57252402c936f2b564db2a93d52712c154fe20c953ea953442ca545055a0aa2532872d08b112e4ebaa22c0311f4958be2f084991ef14cfe99f8956a407480c4a753d3a7a6490c9b0562da55a44f2b13c63f2725589673591229cbf4ebc72f92b2a3db17b482f55bd9076)) (q (ReplayFast.packedGroup 6 0x4dd47149149227a253494187e92636469a8a8d65f12963cc422f8ec9128e115c4b1842b085211744a4885f124a5974479894f22a24a1caf192150f324ab479b8945099a3d1c751924327223a94381936b2c3a38a4a235215907244f2943c85f124a23cc41c912112ae251c943913ca2a33cc422b89631d92251c22f894910be2494479842b0852117438091512bc608ec90a946d12ae44649d19287a80a4ab4943957ca233237c88c5151a4861c04798845712c6252442f965d129e5874356894c9e633cc448f922722a145be92b902c9e633cc48b789631d92251c71b8461107244f271bc91b123e489c71b905d0b3a527c3fc4e379236168471b949fa93e22244774f319e621c044ec905d244e247a7d7d24326d5466e016809301813cc6764894722de258c9eb95d712b2597c4a587af0f521e8c3cc8f311236247c731895710be489c4a4905d299a08fc2d0912529a65364752919b226145be22c891f244e45448b787af0c6e41728a8c7010d7e41728b7c8392279597e76489472492116422b845b1236247c913965f22de44f444487f9236a167482e516f8d7246d482e565fa4921ebc22b891f244e18dc82e4dfb906e37ea802d4731df64012924c8392492597c8b7894f20c6258c7648947124a246c479845d085210ac22f91510e023ebc2d092ab224253843d18799280a25344ab94d9253d45464a7906322a2578c7765151929e418c49291510f52255c47989470f3242ac3d1940526b6450c943894911e6251c855894f20c6490c4a3936b2bc650149ad93ab1f164a1ca1394d326da48dc0df9130a2a344f49d1946d2486411eaf1936aa233490c447936b2bc61fe2924c6b7107249248b7894f10b2214442e906312c644649ba90471f6a44f48a885bd1dee1a0c326934f227a25647989611255a255c7ac95ed27c5446635b883912c63b244a3846108ba247c913863720ba1ebc2ce949f11dd49268b7894f20c6258c76489470a3e14249218637111a4dacaf189a7280545be4b188f522de4924492516f8d6e3b244a388f525122564731892508ba214442c912122de44644ab85192999446635b90470b7a4462764d61b2a923b244b195351c5208ec11c9063129e23d449291d310a2216481392ff28ce4e22764d1b508b2115c86e905d244e247aa9ac105236a54d28b7c6b722de411a953d2a70865593eb2795b69ff34f947fb8ff91d922beaa21c851288550a64a68e29241e0874a7b93a72852258aa17d2f1285d510e47c891ca0931724b034e959c52087493c563f8a1e58fa99dc0552bae25629bcc36706da40c2b1fd63f128d59264289648a2874eac4928ead228551ae1f3941d2279592642c8f42a27f423c97c8c17180a476489f906ca38347043fc53ffac324e7a8e0c7a528053f16aa692b312ae1eb48d052bd8f52595a7b2cc3f129e52849718c0d28363fdc7f48b9d219e302497b92eb1ed62b1c7f292ed2462253460b957b212a423c98a92d92c7a46047b493092c2a3d92963c7d5258d48264a8936124124daa88fc957021a02ec88f56078d56127c7bc537592c222dcb07561dac3a2542b1ecff52c7a39f2764cf012629463e3ab918e9be3255c6649632a9835304a015449a89237c49255469912621644904eeda7aa4daa72ec94d03423972ac4c961275e4934ac4512b92b20e348955439a872258275fc94b074204dc8c14fbd929a0efc7de545992a2085c94689a726d54fae4a8822526d13d6e0b58f5a9e773cec8564f279f164092adfd5bf20b93e364a581a127ed46fe28c894aa3c7410c855503ba45243447d88c3eaaab555449252659e7e3c467848f0d20f954dea9b8ae0a48b40e4ab2528392c621b4714892712664a0c4a794bb124a21648164ed39da6258aaabc7d10fda555a81cc4cd207155967c584cd26d94746864845d12c2256c11c8e29135a251c48a8429112e224c44a894b23a2253410b894f1bee42b49db902d2aca183c3018f9525323e2c9c851d192c638a445b91d11e8a41f4436910b20b21ab482792451e22085c93250c9a19208fc82e922712b626b44b18e29128e40ec23091e312c2224c44a91bf116e4a0cabb821720b219543568f8ca07708fc82e9227128e256c57c90c920763fdc48e8d651c52489c4d68f45128e56ec9048239270621644288f272ab655dc7b38b6927d651644a795711d7e193c92b894b27423bc4776960d28d23b249ba9298a8b3489c4a395bb175658d47f28e29135a216442895772ab621744ac938312923d1411f8c75047208ec57c81ff042e07e40fe94592c0e30fc60a919d25322b7c5ce93db128a546c86792312392303c8c090d917024bac5cc8f6b20da302c84792d91ed23304ace92ef257a146491d95fd0d463aca95ecc15187e489c71489ad12c64d146e8823f18ea252c5fe8129180a53145bb930f2c2a4c2493f8cbd2b1e4af44b08895116e1ab4a8852bda962370c46e889511a254429f5c85d12b221649c1894927d607cc0fc919d25322514a878f950a324082864c23f20ba489c6e8895b158e48244d6896318ea08e411d8e2915f2251c4a68c17042e55ec4a78c3d27ca3ec486493152b9e3fd44ac8cf524464af42308d65268a56ec48e8949175621644289571288258d4aad894b17fa3f94606918127b643645c0923125d62e7c7b590cf1812423c96c8f691982) (q (ReplayFast.packedGroup 6 0x4d826fdc85f129221744ac805910a221648da8951222638a46fd894d2706586c0828dff0d4652e4938946724fa1724aae957703f2251489a891720ba01e4a184dff90ba256442f89492c3637ec8da895120c625844a693831bfe522c90d90572b5625140fc8f5d20ba59243528eb2a973214442c86a324e252e49a74ea9a36a2544082895b23a6214442c961b1f2a3aa44a686a324e24d54489922f24864daa917ce29222655da754d1b512a20414754924326c13aa68da8951020a474cb0d845d1d5248bca74905c9d5346d44a881051d52085c921936a9d53244cb0d88a5236a2544230845d020a55e4037895b10ba256402c8859129e3aa47149533286e55c485682df1c664d4a754d1b512a20414921936aaa67253c489961b114a422c4b1885d12b2216442f965f236a25449c18e29047250dc8139057286654cc72b8ea8a45f1ad481650798d4641e2aa3d54712c148b6890895a9fdb22d48d952fb9296460c4be9220a6c71ffc8308f86a7bb2544087908923a24daa7fccf111da545de4a8821d08ae4da287ac45f21115636867900b1756525c5cc4f159b4a256c78a958d21ea45da8b7d16f129d441e8838944a997532c8f34ec588ba115c7628960a8a325841b38f30a9bb53744a354c1928a133c3ae94c0a9af4a54a6b50ef9f9247229bac1ab231955568da8950a99f2e048ec9180a5b71924a5f52258eb21fe281dc7112c7722a498e5305ac7e586c4a38f950a1a4c12a5fd4bf12953ffe3d790aea4474b8ca0d8ff7262a3fd49118b9d219e303c7ff8b81173241b460592f725d63dac7f292ed246248ac9198c0725f24b647b48cc125de5674b1e963b1ffe48ac919930b2186476460b4f7b9ef646049159233261640ea96bc19704524da2980c63f2bb138763ae91f926b5438e8718e1d22714b464b0914726ca50741dc92d0a183597c4ad525ba486093a71ed0a5268638f492d550192a206649b451b7a36e252a82ac21720a950468459410ab7b20e4ade8960a48349049d552c9a4864b22979d379278d480e3259202a05b252cb1f934ea7d30bbc9f4506fa116225c8c15113844a08746fd50019dca3b8480053ffa1164ffa800cf3f20021ff2789cf8b2569490692091fe9bf737ecb0d894d129e18fc8da89511e262584889954908ba11644b1906f1f4246d44a8961b23a61a8c8ff506fa36a04144a85113a36a254408291b524864d82acac6a52c7e1a0a930d63f24c13c4e4ad965facbe46d44a84dfb9bf63c4caca895a9e2746d4789924326c13c4e0828dfa9e1f3c3c789955aa80332f4a005625a8ce25842e4894500620bbc0cc83732c4a444a90dc19922194ef62e48945277a490c9c1921aab63253c37395b0a7d31d7c4ab511f8206447a757c5091d5d4276176909ca9d3489c48f5487a1160e7448f4fdd92a238a437a5155929e45547ee4fd192964ce47e84fcba44e3f2a7e9c959128a097c7e95631ab5e58c288fc0bd223d5226a44894c9d9f3b3c4b1544ba8962532793c04f1e4d3abe76f8eae9ce339c44a452b5a56a252291cd23912c55346a68894aa4db49b44a55187a30e2582759ceb3129558863d796209c5750743dc4ec3abc63b0a7a7c8a51e9d507ea0f89609c5f38bc71552b7a56e586a93ed27d2c3537ee8da8950ab2b5654b0d85c9128a013c2de85cb129a170ca33894f0c7e490c9b7965f12c2253c22c89630dce56c447a860f2aed3cc64b082ef228d4aee08792baa2a3418c9b44f5b82ea3d6ab2fd61b112e597c8da810522a246c49b051518c5a2522764d61b128e557cab389451f2a49149ad5121a2423b24356894c9d93448476486ad22a13b2689087011d92251c798845f08ae258c214845d12ae20dc3d4875f234237ec40194872bc624a449a94e92512214442c924312b24fa4b0e8945129e41bc8165151a2421afc60b91210e024544b2f894b1e621064213924325e6253c10b922103425404b0e52f3a4863b2457c957b158e4f947fb8f31084e597c9fa91210e0231d48a8845712c6117c9a2894b128e35946d2845d1b822ff47d888f5262a4a244928ff512b233d442f885110b22234441960d244657b4a668bab2ab646045c08b9f219e302484792f31ed24304af18fb30ff1430663a957b158e4f947fb93151fea488cb1a8c0d21b2556c8c08b81173e433c604908f25e23dac97292f524623304977959d12c623d496e8feb26d6587471482230442445461e92ff1166546c71890c125be41b49198c05261a4c2c9849301245232f4ac794011eda33b496b92fd244a3dbc96d8cdf19ba38ec1488287299d44868a88f3108ae258c96e845f268a597c4a58ec9128e3fac6b28da508ba3704213842b08522ff49728af92242255c66495551f164dd44a68c172882490c30d933326da2eac4a290ef026e133c5bb895919ea39c441c90dd0c6e3d0484a9149227a2b1c63a94511ffa3bdc3d1957b2b5e58d478093151ff241b46068ff52302301486c8b7f261e4bd45cf90bd2462433c93f93dd181232dc8478ccd25e24bcc7b58f6926c6567465e8f6d28024b5c6768ce9244a4bf497d8f6f1fda35a49168d67245e3b047ba8f632c2a4a0c7d9537588ba115c9ba8962aaab3cc422b896308be117476495552507578c9415555a35255f444689252aaa538a941d2431e62117422b89631d92251c381936b1072) (ReplayFast.packedGroup 6 0x472c4a2839d12961464728894f2a02085c4a68e4fac364a2c9ad8f1b24893f7eb0d8fde9ca34a2c1ce894b2396251428c908b06d239447278e2308ba486c0cc963728ce3c6c9a8894d240646241df9109251602ac9429132ac6f4a2c1ce8e511c9e58dc8c49573129958de945839d21160da40b29573250a25341df9636a3970e744a583691ca2393c0cc91cb129e47aca08894d23125562a08c6a30c7e50428f5d28b073a252c8e5894f02560da47288e4f1eba388c22e95011c52066428f905302ca47ac8c4894d0d4618fc82f926b222e241c8a051cba5160e744a583691c46486caf1845d033245dc4b191cb0a3e1424829908912b6500c736d3e91f49472e711845d2a02085c4a6819922ee258c1ce894b21160da490d95e30d46472c4ac8e6d208222dc8c851cb83320e34a324e6d83320da44ac8e6d232239acaac4e6d92b20e744a58e2308ba540410b894d033204ac351917712c6422c90d95e31cda51928c8ce232436578c22e9133283a0bb48c84e6da116256c9c18e2308ba5404714836903320f8c0178165203a20e42fa8e6d11de1ea484d91cb209a3f9c723943aa20f4a2c7c584d726dd4dce945818f26e601548835271a4e2388c90d95e308ba54040cc8e87284a0e341c189592c361174b0090631f0a42749d75425ac363a1ca128e23033245dc4b19271229a40d490d95e308ba54049b6818f086605bc0b4960120c640f4ab489591c724ebc8d7941d20e950969458e2308ba540410b894d122a3c6a743d61b1c46486caf18199129e4d6c9d586c91d0e509448a9664a84b586c711921b2bc6253c8a6911b1dc60e344ac8e232436578c22e81992112481c8704e87ac364a2c4a78e232436578c93893ab0d92453488d935b08ba54047148199025249144a28e8712b2451426b83890706509404081d4a84b04a49b78e1f2ad250944a69189005e0592a12ce1f2ad2076c35193990bca5562743d28b2c364d6c0949245128a446c7ab9035071a4e2c2198e87062a50947e693bb12ad49c69458e232436578c0cc894b073a04a4b1292452abe2512b12d61b26b54536b0d928b1c461174a80921b2bc6453448a931b26b6253478d861b2516066492289452bc6537c4ac895b021e42baa6fc38d29154536774941d1dba3b7c711921b2bc61174a8091270f46255c923914d06e60e744a594df1f1658944a5819924e24b349a8894513ca55640f0894ca4e34a2c81c8ef4a9bf586c9ad4ef5a516586c0cc95651e363bd4a6f5191a40e1fe2741ce2326d14a3eb0d928f2515409e99c9026a1af388c84487f89e5b1ab438093eb1299402683690091756525c91550ef88c2256c8908960a86b4e0c9985005a516130426194cd12914b8697087fea7c3444c67a89591df6567467592fd27c251cca0d8ff716d22dfc5cc906d180a4c3c984927f28024b9c802943521de460276aced51e5a435a761cf8b1c5d45168a2928a9d1311743d48960a67b586c9ad51d59d5a3a94a234ea9ac363aa2925d28b05da4aea88ec5192acd3b264a581291d915216b0d90bb26da3e54a425349a83a422c82088cd256553f6b0d928b266240cc7c5897929fa4d6a9dbcee31d5d3c9e945894f0a32251428f90ab24ae3c9c481936d276e05d47485465ac364d6ca13934ea1c7253498f90e2a0d7117c087925aa35f10cc9c591ae9c5f586c3ae9290a7534a2c7c584d72751388e31b895a9c9b51143fe4ea98eba46a295bc10f24b5409e31f9020aa9316849454dfba5163b8c77290caa437486c4a85113ac362be2945d61b128d3d8eadc8f63251545f601880c2a3a718b44ad543f8d6e172ca1f565f842e496ab1dd0590e3258ea9d3c527274d43060b7919ca7a7253496387fd2b22520482c86431f1d419e4a493832856419c8ce550992b20e34a8454a788c2256c31b94a6ac37490c8da8951020a46d4b0d93d321822584886891aac37490cb0d889712c246d44a8965f08ba4f4c8e9936b22fa4c6c48e517da36a2544b0d889712c2597c8e9936b08ba4f4c48e961b129a1a8c8be965f27a646d44a8889712c211644b1845d2bfe2294913905d241e46e47c7517dac36256c8be894d0c82190c889517da36a2544714961b112e2584b2f895b08b2228c4528217263645f28e9d1b5020a2542889d61b114622948da89511c52444ca545517aa2e258a9bed0cf26fa402ab2fd1b52486597c9b054a9a952258ab2fd1b5020a2542a1dd43b12b554bea978960a7a7586c9e986b52cbe46d44a891d308c211644b1845d12b6217c4a4885d12b201646fd95492c36409c82e8105256e422c4528ea91c9a388c717906b05ce0c74a329349223a255c90b825d10761d7c92591d5267a2514ac88e891d863a0c26391910c52259a95bd1b512a2597c8e9845d20ba489c48f51d3a48646d44a8810526c14f4e9e989132c36228c45291b512a237ecb2f95492706256c08291d32af2490c4a8961b256e4dac8ff8e29042e45f2a5cd0411bff22048d94e2f9c5e528c79e941d27d20bb47a89059100539361868e4c9c4738bc05f80c705ce0234711931ea04f256ca339243204d4f4e8da89512a9204148e9934f12b6519c9219026acbf2584b2f895aaa9346d44a881052a924f4a6fdd1b512a204146fd91b523a625426fdd1b512a204146fd924326d537ee4ad91b512a237ecaa481052486)))) (q (q (ReplayFast.packedGroup 6 0x8ec10e821712c625348c791f32aea246c48e908b244e4174b1087ff0ff21f644948e9b2902465a8f9c12923e61a8c4a551cba5163e2c0b791cb025604a472c8945129625647ef956ea3973e2c0c7910723954c8eb0d95812bc64d6c7c590f1129e256c0cc948d26d24c8c7cd894b1f3e4ae4a9f919920ba1aac4a64f9bac365234991819921e2253c9b495812bc64d6c7c5895b1f3604ac0968121128a3f7c7c2905d2a7e4e0c94c82010d46552a7c2d48d0d6a4c8a7cdd5752a7e1ad482e5323ac364a2c0cc90f1129e4da422c89631cc6560472795e326b63e2c4ad91f32aea246c48e953f211623c482e8f6112ae0dcca2b9323114602ec05980bd02ca4d9c2fa8fa7208247fc8439196a91b18dc4ad4e63ac36578c9ad8f8b21e2253c4ad81991c52398ca46938310be55d494c812d024205bcb028f5d2c92521c8f987012516586cac08e4f2bc64d6c7c5895b21e2253c0cc948d2aea38a4731812d02424e0c42f929902de58147ae9649290e47cc7cd8945098e05c4a1393ab1d6e4da422c8963231e3e1482e82012a961bb43438e249f0b586c9458e4f2bc64d6c7c5895b21e2253c0cc948d2aea04b49c1885f253205bcb028f8502ce05b442e89591ec2447aa43d2030c82552aa46d28b2c3652347318e292b02393caf193ab12b6066448d891d114a489c78686ff26d2417422c8f6112c6255c49783730ffe1ff4a0e879b2b663cfc4a28ead0a9217248ff548dac36398cac08e4f2bc64d6c7c5895b03323e7c48d891d114a228c33686690dfe586c94593ab1e1a489c714936920ba11644b1892b125e1ffc3cd94d92919398eb0d95812bc64d6c7c5895b129604a47cf891d2572489c37f945720b943c6945961b21e2252c094895b2b020664731896308b23fcc9ad8f8b1f3e247495c9227290e18dca2b905ca90f256c0cc8e6312c6116431b93609cc74a2cb0d90f1129604a44ad9581033223d47318fa1290e56ec9c194852bc616747f985a123a23fea878d61b2516256cac08e4f033243c4452947912c623d47d091e12bc6167495285a121924daa8f0d61b2516258c9d5911b1f9a155c8f052a59fe64a2aa3cd28b21e2256c727819908b23fccb0d8459114a225c8458fcd0ebe51e47988956a1e34a2c4ad95810332246caeb8e6312b2258c22c90f11fe64a92878c1992b02247c731896308b252fcb0d90f10d92392c9d54e17ac363b8470b4e4fa36a11840cc9088a3970e144ac532d9c524cb49b84e4ba516578c72553b7a516253c4b1939d11ea4eda90dc7ab20b6152aac0d28b2c3656041ce894b0732422c711845d0332422490d91cb2a02578c727812b24e245dc10b903112c6253470d87f9283a47e40c793731f16256470e895aa3f3586c9458e232436578c0cc927122ee258c22e90891c9e386c3fc941d2a02085c4a691cb2b020e64818812b073a252c9c1838d12b247e48839359264e3b9ca018ead0d4617d49ff52719c9e00bc4ad927128f239b2938d28b2b020e744a5894f1c9e04ac8458e2308ba066484495011c52486caf192710a12147ca018963044a253431f92d7071a537c9b9860527424f0c78691eca5af4a2cb0d894f2b020e744a592710736147c711845d2a02486caf1819921121424a01896325ae3e54727812b1cd600bc08691cb1c1e25648129145252147b6945894d073a252c28f86a323da49aa812d61b251625649c1842d0836479c749935d204a46ac99385611eae413486f93411bf2003c0068f3d12ca0a4c9e55271ac3656041ce894b1c9e04ac735802f2116388c0cc91cb2436578c9ad8f8b24e225648a29613220e479c95a91231c4252fcaac8fc10c7e0f4c0519108a4e3586c711921b2bc64d6c727861b29bd393e945961b2b020e744a58e2308ba0664844921b2396578c4a285191fbe39ac090945b23ce393c4a7935b2b8e3e2c94c8e7b24e23f343fc87a112ae10c473852719fce10c49a54e4fa5162514711921b2bc656041ce894b0a32422c22e81992a02085c727894c9cd74a2cb0d8e232436578cac0839d129614640cc924526b55606945961b1c46066490d95e32b02252cab3955f02523e544a2924526b55606b0d928b2b020e3422e8e230332472ca808e292436578c73589450a323f7c9ad923b248a4a64938812d28b640c47af8175129e256c9d086470c7e25341128f211e86592445189249cd7560422e8e2303324224a6f8e1b2c36388c90d95e30c364a4270dc02f28f239b44ad5581ac36117471181992112486caf18959240e5604ae392912c362514017812b1c4611740cc9089240e472c90d95e31f16451488391e712b605a470d8e21129e55647e090af22e60dcc7ca89570f42446aac0d61b2516559caaf8f952b022512749cf8b1d26441a95ed41d0f524aca8e5d28b1c4611740cc908923960da490d95e3257a39ac72895591f2a44744a252bda6ca0fcc95e94829ca3388c22e81992112472c1b495011c52486caf19041076a0efc7358e6912c6256c72891892cae50749d787a32982238ca3e56578ff2595c7f393e92c6e255aa60d61b25165564a0e93af0f52255c01d8165266a519c4ac85f1298146263ff91e50ffa50744ab8fe72c6f00ec9d84e51ac360ed44b18e2308ba41048e595011c52486caf187cd1e2241f49ac8f8b24e1472e9458e2308ba066490d95e32116) (ReplayFast.packedGroup 6 0x256c230810f2be93ade33986690cea57f4336889712b65724aa3905d1d6e489c48e895b10a24e0c33a86690cda19cc92092271292225c4b095c911462294afe9243111a220c9ee957525323f348b987fd037e04dc0928e79129e3c247a081711e7e3d748f78eab2c9251d49c64eb7a44e25244b090f112b638a4964891d248244dc9c18eb71d16490c314863b249e2234b069575253211643fe8945037e04dc0928e7912c61f547a08967093258bc7de8f78aa8f18dc4ad54339c462544a19954724864da2aa3c95108ba225c4b05433a86625241c695fd0cea48ec921936ca86738a44a4895b0cda57f433a86690ce604a409a89452866087410b8963129a58bcaa38915248244dc8fc92712be2471c90591c51d6a48028e3c9612bfa422c820934925664fa48e387f8abe319b4334889d2be1551e4a68963038a38a44ad845d04763b144b09547288e22dc4ab8629267a53b480292710a5e57aaa19c9151c52490c4a48137071a57f433a866924764a644519432a54b534c9e44e1b929a386c952910129023dc27bdd1f3128959668728ee32cb1554e84586692bb24ce4aa95113a2263dec945561bac36570a911d113244545be8b7928aa6c7586c9b15241ac364902a67d113299d4f4e9e9928aa9bb586ca6e53ddac364f72b1ed1132c794916922928aa07340e49455565aaca4a2aa9bd5372515478e8f1928aa3a3586c8e850c9ac364322904d61b2411555eb0d9556a27f444c89f4e959d2a4a2a7b2d1131ec94aee95d928a9cd7586c8e854d3a9a64a2a9ecd3d925153e067c0928aa347586c8d14fd5ac363f52ae2d61b2b893a7eb0d8e9ea757586c9d54eaf9d5e4a2a869d61b21a558c694591132c613f36b0d8fcca12f425c94550bda516444c85e5077a22641daad7d28b222656ba70cce192515446eb0d911aa0d34a2c88990689e033c049454e7da22639f28c0d11323013fd68898ff49fef444c7fb4f619ec24a2aae5d5cb2515553eaa7928a9f573eac9455561aac24a2a829d05325154d6eb0d935aac2f585c94554a5a94a4a2a8f6d61b2b854b5eb0d911aab8f586cae35279a4f24a2a7f9cff3251539d673a928aa353586c8d455a9ab524a2aa31d61b28c554eea9d928aa9df586ca775513aa264a2a736cff325153d367a6928aaae755cc9455327ac36446a7c3d61b1f0d3876b0d935aab2f565c94552cfa59e4a2aac8d591251551dea3b928a9f633ec49455571aae24a2aabed61b2af93eceb0d8fb2a95b52b494554b7ac3652daa6cd4d92515542eb0d950aa8bb586ca2e4df79bee4a2a7a3cf472515530eb0d94c2a8f751ec94554bba9764a2aa70d61b29c151568899454a187444c86152dfa2264b7a868d11321a14c5e98b928aa523586c9485285a50a4a2a928d251251549d693a928aa4af495c945523ba4764a2a9b9cff325154496b0d9124a1db43b494550e9a1d24a2a87fd0ff2515443eb0d910ea207586c8815101a2024a2a87cd0f925154356b0d90d4a197432c945509fa13e4a2a85cd61b217142deb0d90b6a15742ac94551f989824a2a70dc4c9251549c6263928aa54b130c94551e189964a2aa3cc4c52515447eb0d93aa9c4b15449455391ac364e427c2c59f25154ae626b928a9f37133c9454e59939a4a2a8f9c4cd25154c8e288928aa90f147c9454f7f8b2e4a2a872c59d251542362d0928aaa97166c9454ef58a124a2aab4c5012515588628d928aa91b141c9454eb38a1a4a2a9cdc519251550a6b0d8322a37315649454e638ab64a2a78dc54f251555262b9928aa10b15549454e4f8aba4a2a925c55f25154cee2ab928aa2bf586c8af535dac364d7289bd61b26b54d66b0d9358aacf4a2c28885012cb24f62ac0d0f12b0246fe945812b025246fc4a25581ab020664ab3908b123644dcaba895aa26f56048789137128a422c99d895aa26f4a2c28691372b7d559e94590f11f2a560498295671e9a25149258e4f1f1601544ac895b1c5e4214aa4905c9c9f43c498295810332256caba891d244e46d482e50f1833243c44a78e4f1e36253410b91b526d53c6e72781991e3646d49b54f1ba36a586c94590f1129e08744b18f1b1c9e256cac0819926c24824b0f859d2b864eac7c5957512362474aff86ab1cc607bc8c988a52372085c714920f28523ab49cd4e639f16186c9b7561fac36417486494e89e37586c72790f1129e256cac0819928ce04ac094894512963c6c45288a32c3e398c714821d1d661c0435290c926c13ace6fd8eb32951398e9b5925b0e0211646fd8eb312c61b8ca54561f9c9e43c44a78199129a085c8da936a9e374a2c094946703324d3c78d87012c3d393eb0d928b21e2253c4ad95811c9e0664af1935b2756398c8e5948d1d5a5884095812d02520484a2d89451296480cab4891b123e3c6c9c18ef52a9555a6ab495e32116225c45288a3211a258ca2f941d21ca3dfc11d894d290e52a2846c459076a4232b10d61b2b02393caf193ab291a3ab40cc935b1f16256caba891b123a422c9138f0d2c4257644528f3f264646d482e5323a36a4da422c965912c55766aec894aac43586cac0895b1c9e578c9ad8f8b21e2253c0cc9575123a489c48d908b27565234756823b047a087482e89632c42517c4529456a91b586c0cc95811c9e43c44a795e326b6472c73193ab1d163e2c4ad948d2646)) (q (ReplayFast.packedGroup 6 0x1d74a0154dba9b6253c7728edd23ea5874a2c95e31c0a42fa8fad4db129e085c85f894b129e068491391f502f2460c84590eea9b723f4a6d53c3ab8e2542a6dd0bf12b558f65bb963ca2c32dfc5c08b7722c24602a73c62d12b5597622e8960a0a30e744b0520992a2066490450118ebe1fe29fcc63f27f238a48089051044a085c4b188f5215940463019010a0a31a8c828554babc6552c9b05051a0a218fc9fc8e292cba539c47a94db278559769fc90f312c6228c432965ca9cf388c9b0861529cd41462e19603290e18fc9fc8e2920a2413c9cc8f4320f623044b1948921e5580e31f96032bc13d0e31f8e290db64f0c10e89631182240c7a190ab21b9404671486db27862404a6d53f98c564da2830cedd1db6252c8559392ab33521cacc906127f242aa9b2c961073a4d92862cbfd2a8e2fea811c94d0d4a253c81190c4a74f2534a4093a712cd55a6aa3956921dd3cbe5bf8b9eaad34c4c92190f4a9d35074a7482ed2ad23cba7bacf7520213cee4a6863f1e76503aab4c2ed12c220fc1758956a1bb170ca6886472c07551c3415023929e18fcaa7927920454e1e9c396029e5f258444b913ca9d31adc8b1513ba14e0bb4087913aabf3423c97c8c15180a55ecad7906ca7bf3c3488f50efa36a254497f90ef248642228a8c9512b0206648a889609d97127c254894512ae04d476594aaa5df4bbc9ef95f9197d4bfeaaa92ff29d2417479790dd12b53cbea748f2f20ba55a49eb9566aad33cbca74905d2ad24c8c87293d321e2150435587ff2c8a2532878d0f11c2225247978f9529d24174b1f8eb3128a04d47e1933927a63e0492193689f0355a499190e5123e38a498d94f7129a55147c09647241543c679794e9129658fc82e4f2fa9d23cbc878894b0d6a4172878cf2f21e2258c708894927a653a448d905d21ca568c35587ff129a53e489483b91cca1f4c9938f551ca93cbe87889631c2225249e9891b29d23cbc82e90e52b461fe4446895aab47439488f941d0f5e1e6c3d587a5264e255ca69894f2b46087488293c7225e05e49bc903112b20e848484f2fa1e2258c7088f2f29d2247c48d894b21da4e4c7dc920320ba4554872879b0f4a447c99394d32261455682e8f0521ca447c3fc912f1e1a1b247458e9b22aa50649e750f19c2225249e9891b270653a448f93d711ea41748728e6521e2490ca3250f1a1ca447c47a90f1283a1ebc3d5954512ae3ab475295d728423c147c5894f2706252481892432531575e3d589570f5e5074a1c894d1f1e53144ad50f1a1ca1fe4446895a9ccb253c35586b5129a252ca7c952b03424a348fa81791cc94f4ea74891f1c2225249e9845912c64f5c47a894f21e241748729567223e575c35586b5129a252c75f94f9034244c48fa91b9213e40c4aa2945f077e3d549f155d7a7a6256c708894908b2258ca74891b1e5e247c47a90f120ba3d844ab95d712b24f5cab390e5223e31d442c955b1ba248b46e194b12b022ddc5d58eb7295e583489f888d0ff144fe4a28cc9187e3ff4b1a8fe5129e52845ce90cf181e4bb491893451aca1e6c3d295451e023ab47e4941b2b2e47247fb8bfd1fea4604b1e8c0926124bdc89f927f25d64b647b58f6927be567465e96532b1e3054b0a560d92b6583411c82411f5d3ade9eb95671c222524872891b2706490ca3250f18c6e256a9e9c9612242256aab3d0e52acd3c168da961b20b9384648d885f12b53df67be957b1299485e90b8e10a85f0e348a555f78ffe252c3e891e3269e47fc88f889d1d5a517a826d04d2bed40b64a586b9205955063629540ab174764ac555958c7e551caca52e9a4964e42930d261129544168828950a7db23c448e5011a0224fb49745303a5ca4c0c8058c0925ee4bd48368c0525f250ba9eed3dd02d24dba841cd591aae0ccc9a28962a37f3e549cd91bf29554c4e31b895aa2bf49148af52ff8c6e256aa34d46925fd42fe42e891ca01f116c95b4f0f9f62506c7fb8ff516fe4c3c602900923023c3c718907b175658f2ac5d58b129940269819008a5d34ba480790bf262544b69b092452bc644da843c961117a1e649d25617929e05bc1fe9616a14f025c98f915905ce0c6c853517d85de45f276cd39b12894f7674891e726d951e6217936cab8f18dc4ad5433ab2e251287cc4a321f1498e4a7924b24c5551eaa3862d12b557f622f845d1ffe2582aa3c9492a8e19d4afe943312b2443c4ad866d0cd219cc84595c7112e229442e95c512c244dc48e8945213a51e48f0813521fa4f740ea875d1f9a47a4a4987fd129e3b644b18eb920b6421c22c894d2566520489655c79292551ca19895912b619b4afe86750cd219cc8458e23226e571c7c58945026a43f40ea9083248643d495a8e67234250747448e5ea10719b433486732bfa50cc4ac95c7128a43f44a481350cea44dc8f094791f16551c711910f12b6422c4ab80312106413492190f526664e0c3ae937b0ff245cc3fe8f051dd2416c881894f210e45dc9e98962aa8f57244ad5433929257f433a923b2866551c4a48675112e25844ad95c921e2228c336867321163adc9ee8f6112ae52bca6682ef093e3de48f780ad248642a44289575241e258c22c924ea1534a848278fa7129a42a4a9781bf2b0d47be4ad849f1ef22584afa845912c655d4950924326d555d67cc895aa7bb) (q (ReplayFast.packedGroup 6 0x4fec4a48e6f1db25294ae491b512a2117417786b72872276c35a838d1eb2256c835894504aa42c40189179214e49547a080c3046e56fcad08f9522b2253caf3908b284541aea5295c9236a2544aa986a30d6e1ad4737845d1eb23b74770939b224a446c78694d31c4a3c244a7821720d61ffc8f28e2b0f764fc48c38fdd2082456c9c85187ab9252948da8951129e085c177845d27f625248c383f925e53f764b1907d236621ec7ee5391ab9252948da8951042e554c35189db08ba41049a495e7227139bea5295c9236a578c921910ca94b52944a8863712b5400eb1f90e5264d56fe76e8ee1018603047ca95e3264d5296a5289612486543a8f1c09102060302a87d50f129e554cae48f432aa9543eae493fb1292388c9e18959071a554c76e8ee52a1e4e6c4a28055233a4db470a813b1c86258c82c91e312ae56fc80193609c87572422b82251d05478e7ac95532c7e4e6c4a291792bc600c49e1895904aa4fec4a480552b923b747708ee520b2478cadf8e43283a0c6c737550faaa6492c35b95c927f6252471193c312b20e347ac8edd1dc23b94993950f2722578c872936d284e4d84920845712c6256c9b59059120620e47149003286e255c44d943f28d60714af694a2aa1f492ca8754a5ab924fec4a493c312c2554c44b86b7294a2514a848957107e5842a52c9612aa655a4a524ed99f16015476c9136ab93256cae490d32af242349219046aaf355e49fd8949129e3efc4b090d321de554c4ad845912c61184aff938311e63b7477290592116517c8b49277283a255c440952f236641049b3836d248653f2869d579129e085c927895a9f7f539caa95579aaa655e4a738960aaf346d4abc88fd24964fecaa989511f7e578c70b90d3224a58fc7c5894521de3fc445186672706498c120919d20ba39e4104927b2771498e877908b2aa6539c76e8ee512b63f1482083b912c641646ff92769f7f3efc4a88459044a41ea7dfcff111fa55e44ad9243234d55e6aa98edd21de46d44a8810f08c255e483d94e912c6085c71495cd1f7e498a8b4cedd1dca45a2850c31b21414a969528962a7f718b44ad4e6f9cde3f9c3fe4e6fa14639bc9fd52e990be2472adfd5e30f52410aa21c85f12493dee97d8f7b2a564884af18f95226d554eaa9944312915586479891ca54b22cc43991b2a7834f044b14e439dba3b9482c924b1eb23b84821911b224a4794a0e87af1f2a25144ab80311c854f0637393c0a88718b44ad5553aaa646d44a89443254a117c22e845712c2258c87287af20854a96a2192a51dba3b84877908b230655844a790e5264d510e8da8951254a554c76e8ee12886258422e95bf230642ec4a78f95264e490c8235443a36a2544aa994432242256a922d2452c49510e952894b2116460c85d9593129e3e544a294431fe24ba49c192432ac9510e952908b230642ec4a7924b1f2a490c4a5908b2b2625149229390a54b46d4952955312a2490ca21896108ba11644ad896311e6469caff504792a2578c872961f26d5469e76e8ee512c641644a88883111a469ca018e29208d510eaa9924312a2510caf190e526d65504b0f54439296256c76e8ee5254a554c09a89452486510c4b1905912a2500c8f28887111a255c89293c312b23d649258f0d129e24748d991ad042e57b482093e2a887254422b94b312b6578c8928f0d1e12247444687fca0975874af19124aa83256c9218951254a252c09a89452aa63b747708ee508ae258c82c91210832109c8e8936b2bc654c489287ff129e534caa088cd2095400e744900310054a96aa992a512a2117c23089a708b643bc4b0895b12c6224ca2188f32486254476e8ee126d651648b752a58c6e256aa98c94b1dba3b849259327224a54c28b7ce2922dd39164a5931312a2253c8c181a102f2576aaa9d55312b539869228f952c49554eaa9894b1cc225849898951278625649218e6d2aaa53944a7895724964494a665553a626490c8444e6192963984845839d21dd398673089631296571c4a893c312b23b747708ee52aa64164722936921fe47944ab926f129e4bec8c181a1128a05e49529124a4df492c9374e459cc2258c76e8ee520b223cc4a595c712a23b8410b8e291c8a253c93c8e19234e1a4492595d926723b1c7688f391fa24e3c09a90210cbe3a5c4a28f95281a449497493730c3205e43085553ab8e554ca8295e324864d82a82c94b2b8e254476e8ee1264e447c4a794d3042e51648c181a12a09554e4a595c712a23e54810922126724adc71492789cc3571c92193eaa4df4494a6651579296571c4a8895b2af2578ca578957021e5392aaace23042e4da27a1c45d12c2256c44b9120a18325241c190c0a7874f0c7a182172aa93d0e7a19554a2f300c48bc91569e87253c9e1822512c6240c714924b24f23d0c492908b24de252c7309553204225147ca8f9b25d149be7728ee11dba386493c8ec7129e258c48188a30f9a49ba7a1c85d12b54f0e9e18f42a9cf225c8774f43a36a490c9b453c3a7863d0c711895b1c0a578c921936a9e87256c31b8950a7874f0c8da90ef1e86258444b94e712953d0e22c89631e86256aa73d0ef2a8e539c4a494db12b557f6afe895aa0f7496c4a84f4391e6573aafed0e52bf94e6676e8ee1264d413e4a88e05211247d2702c45f08ae258c8facee51dba) (ReplayFast.packedGroup 6 0x1ff43e690ab20b2190c47088db0d5a45f47c59254a2fb4f0caee900125a244ecaf18e6f12b23f843fe87990f9a42ac89b5067a876490c8335255ab921a0a737d3c32bba1ea44ab87af0f461e64a0e900125fe4b4489d95e3071a256c737894500aa00c412a92551f2a3bd4855917d2686500c7ac8e0724b2429418d8e00a4ab4f0caee87a912ae39bc4a2825500620154a6692ff25a2256c1c687a311c2236ca0e90010d5a44ecaf18fbb24aa42c4a0186432b924e7a858d2ff21623f9c7f09445276a0d9c7a08e7b2766519c8db4e6fa0024bfc9e192d1236a254422e95dd12b60e3446d88b72b021ab489d95e32166565c3fe864324264ab2aeed2d120021ab44ad8839112e5772800d2ff26c625641c693c325a246d44a895812276578c76e894520021ffc859895aa0034bfc9e192d1236a254476e894526c625641c6894b116e560422e913b2bc61ea44ab895b2bda42cc3fe90012427493c4438e2929ee250a800d3c325fe4b448da895108ba4d8c4ac87a912ae44ecaf1894b071a0e74953830b295e4ab49678f512c4a3cf47c591f3252e387c7a0924329bb44ecaf1956f1f66253a859d18f0d5a1f643e692cf2c4a47e493890b2a6c74bfc9e192d12276578c7f087fd0f9a3b744a292cf1f365892968d2ff2276578c9e1896308a64b444a491b512a24d8c9c1838d12b2256c7f090af23621ff48b987a326d245dc7148225129e2534a5d8f071dba251481c94dd20023d1a783c94f1f563c1c8815363a5fe4b444a4913b2bc64d8c90996251cde25647cd8edd128939be9e1913b2bc64b444a492ff12c6114c9b1894b073a46d44a88e6f129a08944ad94e512ae4fac72283b9242658947c58e1f22ae447ca5d87ff27ea57b472a9239278a39cc8714e25a99a2522737d2d112924bfc9e191b512a25604356936312960e7489d95e312c6484cb129593128a256c88f8e6f2976253c92191769cdf49c48fc87ff28c23ae4859d2430c52509cb178966ac43578ca72895a9c3f252c4a481252326387c9d95213a5a225249e192ff12c6114c9b1894b073a46d44a895812276578c7ca9213204242ec99c8135128a3964b10948d23523f844ac895b29ca255caf690b3129a1ab473750b3a5fe258c229894b073a46d44a8913b2bc6529411283b927ea4ab479f9239216539beaf1894b026a2514b178e4f255a3cfc3ff88bd1dfe490c7374e4fa24a46a47278e250eae1d8c3148966a6c74b444a492ff278644ecaf186b726c63e54b1f939b128a482c4ad94e512ae0bbc018917d2102236ca708f591f4a1ff47f38fe12256256418d80551c7b095471e4fa5a6c6256c97f896308a646d44a886b72b32493a840d39b128a4f0c89d95e329ca255c01882ef290e3bd47ca92ff236a254435b896308a642bc3ff87f912b2566484094451f4a52ac1b38e731d21482e9b192d11292256c9cd8945026a4f0c89d95e329ca255c75089591d52490ca895363a6c64b444a492ff236a258c905894f248645da905d13b2bc644dc35b96032486509a9b1d2ff236a25444b18453129a089492193689d434e6ca664fa587b20f6c7d252d18c5a256a97fd2ff12b5571ea408f8ea5ff4f0c89d95e325fe236c3fc95c729ce252c44a88dd211642bc4ac862d12923b2c82e9227111a2472765d5e324a23e1c2a580b31d95390e4a4862d12b544ee4ad913b0c5a252289dd13b1c864b44877908b1d42564c4a24ea192b657d4ae3895125a243bc46d88d111ba22549e1845912c63a84892945f20864d8c99d8ead129e490c9b5961d24153a86ae392d12486411a968d5c712a2256c22e95f49db33e2c70e4e43ab8e2544721924326c1390e22e94e6a277252ca7391b52486443276ec94b073a564a9e1d2432b8e254423090889cdf25449b493eb241738a49054f1592ae331c78a54ff88aa0c24a7f50b5a16a25429fdc45f1c460664844501fac7e47b2b13d62712954cde316895aa2cb256490b923b22c943d67708edb1dc6258c47a8ed29e0b41747598f04a86f23d4add4fed92c63cfc82c8fecab4f3bd485592ad2b4d37dea73889b113a24546fb943721594c4e98990f512a13ffe8728ffea4730fdc91c9337203d554e711822508ae490c9b455c9a4a64ef2a52d4a52b9246d4aa995e324864432aa9d55327f6253c9258e6f12ae5294ae491b512a24f0c4ac8f591dba3b848019125128a44ec8b489632486390a9fdd4a52b9246d44a8845d24865552737d4a505de39bc9fd89492b924f0c4ac838d2aa63b747708ed925a2519c2e48ea12766256c4a28f952a12446c88f894f1e124de472652d19cde5294ae491b512a211749fd89492aa63b7477092d1006225149cd911b129e46c4aaa52d19cde52948da89512aa63d6476e8ee125a24b240878217212e446c4a752d1a94a0bbc8da895125a2429c83592432a1d429ea5295c92aa64f0c4ac8f591f2a4e6c06190a7128941ae8358e6f294a57248da895108ba4fec4a495531dba3b8488d911f259a253ca698f31042e46149bc93c8a5a341ac73794a52b9246d44a8845d27f62524aa98edd1dc23b94b1f9003223e4b344a794d31e12085c8c293c90ffe4de43d792d0a0d75294ae491b512a2117417793fb1292554c35b94391cde4f0c4ac838d1dba3b8476c906b26d2555472192991c52253c4b18f27223541ae9e189592aa6))))) (q (q (q (ReplayFast.packedGroup 6 0x513497050ad9c464b644a693691c522294aa3911f215a1f443e6905920b6432c7568eb11f1e4e0c90750ada5b2228c45292e1289b4d24a26907ca9a34b64ad388a51146469c97f894f1f42534485693270fa24b84a0e93492ba2256c4a688511fad42b696c88a521163bd4333954920b25754970894d283a4a02a68d2d9129e3e8430f88f52a8e229445191a729a23bd4333954920b2575485693b925c22534a4a8f332692529408793dd2366449c74d95711da9534696c88f5264e53443e892e1269245c48d951a79c464b64af18242ab93388c82392d92b4e256c2308459114a3e2caa395c92ae2469c4a2862d27d1469e96c8e2312b6118422c90e9224a3ab482c945f1bfe3cfcaff88f3234d37fe71196591dee41749138dff2a7d55c64a78fa111ea2204ab886e7129a52948818ee329914fa67c595c92b4e256c45292b92a8e4fa4a1a963f23b6447aa1ad2d91c46256c230845928be5514aff88f3234d4fa6711895b0ebe255c82e93e92a7e0d9ca1a51db8ebe255c75691ff28ce476c9bc93e8ab934b64ad3895b08c22294aa3927722e6500c855911f1d5a57248ff53ed9c464b64ad3873d0e7e2474913905d27da43942309492a5734b647118f8b2b4e256495c8f9b128a3f84a5e846112b6573c3ae885d208e5012a5ecf8b12b24ae47cd89451fc2228c452908b27d94f7671192d92b4e422c45188a527ba4814087907b254252f29f6ce2325b24fb4ad38ff326d24a8484e94bda5b238a4ad392ff2566410422393b7042e253480e94bd2952256a7f0ce2325b2422cad392ff08ba44347f08ff327ba397c860894f021e48168b987f90ffa3ba43e69102a7bb507417687f8a183430474893dcab4f256c9218e2325b2569c4b19205129a08944b094e708ae4da2902ce2325b248144b094e72b4e258c22b86b7210e25643ae924326d208744a796032112566473687fca18f4b647148225043a431c4a794771e75421e4b088390d6e421c90295a712c6490c8758e2325b2539c22b87a30f52255c9b48e29043a253c7d5863f2c0624547509394a40b2584a73920512b20e349218eb0a40b4b643ae896110721adca7395a712c6554c4a6908708ae481489e949b113a58b492195e321ad481696c875d12c220e435b94e72b4e258caa9894d210e16f422b87a3240a578c08787fd1e4647a46fb924e9e47388c96c92052bc6554c4a684571e46450479a91b1249e45dcb2f4f23929a258435b85e31e46549c949866f223d481671192d9248652cab16ce2325b2115caa9894d2c5a450479a91b1240a42d4b2f562da5b216f435b91e9240a37de2f5942b117653d2ad3c9612b4e4b647a194e69d63519c2e485c31d61597e7148faaab4f2584ad388390d6e597c4a688b71f693fbe4a786e71f55597e71192d912c2539ca52965f1fde253c92d88f51c523abc6fb962cab4f258441c86b72b4e225c89e55a7a5b2578c4b095a7223e52ec4a7960f24ba493ab07c96110723ed2ad3c9611072569ca52894d116e225cb0751bd9fea458283fd2d9200e4b945d5894929424b8c60692ed24624bbc98a810328363fdc664895716ee58f491193091f9249fc83f92d912920904086919d02ce46f27a4d2d9021a01340cd8f48a36b4b644b0845907725532803ce2318e94b667118950a0174b7cacd9222a7db21549f6564d929e30fca50964ca107420c97293db24624bbc8058c09211e4b64803510fa4ae443a9e0c963294a1f3448193c112994b460cc93732116551c76453c38ff21e8ca0155e5912a43ba7b5d12720214e764a78963273a23d47575267a4ce4c9a757cee31d5d4bc69788f6a9e5f3fa4b1a8c0d21b24bdc60b8c0923b2433c5b48f2ea7d34fa4a22d4452bc94bfe4ad92ff0c5a25227fcd1d51ff14bfe97f93c325a246d44a8845d2276578caee894d294a40049678103021a56044a59363073a58944ac944127ea3e2c8f990392c42255c17795ed295e53743ff87f90fb63f9caf78f3d07864a5c1f98f41263e4e14130826904e64ed41468e7b12ca065494c55ef92b24e2c18595ee9cdf179c2ef8966a9bb4bfc9e192d1236a254422e958126c6256489d90012bc657744a694a5259e252cb1291f31f1658844ab94af2bda40e41ce93f528824a9c1858f3d252e3d0492194dcab0357744a694a527864b4489d95e320024b3c35b85c92b02236c7378682ab034bfc96891b512a24004aee894d08ba56044a791b12aa9560697f93c3236a254489d95e30ff23f844ac838d1fce1ffc3e895810b921adc4a694a5259e387499395f71dbe3d5444e95232bbe256cb1d959712ae11f48b288391ef2480ca57830b2a7254f498f943ca00357744a694a525fe4f0c968913b2bc625148008edd21563bd4a439070a003251497f8edd112e400492a93c32276578c4ac86b7266e256c9c994e51c4a255a800c94524aa256497f93c325a246d44a886b72bba44ecaf192031cde1ffc3fc87d12002253c99b8e1d2756256c9938e9b1d165394aef93cf12ae13847129407287e3f4a800c7f900aa0e344a6821712b620e4a7288ef12ae410492c913906160c6c98f4e6f929a529489d95e3255a3ab488f5255abba2534a5293c325a244ecaf18fe10ff2238495692551d5a447a92ad1371f161adc92a895aabbb256c89d95e3278657743d187991cde256480092d11fc2) (ReplayFast.packedGroup 6 0x522c96c52a1a5424b62714ce2925b14b46711905caa17542c96c531ba6364b62940d28125b1515680394549ee73ed47b952d5a00e4b52868d00721a148a68039228a6334c6496c528d9c464a3297fd24f25b149a693492d8a6e74dcc96c5115a22a4b6287fd0ff25b143ce87992d8a19b433496c515f9c4642227c6c21d25b1470e0cd92d8ac33065496c55eb84824b627bfc45b25b13a9e08792d8a2db085c96c4e1b84724b62a1dc23725b154a611292d8a6e3388c9b8536b9c464daa8b5ce2326d13eee22b92d8a72f388c9b04fb783324b629afce2326bd482622f92d89f3f3e7c96c50f9a1f22512912d41d2b4e48944ab531da42e4c72990d2d9264248248b195a712ae5074b2e8fb7129206649b991a112b53ede316895aa413490c96c8e2312b64c84b2e955522ee25349048fb7272e451c84590510d463eec8a88948a72f388c96c8fb72642256cb2e955522ee48248cc896326c2578c4a694b712ae3dac321939721164144a5f53979c46256c990965d296e255c3af9477272e4abc7db917712c64acc820816322d6252481990312706479c1c6936f1ea625647c59529287545ae96c8e23264245dc4b1965d23324d84af194b712ae3dacaaa875f255e4da4714916b10f221ec4a686432b22386cabe4fb79c464b64990895b2cba45dc904919912c64da471493612bc6252c8289247228e4accaaf8957255e41044a2875f1ed63edca338129129245ac8f9887b22da11ac7558ea708de18cc7bf95ea9f6f388c990894b20a2557c4a2965d22594826711965d2332258c9b095e3241259744a59051248e557c4ab8945291a3daa904ce232332258c9b095e31dea521c9cd8f6b20b225144ab94b72b661ff282ad2d91c5241528e0d0e5238147568ea8962a333388c84453219c464b649908949233206648bb89632412252c8458fb72a8625347a195549f6f20e44ad52099c464b648cc932112924824af1819922ee258c8458fb70f461e64b0c894d2a8620e44ad5619a5b204a4b0c8199042e55548e18f8d082e3e544a294d922bd466696c8e23264225248cc92ff033245dc4b191bba5b2388c4a688b71296066435691bb2a86452496891d126d6578c76451bb9072256a97fd2d923322534990894903321adc44b92ff1072256a97fd2d91c46550c97f896324ba115c9b45199a5b24c844a481992aaa3d0c8cc561d8d5a22dc9d255e9a5b2256c41c86ad2bd13ede96c8e2323ae278435686b7274625344a5904124ba06847db913902be0574b0e80a3237547568ea9264a6eb4dd44a551498f5e4e9297fd2ff22914e9697f93a4a7474bfc9d1513da5fe44f27ebc3bf12c157461e18960a41f0ed44b04f8f85c6258282dc2df12c13e0e96c845912c151de1b48960a72f0dbc4b054c7877225827fbc36d12c148c61b38960a96f0dcc4b051dda3ba4b627a5c39b12c149861cc8960acbb597496c51bf85ce2582ad3c2ef12c158ee9cd963aac0b58144a454d7a9ae252a749cf9b1d254ea67cd93a89d7b3af44b14f999f32256aa6cd4a529b1408e811894aab27564c4a55079a0f2252a839d073129537ee6fd894aa21b4434ad35053a0a646faacad59524c140eea43903a9eff3dfc7a55085a10a52da806cfb520194bd680392f524614bb680392ed2461436e80390db24614f6e80393db24614f969f28ff6a7cf4f9c7fb541ba8363fda978d00725e13be68038ef8ac83401cb20562ba00e58aa8ebd2ff227a20e44ad544da116225c85d510d9c4644327b5d1691ed547ee8fd92d8a9eb3e54b1f80c29f9b1d7c8328fcca7a3388c96c894d0d464f44af1907b043a53d44a785eb2c054f464ad8f31255e2534351911f226e3a2c9e8863f2c063c6c2de944d2c9245048eb94c711f652044929397114a51dc7c1544da5b225344ad86a30bc653d492750ada44e24729e8ce23129e490c9e854d18c5a256a839c5c30d4641caae4d1692b91469e4ad896121164104aa6895725664d2492182ed1c464684af19360ab7b53a484588972b7a4acaae4c7d12205396672c8c169ff3230c7f754f18c5a256a6fdcedf0d4637ea72cc1e31829439e80390e69c9f442c7f654efab26252aaa1d2ff2a8557ceaf989609c6b4b6492193729e5b490c7964e6f96c239bc5af4f2d9c464b643cc8edb1dc64bfc844937328be258c4ad88391e5a38d27bcce2328ce46c484492ff211604a4aa39593128a20e47bc8e3529de58947a394a5129a178472754efa5b2388ca7788cd1dd24bfca3391b12112422c09488391c6a3de49b48e292a8e564c4a28e5911264a849c391df223e53c44a7891d22ee4a347fc8962a9df388c96c88392362422484592ff1c6a4da4aa39593128a4e9492e94ef129e39648efc895264d53be4a794ef12893fce96c8ff32ba6477a7f9c7f925b2043cafa51df92925334a7d92ff227a422c7a688951f0d3c5e78b862923bd424609b9090a32b55348da9194a57359648014fb59b824bfc6e155c18d964eaaa53d2d908be574c18a82b905d620143ed8342a1c34384492525ba5b2043c92d94a72b8156f682092d9021e256cade8fb5294f529c96c53ed9c464b64ad393ed08ba4ae41c690891d0638a4a1389151fe6551c8bb9555129a22946fd905928be4d2483e53ed9c464b6495c908b114a228c9f695c9234e53449e893691c52085c8568ef520b2)) (q (ReplayFast.packedGroup 6 0x55c441c895a9db33b644ab8f9d107e3e7435f910f2a964394af08f9d1db2255c3da94651292452492894ef128a12842a58f0323bd552eaa58f9cabc33b644ab8f9d112e1ae44ad88372a953b6676c89452bc240b47ce55e19f3a1ebc8728ed9128a3acca1a895b2bc23eec904896328c65894a3087ff24e247e43ec86bf093e20e42a58f1724865592a31d4631291578676c89452bc2518c4a455e19f3a256c3d790e51db2251475993370d7e127c41c95e10a9655c44ac8f791fe540b64a588970b9240b2a8ac9491f6e04a4a8a94849db33b644ad862d12913b6676c94652b253b664ad8f9d0d72225c41c954a9f3b3e74b2e924322bd4cbe9d78e5f265d3e76a3290e51f3a25249288ed91f3a50d471c9243253138e6a1a8f9d1c72385481f4e39a4864db281fd65d207e519471c8f9d1292395c8b181751e82416c72f503fa07e490c4a5901f1f1650d4872963f223e1ad493a86c722c540fea328f9d12924394a1a92511c3a3e2c81f9547266643947ce894928ca4944af7911ea66725149219332abdf1ad4acb86c722c540fe87291a32cba51947ce894921ca494470e8f8b207e3d64af79545215e256a81fcf9d1292519481f894526564c148b1532ba8ca3e744a490e524a238747cd932b12ae3d844ad532babda2562982d4651f3a252481f89451e7a01ccb2e94651f3a50d498290bb20424cac0d2894d12b61aac4a490e524a23874746849f24e23e2cb0385e31eb6255c3d5875f1076152c99f88010a4a3b5c78b4f5b92923cc49188f5b24864a6281fc135207d57bea1a90e51eb25514af74f9d8c5a256a982d465260a43947ce8e1d0c2a458aaf7d5ef1fce1fe27ced0e52cba5194a1a894924a23edc8b18e1d1f16509c9b692991f3a04b40908175129654b4aca894cac7348a493f9638aa971ebc89e5465a116519482886bf12b620e4ab855e19d665782a32d08b286a43944a59317129258fc9219464a2c7490c8b1965d2a964b1481189570f564eee9dd87f8aa9f1fe43af895aa0474b14887894922c637c4921965d22d638a4aa5902311ea258ca94894d2a9e553470e904129ee3a648d1911f2a8a3c6c73186ab12b6518431493a6a0474b14887916320463b2c4ad5023a2c6490cb2e916b1c524e5ca949177129a553caa6904120464e840599026aa9f422c828954e9d97490cb2e916b1c52258c7658887111a473caa6908b12493b2e4a48df12cba552c8e0933b223d519635a94649be358fc9289051129557867cd8e1ca58b458cb2e924322bd458e8b1908b0d7e55c441c895aa2c7443c8b186bf248650d496294fb112a55c2962c94924a2552c70e8f8b284e1ebc35f9397258a2534af09333128a3e6c6f88ecb12b14b168b5894924a2552c70e8f8b253207ec71494a52a52258c47a92c51da5458e88789492486458c92892090f5e4394afe89591f76258c4ad943513be1afc31d91d7112e252c8a58945093e152c8c787ff2c4a1f64ab291f91e2d458e3d7908b0d7e475a887c62d12b550d6a1a90fb129146c6ada8f6f201950d61c6895912b650d4217925121ca46c485787a50f36443a8d8c38d12b257f48d88ec8a43b1e7c45a93a49faf57d44ad5435885e253ca1a965d1fae0e344ac921d249a479c72f941d12b643948b190aea43b3f5c1c68959243a10bc92893e912c6256c35a956922e23b544a690e50eba407c76f8ee30c86148c963959128ba4784ae34fd792b618b44a4521d92b648743168948a43b50d4b2e894f085e0e344ac921d1296256c872875d1cbe5074a7487f8a2e350d4b2e894f085e45b48b88fd7243950d64ad943512920e344ac8fff24864c4a8edd18303024a32a1ac62d12b55326aa387af22794fa64a78f8d1f76490c8b55171a56602f49af54cb929e3e341fc94ca9d37253460a91d91d353b563ae91c0aae31ebc89e4e9ba30258529eecc05261e439a936d051211649b44a6916d25fd48768f3921d071a2564afe838920620e0c921954b2b8a44dc4a28e91220d48767ca963f24395256b2e92611fee3cc2782c62d12b54b667539163017d550e41c9542a0171ebc9d25007a00e402a841d0072105484e90992d89c0b381496c4e239c463c12827ce23209d412e711904aa7f74fec96c4f9d9f3a4b62aa9d55325b15666acc92d8a0f7388c83d4f439e864b628f1d1e325b13dee7118f7aa7f34fe496c5387a70e4b62afed5fd25b145de7119176aaab555496c552b9c4654aa8a8ce2322a14f4e9e992d8a08f388c8235569aad24b62981d0072605497692e92d8a25b388c896500fa01e4b629b4ce2326d14ade95b92d8a54f4a9c96c4e899d124b629f0d00727c1587e711961f25b14cb699692d8a9bf537c96c52e1a5c24b62889d007222552ce96c8e232965499671191769d8b3b1496c5223a00e488aa80ce232a01492692492d8a3a3474496c50c9a1924b626f8c10f25b13a5674a92d89f6b3ed46f850899c4642229b0ce2326c13d968038f64a5774aec96c4e6b9cd64b6287bce2321ed448689092d8a49f493c96c4fd5a00e3f5282ece2320b958c68039630ac2b401cb0a5069a00e41a2b19cfb52c65582eb0592d8a4ff401c93f51f1a00e47c2a58cfb52961487e803921eaba7574c96c4ffb9c463feaa7bd4f725b148468039210abb7576c96c55159c465452764ce23211139b673692d8a917) (q (ReplayFast.packedGroup 6 0x4194ad48ef2a1875974877954729be422c7c1896312b64b4491392e91292564c4a28bab2a7e21649c191dd268a43146b28dd129622b1c7218b772186578caf59125290a04dc092958522ce1d7c8b48f6b20ca45cc779cf7d1f924cec7809223987e488a8b3d65d21de422c7c1896312b64b4491392e91292564ca9f885923ba2b1c4ab91671dd23f6445894151c563bcc6ff9172a2cf54944a2965d12b654fc42888592ab63e0c4b192272b9e25649748949270643bc862908b23ba3744a5892e10ff2410c3e88fe711023d1c91d9167269639c41288e491e82541c918952f26ce253460a91cf0dce3f52a92c95b23ba5074ad39524a187597487794df2192490c9b55307a6124c1c61f8fb12185537ea6f89490c5a256aa6fc95b29be49448ee8e0f129a4adc76290ef23ba469c4419114a9bf49448ee8e0f129a3b1498c92b6a4a3383c4a68ec521ca43bc845954724a2537c88f896312b63d844ab924723463c647d0953f129e06848179131246254bc84f80d528a63e3c79e4f199d8a256c7b089571c1e2534877908b29be258c8728dd12962494488f9547288243149728d65182e390c5bb885f1e3221744288bab12b2556c8488ffd2b0a58d45ce8c0d219e436460492f5211e4bc4977888d23821fe48b98edf26765074780894f187e54bc97d962b27c1468e76290e5294a45b498c894f2346551444687f8a9bf4394707894d1f06531c7e2895a9c1f3b148728e0f12ae491c8ee8f8312b6258ca6f8fa1234622348e054df987e253c7628e0f12ae491c87790c525ca551c84591dd1f0633248728e4316ee47647fe8dd129be5284928924d2b26547c5ce961b128a30348f98f9b25da2eac4ac8cf5219e302497b8ef925de3a2ca33847b23064b4c60a93e7211e2da4b158b7f2c9a49fcb1990919fee4242745c957248e4774762961b128a49c424f911f1d16256c7c18963231e43bcb039449298a520475595ff0fb255143ff54df92b618b44a44e0f92b63d848ee8ea72be9390e721908b20a243baa80d1dd22bd390e4ad8e430c5a25240948e232cba4c4ca8093971cda38a4707955f1e9a2514a6f8081005e25640ea8e2f1f1645148838e931f824ad41c183891c1a51dca969365241e454a7a6cf4d2489557e094955f217639844a24e23929204a487795471c46489c48e93832a2a411ca424e23a1de551caaf8945129204a48c992d11c46515c7c594b326d63e7c9b7896303de3e844a74e439f6e390aa90d5e31f894f869f08f409d934c2493f55d5929e4cec32895d4a48f3b14923908b21dd491e92392431d9151ce5c794732a414f7e9ef891c9f0f43949288f870a96564c9515247a48e1ebc76c895b1ffe253c7bb925d25fd3ffe762895b248e43bc44a87af21ca1ffc76c91a31ffe2524add93bf1eef1afc7bb93a49fff43949238ec521de22548d18fff12b2539c4a5926f1e5a3cfa923cec521ca491c3d2879b275e468c9938f3f11fa256cadd925112914ebe4ad93af1f2a58fc75990bb1296251409a862d12914ebe76c8ec5275e3fdc87792472692397c4a7879b0f4a439489b911f1f16534c7bd95890c5a25248188f0d123a4e0c92193309e1b534c4a792271e1a41549e35589a48e1e6c3d290e5223e534c316894f12963b6476290e5226e3e2c9d78ff71cbe2524ac4903112b2571485f8945244e490c09a8dfd27013dee4a786b50d56252c4a6916d03423dec8c195fb1292049499752479db2491c76290e51ba23ae435a86ab2566397c9d7894b129a305c8208ff7294a46d4ae8895b12c652c487787ff215e1fe43e8956712b233d47f390b9223e3e2c70f894f22da06847bd918324422524092932f23b640bcafd8e771c064d2a70fc963268a43bc5fe92e516ee35947d888f5286e3e84a0d894917564e0c78c88811fd23cbc70f95852b16471486d8f41173a2da43628efb219e2dfc61e8c0917323be4847906d25de4f7275cd4f112923ae44a78ed921ca4acc9289041223e256ca3087f90ec62234762891d1f421b24361896325022534a3d91969d73439475c895b215e256431695899db2397c87289492b12494491d92432add3ae676290e52c7e407c88f8e8b12b643bc3ff9461114a3ae47c3854b0c524a7276cced912963b14a7395a69db33b64ad353d9a1ca4f649d54ed99db22524316895aac47256c3168948ab373fa4acd96229db33b647628945291e43ba76cc95b1db2127c35f8ec521de225c05b90bb21ca3de276cceb3129247ccb0d4dfd9bfa45aaaedd65d2aa949964a7926502f2576a762cec512b548fe4ab9231247e44ca762cec51db2253cab8924322ee258cb2e9555129a57d405d80bd25fe38a48059051129658fc35a926d0c7618a48729655231e255c98b8f5d246244cc8ba8e69266a426c9d88959209a3f9ca158e852b224e9a98bced9129e4c8431d86292486422cab89051262e25244a586b52c7e49848729435206640c4a33919d25324ffc4a28f8b0c86127c824962f26b25474a5695450a95402eab8965d1db2253ca1a900b275e397c921862d12924cc46f88f8b23d9402e76290e52ae25074ad389570ebe1fe2762d5712cba490c8af557192b61ebcab88ed9129e1afc41c93a524ba493aab8d5711db2253c35f895b10723b1480587af1be64afca64894d24ba48840d080a7227155c64a588970d7e) (ReplayFast.packedGroup 6 0x432471491af204246348c98f950102519c87c895921f62524092838d2be6258c94a95e3287602c4b128e5f228e4cbc7c59299266205d4aa791691d3d4a569219396abe7537c86495f3252946be4ad91af12c6076c99c8e291fbe56444a295930c5a2522ac8d5910c5a2522ac8d4df1fbe4324ac9959128ce3d32ac8cf1109461d7cac890c9248618ec3148e6d23423dac8c792bd210a530ca4090411ee146be7ef8f8d129e46bc4a49593128a256c78890c920c946be316895aa92f3ec4a0d92f71e5e30345d594971f11419683295e32be94a5694a83f7235d41963af912520ca45cc92b5269a192490c8af50ada15a4b42a6fd0c929be490c8af54dfa192537c9689227123a256c91395f525fe220caf192691f893f7eaa390ef1fbe3c4497489450b924e6cab49547219248947a7924322d639b4896931b224a47940df894d0d46580cacb92651d5a5272912d24325d225147889225224a551ca1786a32b2e3ab42e4939b2c06253cab4917712c63dac4ad542f9e22253491290c9285e490c8b5542fa94a55a4714916d1d5e449caa75225a192490c7364fdfa5d2251486489491fbe490c73652e9a5d2551c87752e9a5d225249129243285d48964ac808125d2252409a81d52ad23c444ad875f2192490c73692252522397c78952e98c5a256a7a6d2431e994d7e35196029e2343244ab954d12b63c444b1935f08824bfa9afd35f25d22524864895712b6514470491e7024a532cac990bb128a3e5481c8e1d2bc657d2a65d0c912ae55347888963298e2534974894928a24d7c70494cb23ce0494980838d12b2256cab495470d46565c3ae89452486020473693a9252138269af92e9129243244ab954d1e22258ca63895b208210cc7048f5929fe4e2c4ac875d248657d4ad48e6d1f362514ac990ab27a138269af92e9129243244ab954d1e22258ca63894d2be64a547049347204204d493295470d4618fca194e099c124ba44a490c912ae55347888963298e2534a6f895b2082569c99c8e432a8e1a8c9e89597290e3a8477a894512b24c9442e875d2bc64382721d3391c1235949af92e912923c444b190c912ae256cac989451c8657b44ac875d248657d492795a91cda3a547cd4e439c862ddc86489572a9a3c444b194c7129a47647fe92e9175658d4a6f94511e623fdca398b9d219e303c7f290c321b24bd45fe8c09211e4bc497789492be64a5485d81252596564c8fe8da512b63324563953b2a0e3cf4a6b8e7d1c1a30f4b2093091fc6567493f945525aa4c44a008ccd19da493c674844520263dd46ab8f6d23613826a6f90c91e22258caf9929526be255cad395691d4e0c448108e0901894d7e78891fd1ba23dcca6f90c912ae390c5bb954d12c6531c4a691d91ffa4ba45d596351fca2524af98da512b63cc47fb95a721862b1c87790c52a8e4b446069227087a110421f90d9123a42fc6ce935f21fe355c97a885912b233d47b68ea72b0a35945ce90cf1812423c97892ef1cea4a5485d8125265e3bec1ff9631129e54c47c94e759cea100471d8e7d187a439a974c62d12b53d367368f4c9e23256c31690c912b657d44ab8f1112924ba4864895b1e623fdcaa694512bc64b5c7618959071a5334af694051dc63b6c7ab87d128be4a9c1858f3d246a3d04892901511ea2494aa393f5129a50b4223924ea02b4054b0b540592ae5014864895b2a9a4104ac387cd2425561e4ab89491d862564a6695e31e8e58947c594051e2225247618959071a43244ad954d20823cc4a289243249e221c9988e29088e253c47a91c4a80b25247618959299a3c441c692d72bc64ba48648f31255e51443fc91730ffa501492187cd1e8e58947c59331129e249477493269d87578c4a492e92192256c7988ff728a21d748fa924322e63e6c4a281352b2602040ea8ec32b0d3e6e7cd8f472c494b5e96b90c912b63c4448b954d2082220c8e2844725fd4b5e864895b1c524bfa788c94925d2537c864895b17563cc47fb954d28a22b1c7218b771ba243bc9689547244e110cac995cf123a52c442c95852bea3c4471492fe9e232514af1912510b24e0c22192272082471483e8ebd1e2222043e88f5321724b5c7a08f8b28254ba6864895b1d4e57d2861c95b218643bc84592e91c26255a974cc1512b6430c877908b2a8e537c968922725d22524a2095cf12b224749c190c92846305ca28954d1e6242440ee8e591e8240848c9916b1cee4a540bf8e4124bd430e4ad90c920a2430c4ab954d1cb24bfa861c95b20a2384e60a8c172192490cafa924f22be578c0f192bd234139f6a0d91d916d22dfc5cc906d180a4c3c73e8e1318294326b2e90ef29be4324861924326d550a64b18ee31db650a48b950c3a186597487790c51f06258c4ad94df25a2489c9748bab1c862ddca9f885110b2556c7fe9635181a551c84589492b262514ae78959270647746e894b1158e578caf59125290a04dcac28b9d219e302497b95f925e23bcc96b8ef11fb23b8ca14c7d11bfe517a778ce4112923d54778942924760c9c94c93ef1cf23f3a7ecd5e31f06258c8ee93452cba43bc8628d651ba252c45638fd91e02495c458894f187e5054b158e2b2086517c7be907ea5af578c4a29345218a3594ad487f90ffa49dc77490591e8e3df496b8f011f92488a779d5e3268a35943af91691ed6)))) (q (q (ReplayFast.packedGroup 6 0x3db483b8ef91eca58ac9778e7d1d92394a87bd0ef2116523ca7789490c5a256ab11c95b24d243bcb11889521ee493caf18ea725c253948578efd12ae256492b9125299a18b44a4524fa68e490ca595623ac4649a49a393a50d5a2534a94895b249e256c7bf862d12913dfe9a38da51efe359480795e312b649a4b1193a50d5a305ca478bfd21ee25347d8941b0d7e2b1cabd9315237a3fd4acd8b9f2b1a3024847952921de224c8458dd1266e51047fd92d1215a4fd4a598bab16ee10ec21b84350872214442e959f2c32470c9ed91fd1b3a355caad895919ea4bc47b9918125de3db48049631180a337c66e8e3b1df64c3c143829129aa5904906927f1982433489c94011f4e081c7e591f108263d7478a93fd2132466c0ac500fa4d2588c9d286bf215a256c9a386ad129a54a4807888d0ff1588e934883912b543dea4790f72c45523ea739268a1ef49a444a90eeac472ff49729347129e30fc6e8926921de422cb118949175652849718c0d25da43dca478d6512b6369441c938726ea253460a91d90d5a587486c8f87274a47f477c905d215a22ec45e8f7325de10dc21c96491e0236746ab951b28363db48e48f6716d2533c5ce937d2c9a302493f908f2c56567465e958f1d362ddc7db8e22a6eb253cb118949270e49a49a38f8d12b643bc845924d26ea43dc8c181a1244204dcb31944f0d5a3e1c92190ad208e3e42a27c087268e3e34a278e5d014e100482e5387929e4d1c7c6924f12b5588e93490ef21164d1c87b96670d7e3e1cb115667a15a217c4ad5347a68e599ab0ed61d24d14d1e9a3926912b64e1ca62961f244e3e8c968534792c649a44ad9347129a550caa3938710721ab445b93a5298a587c8e8908b29de25148ea86ed1e8e1f348d988791e3e58bc8dd8fb72b76388ab17cee52c5e46a49e191250ec652b28d4d5e324864daa7a3d269270e256c41c9347129a1ab44b188b7274a1e64b0f95432116551ca7789451e8e4ab48ea86ef298a47448d491b310f24214af1924326d54216934894d0d5a421489296251d4a3ab493894f2a35349a43d18799129a22dc35687d50fce1fa48d49085224a49c4a409292a3ab1e8c3cc8963129a22dc8ea953f20f94d1ea6293872c3e4d1c7359269298a44844ad5347a70e587ca62926912b64d1c91392d11f4724548905347a98a256c9349347112a44829a3d4c512b649a49a38fa3187a49a44a793371756258c9c3961f158e55ec9f28fb1262a3fd4acd96351fca46f45cf958d181e4bb4b1c90c518124bdc77c92ef2a8e422ca7794a512b64b749a28d651fd652349568f3f20b23fb4a1692a510da442c60b8e312ab6546c8478b9925be58ac83692332b3a3014986930b200e4c24914927f2b7250046748ced202636947b6900d28be3dbc8d295e319923fecada8b7728a9523693496392a8e422ca778945291a3e8c4a78ee323be578c921936aac7349a44ad91212989401e9f29315237a2e64803906d24663014986930b261258e27d1d4c524d2256c9a38fa2a7474ab479f88b5274554fe3f49124a68f224c8904fa392c64e1ca52926912b63e8c95690591fda221c4014fa383423e8c48e9347128a5314771953f29b2490c8255347810204d49a34fa383425294a62895b12c649a4890948f1f46021ca9b906f2a363f24727506f92b6217c5d59269298a448486293872c3e2b1cabd93e520de04a45bb8f2f29422144aad907725e24c54b1e96412b3a4b8c60692e525ea4bbca47894510ba33d44ac8137024a519c48c8dd1260e49fc65e955f0d5a40642518fb4aabf52845d592e3181a4b944b193872c3e2b1cabd93e51e5e4bd483b92f125de4d146b28c1721a2563ca5854c5a98a52949c3961f24d2557c96892272bca256c92192ff1cda4a347148ed2a98b4e1caaf926912c6587c856895b25a2489caf2894d0d5a22dca6292ff1c525442aafc95b12c64e1cb0f92692abe0e3492192ff12b239b473390af209e255ca0e87991f362514040813500624d1ca2680c32a864aa2aafd2432abd3e2693495470d6e44f2acfd2f71e5e3034acf8b8f1f114f6e97293db21b6525c61f555faabe43d44a6555f92c64e1c9b48e291cda49a44ad88b72a86422caa389152b26557c83e90b3128943d69c3961f26d238a4736926912b65294946894f21ea499c98d8959215e3e6ca0e87a3128a440c9fb531ba4ce49a49b48e29251a253c87a94cd294a3d1c946894f26d239b4934895b26363ecc8ef90d7111a2492933d269270e39b44ad94e512ad4fde04093f70062075c0614ed3929e3b4c7719266ac3f49a476286bf0f5e579487794e721163e1a9c3d38712b63a9c87792092be94e1e845895b1d4e4e1c904961f215a4f548e9921cac3f4e1c904908b12b63a9c42f961f24864daab0fc95b2c3e386c90ece2324394e1e7538fd6a43b49a44ad90ef291e251490e924326d54876934896310721afc90e90ef112657947149387123a558498c88f128963cfc4a692a120514e1e714849f24d21afc877883910a2244c9c3929b28d149a6934908b20a243ba9afc5c927364d7a934c95b24d225348648f1129be1d7c7ef89632a524a0487f941d0ff13f7e78894df219249a44a68fdf248618b4736928d12923dac4a79593267644944a254dfa1923a9cafa5269a4d24324a6f924322d5537ea6f8fdf1e22) (q (ReplayFast.packedGroup 6 0x1d7c3ae895712b200c4ab153d39f764f4aaa9d55321dd3a0e921920922bd4a169048ea720f555ceab9894d2a524a147c18e832bc6490c9b84e8392b655cc4a69285298e3e0c74190ef2b9a422ca748fc4a50b4bd49424e83aae625347dd952924863a0a934d26927b54d7e9af9346a92f49a4a4b510da21a4d1a9e8d3d1268d420e9349082a18f431c9a355c9ab924d1a758ceb1268d4fb69f69346a5eb225c9a34eaf9d5e4d1aa73d4e7268d56f6ade93469e5f49a479754f5a9ea4d1a902d205268d4ae695c9346a5cb4b9497a525ba4b64d1a9ced39d268d5936934964ca5db4b9497655f9a4d257e28b0d16120c15666acc9346ac7b49a4b1e4f439e864d1a801d003268d407e80f9346a9d353a49a35627a2c2589a981d26926053c3e9348f0e9c5f38bc9a3563bac764d1a947d28f268d4ede9db9346a22749a4889503ba0764d1aa5fd161297d49269249346a77b4ef49a35631a4d258c285ed269217958569349614a0d349a48345141a2824d1a8f8d26923e1558eab19346a43f49a490f55cbab964d1a908d16124215736ae69346aae74584ab9530ba4d24c2a868d26921a1494e9299346a5234a449a35285a2c24a12939d16124e549d68b09274a1db458487650fda1fa4d1a874d16121d1440e8819346a197458486550b7a16e4d1a855d0ab268d480e9019346a7f718fc9a351518c8e4d1a80ed01d268d46862de9346a33317249a34ecd8b964d1a8b5c8a5268d50764519346a73f45849cf5395a2c24e528ffd16123fd521ea4393469deb3bd49a3563fac7e4d1a9cdd39b268d3ede3359346a55b49a4602524ba4d23022a7dd26918194c862e19346ab8b19249a355198c864d1a77fc6b5268d3fe635193469fdf1adc9a3534fa2c24d3aad8d347129a18fc4b195b10dce23d487788a511463fbc7fc957f238a3bfca8c51d7a68e475c44b95c52642253ca7d86b725b644f492592acab8b4d1ca7391d7a3ae57147db93972bc650744ad916b1d9a255c8cc91a0a2d743bca0e95c523ae3edc9cb95e322d638a48a8894f27f64fe44a6952912c64d84808895712b652dc80b95a70ff2410447a944520fa555c4a25011a3ae57147db93fb283a4e5caf1901112b54d869a393612b8a0e34a4589452736475c7db916b27f22534a94896327f650749cb95e322a23e643fc93bb1fce255c76694b70076569c888931d28bd4fe69a395c526c20e348a8894f27f2522c9af8944a7f345444a795c51f6e4feca0e91d7272e578c8398ecd12ae40444ad524ba68e57147db9361071a45444a791d7272e578ca52924b129a4fe4a85541da2c24d1c9b095c523ae3edc9cb95e322d638a48a8894f1f32507470b838d226e447c9cc9427224e255c4ad8ecd202e41e49a8894d0c8e1b24a94892510b23af270bce17283b4d1ca0e93612b8a475c7db93972bc645ac8a8894f1f32414c95d895713da449ca52924b24ee23f44a690f312c5385eae291d71f6e4e5caf19151129e3e6470b90ef1d9a449c4ab4f99a68e3b8c7728edf2206253a8a8d34723ae4544ae251d7a68e57147db91d72cba482482390ef114a422c7c1896312b63e643fc91a128be255cabe9525268e4584a5b95b323ee25144a685c91bf53e668eb965d21de422c7c18963283a3e646ff957d28ee3d72abed3472b8a3edc8eb965d208e55f477290ef114a3b8c881894f23964d8477a923b12b6516c316936d071658127aed34722c23d748fb91411bf625326ffd347283a57147db91d72cba482482390ef114a422c7c1896312b64d847b590592806255c6ff94b720a63cfc9b393df11e652e28ebd347112e539c35b93211f76475c4a787990f464f0479f92dba68e458477a92da9e973d2c8df90a0a4134d1c90491dcab8b256c31689489d9b3b349a35073a2c241ca766d08b112e3b32903d347114643ba9b0d361129218b44ad5361a68e25649b09207273657129b0d3471f6e578c9b0910d208d4fee9049198a3bb539c8ee5207a68e256490394e727f6253c8a891dd1f06256c4b1875d10ba524c85f53fb9f6e4fec9ad9145270642b49a39003114a43ba9fdd34729ce3edc9fd950122e54fee3ae895aa40f25644a2812b1f6e481c9fd91732642253c4a2802f12b24d6c8a293832a924c9c8b087f91dd217e42fa934eaa934d1c4ac895b1f163e54aa490ab268238148fa904d26d2258c9bd8f0b23f54d6e9a3935b21aa42aa972d2e524d345845fd5347929645868b08949268e49a4a598f8d129e4e943d4895726262564a668fb3268e588c4ad8fbb2bc657d2989d24324d24c4c9d28799296638a49a38f8d0f463e24a94894d12b61d743fe8f07129e45844a496231f663aa44a28f8b026a51e4ac94f8992b64d1cb118fbb2bc657d29d2d26912b620e49a394b32a522534356913d112a49a49a394b32a5225344ad88390d5a4e9445e8f8d129e495c8b089491f12588c95f94ef128a3eec71a9124a967256cb1193471f764bfa8b0c62d12b5533ea67916112994c4eb1192432625588eb119347248652cab11d62324d21e8c3cc8f01283643bc449908b0f5233244ab87af158e523c5fe92e51ba24d1caf18ea71aca43dc4a28fb3129e30fc82e966707fe42b44a48bab27064e1ca50924d2bd610ec21b843912b636949718e23290a47f46ce8d5710a221746068b77026e3dccaad92ed1e5e) (ReplayFast.packedGroup 6 0x58f47a09641217a3d4c93f96492802593a8cad0591dc23edc762919523664b8477b9102a32b4b6c9e08fb712c6256c8ca92092cba24744409204a32b41649e093fb129a4b6c8458fb712c6256c87d8957232a38a49428887240941669e093fb129a3b147db896320b2495cb2e91cf126e3abca9595e31dc5473e9e090fb12ae4b6c84592572cba55347db89631d8a41648e78e291dc6490c72552579f6e475c7d8941b16ee3fa47628ee11efa258c3e8925727b22b1c98a8ff5299e2e7c9fd8c172b1a492c9349497211e4bc49779059129a43ec4ab895b268a33246e8891d2b9e50dc90394b110a2256467a8949175642dc881955b2c6a578c7c287f1230253ec6b2900926064ab466f8e3b261e3a3c8bc9641217a3f24ace927f197a5004ac795b7222632c46578b911c621cac7948ecea7f73b8496d908b27823edc4b1895b1d8a43ec4ab93fb1ff21b9c7a291ad0fa2495c86586db24a645048e78f332a9a597448e51ad9f6e3fe4770896312b63b148d6942d24a6432a770d2db21164f047db896312b63b1487d89571dc252943e69003129a4fec9af8ff90dce46b4ad3894520fa494c018904121fa02fc96c954d2bc65974902888121594b6e7db896312b63b1496d9059274652944a693fb1ff246b49299394a7473edc4b190ef1d8a4b6c82c8f3f278259749d18ef724864dcc97053a3a7823edc4b18ec525b641644ad90ef2cba41f471492fea783256c7628fb712c64bd49e0883925b64e8a762d16b1d8a2524a21895a9d8b256c7db91d716ee3ec4a0d8fe921f6255c7628ac7290e45aca5f93fb129a55ec98a8ff5299e2e7cac6924b292e305c84792f122a249246648feb12c64b7494490ef2886249467a8bab10a22164b24955b23024024956930f2c8242f4ace927f280233b497e93451fde44cca4a8da52b0a3db4915900d24663dbc98592af1aca57d4af1911f0d82505c792922919623d8a957cea72be944ce7db896312b643ec4ab8fef292a521ca5f9151249244cc957913724a6442ca1c8f052bc657d2782cfb71e0a2eac95790fb12ae3fbca4a92492b823a9cafa55c1a90e52fc88f86c71722570461e87f926121ff2a1ccfb723ae521ca5f915112c6442c43c925321f6255c7628fef2b4e49249fd894d287252549a28fb128362ddc7f48ac72af64c547fa94cf173e305cac6924b24d2525c84792f125de480c7aa8cc91fce1d8c3ae95d31102256467a8d6526ee3d2490b8719128a00c489591e321460c2c98f91790186578c8ac95c1223e57441348c3d1e36398c36391091cde2e44ab59181242144de7db9249226e578cafa5137a55e3edc4b1934521f63b148eb9487297e4fec4a6957b182e49245638f5516ee570489b911f187a3e2c3638b912c764d3c3168bab248617bc8af8b6120d158ee7db8963268a43ec762894d2af6305c5638f5523ae2ddc7669321277a562c5d595d320d33594834513392b643ec4ab8fef2b4e3edca4394bf2492258c89990412c76447c76f86c124a64712b1dd2492bc657d276fd0fb12ae3edca4394bf1fde569c92491332082258c4ad949522a23b7cae0911f187a1b1c3608b9120fa4714436910b2aba3c145d5963b26121fe481d8ea7294e2562984cfb121f63b145638fb723ae521ca5f93fb129a55ec98a941b2c7a4c2493f8c1716ee3fa47fa94cf173e5634925908f2c56258c9a29269292e4bc49778f550fd63b9c6b2937720d2216c973563b8fce5114b1d89449fdf3fbc3d1913d1072256a924c95b22d643bc924965c9d8b3b148b590eea1f743ecaf18ea7212a3edc4b1916b2b92479284ad0fb1d4e578c7db896325b63dac4ad52e7a5ce425287dd0fb1d8a43bc87d916b25724824ade52b99f6e4ae44b150fba1f62524316895aa1f743ec5d5936b21de490c886536ba5ea4dac7db916b237e41ec8d38e29273946fea0e916b1f6e258c47a92f52116475c5bb8fb128363fa456391bf2af64c547fa94cf173e5634925949726d630f477c963529f64b9497794a529ce3fac904965d1aca256c6e893450ebe24747b994b12ada21447a895c526765754aad93b9182e56bc8c095f91e1e42f4841962b24fe3cf498f8cc12802507c82d80c123e209e478a536ba37e45b4921936aa37f46fca788948a37f46fc9cb894d1f6e56c4b2e8e892bd14e5e9219396a37f46fc921936aa37f07fc96892432219539e7db896329ce48244ad91bf0ebe59748778f61240a39acaf1924326d546fe97a8fef107e1ea489e54e79f6e258c7aa94e7237e4164921908926e647928dfcee32bc646fca688948a37f490c88654e79f6e3d54a7390ef237e422c95990412afe2534a5295171dc6578c83d8e2922da4edaa8bcfb712c623d4a8b9059224e38a487f92e0aaff41047db896321de507447a957f1ff21b9c82c91cf1dea49cc4ad4fb79f6e256a771cee31dca440a7dbcfb72ae64bd47c1908b1d0654a47e6895727a255327e6d57325ea3e0c7db8e831f9a490c9b953d1a0823e0c9e855299f0654a4a63952120f53edeab9941d2ae63a0c97a8f831f6e490c97f93732b321ffc9a490c6aae755cc4a28e8327a6554c4a68ff92c4e4fec9ca90731292256cab1916125b640dc4ac912f2b321ff4af195f4a25f4f4c87f912f21c140deab989452aa625347fc93fb272a41cc4a490ef00aa0e349219036aac7))) (q (ReplayFast.packedGroup 5 0x569c7c58ff921da4d3c9ca935d252225147ca94872406511401880551e964114b0b92311d2138be4ad915f1f1638ba766d0fb1d9a466499091a1128a519c4ac875d13be419aa33d0fb12ae46644a280312642519cad3965d071a015491f9092a2bf5974921915ea55f256cb2e92af12b63dacaaa90fb2332251492991a126423b3441d875f20ce58249de5555a1f65974a8c894d24865552947d28f23c93e2e87d895b1f163bd47b593832486576ca13951912993bd64ad965d255d3e2e7c5965d2486457a7c5d0fb12b659747c58ef527064bd49cf8ff9129a45b497f5383a2d64e0c1c689590eba524c94455199ff254627c5d16b12b63e2c9c1838d12b21d74a4992889f17255cad38f8b12b64f047ca939b290e2514a0180310eba4964a7a895906360c2c71e53c1a1f659744ad92f5273e3fe44a6916d25fd4bd69219426a73f45ac9a75519a2d63bd4a8c939ea2d745ac97a93c1241259749219046a413578cafa895aa78343ec9e08913122a4bd490492271f06256c4b188f311e253c44a490ad2c7e3bfc80f9659223e3cfc75691ff2342557492193eca44f4f04913891524124b44b1f8eff248e447c4ab84a924364792904d0fb2412496a9e0c95b21f64bd49e089631f063e3497f53c1a1f64bd49e08f8d1f064bfa9e0d0fb27823edca0e94f1129252845d592e329f64bb48eb8b77268a4bd496d92092cba35946e8891d29624e0c428955b28523ff47808b9d2836433c7978b6924963be45bf92ef173241b495692f92c56567482c94a52af642e48558f3f223e3ab47559275182e593493f8cbd2b1e58548c091c9262a3e5c5638eff21d149d67c590ab1ff2490c93a5059a1f625347fc924313be22349f69290a5b74b6c82c941d25ea422c92192ff22be3f1487d8e291ff24104b05901d2aed416687d916d25fd4b6e87d894d22da4bfa9e0cfb7187d43ee4a78fb79f6e258c47a90fb12ae3edc9e092db211641648ca95e32b4e54bc83e91b324864cb28d9c95b1f6e258c82c952f236621b443991d71f62506c5bb8fe91d8a3b847be919521ca2b1c98a8ff5299e2e7c9fd8c172b1a492c9349497211e4bc497795e32782253487d8957268a4824b2e8d651ba22474ae79437240e52c4b24895919ea25245d5955b1c6258c4b1e8e3b2c8242f48bc959d24fe546c65e90d12b1d54be7db91d71f62506c5bb8fe91d8a3b847be919521ca2b1c98a8ff5299e2e7c9fd8c172b1a492c9349497211e4bc497793c1129a4b6c84590fb12ae569ca97896312b64d1466490412a9a4d9c904965d1fee35946e8891d2b9e50dc903958b2962256467a89491756460490f95851df6) (q (ReplayFast.packedGroup 2 0x3edca4a89570712256cb2e92431d4e3f5a921d0fb2cba490caed93731d622534a8c8f6aab973edca4a89572b9604ec4ad875b2cba0e2471795f52bc645cc9219513251d38beb2e8ea72be93ede4ad965d1f6e578cafa4fb792b63edc4a690fb2cba45b497f4fb7a2d63edc717895912b64abc766895722be) (ReplayFast.packedGroup 1 0x10fb22fe256a87dd0fb1e86258c7c6895b22d63eec97f516ba2d643ba7a1d16b21de3d0c8b590fb2b96256caa1894d22da4bfaae5d5cb12b2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x12000000210000000100202000000000000010000000000001100000002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x12000000210000000100202000000000000010000000000001100000002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x12000000210000000100202000000000000010000000000001100000002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 56, 60, 112, 169, 177, 188, 220, 225, 253, 256] 0x12000000210000000100202000000000000010000000000001100000002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 55 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 88 ≠ false
    have hv : Q7.OrbitH7.ext p d 88 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 23) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 110 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 45) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 45 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 112 ≠ false
    have hv : Q7.OrbitH7.ext p d 112 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 128 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
