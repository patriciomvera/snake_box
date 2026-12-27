import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1e23bc768d1)) (.fork (leaf 0x1021e43b869) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x123816)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1422741081d)) (.fork (leaf 0x1a626c4b893) (leaf 0x14d86a))) (.fork (.fork (leaf 0xf21842c819) (leaf 0xfadee25c)) (leaf 0x1e234464851)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x102181) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xe65c5388)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x11c888)) (leaf 0x1c629c528a3)) (.fork (.fork (leaf 0xee19c31847) (leaf 0x134838)) (leaf 0x400708de1b836068060))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1f23dc6c8b9)) (.fork (leaf 0x1fa2043e85d) (leaf 0x130e5a4b2))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xdc5b124a)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e23a4688c9)) (.fork (leaf 0x1762744d81b) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x106605262)) (leaf 0x1f236464859)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x73)) (.fork (leaf 0x15222443885) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xa213424811) (leaf 0xf15db3b4)) (leaf 0x19a31442845))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xc6585308)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x11b62f26e)) (leaf 0x1f23a4648a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 120 [119, 118, 104] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(inc h 21 3 (by decide))⟩,(up h 104 [100, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(bitC h 63 0 0 (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 15 4 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 124 [123, 108, 92] (by decide))⟩,⟨(up h 62 [64, 46, 126] (by decide)),(prev h 36 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 12 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(inc h 24 5 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 68 [67, 66, 84] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 8] (by decide)),(prev h 18 5 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(prev h 6 3 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(inc h 30 5 (by decide))⟩,(up h 116 [124, 100, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x2f43e83e07b0e41a82d03a) (leaf 0x12c651278))) (.fork (.fork (leaf 0x10613f) (leaf 0xd7da834e)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x15229444885)) (.fork (leaf 0x12e24c43817) (leaf 0x150870))) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0xffdf825e)) (leaf 0x1be35c69897)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x18a23444885) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xec5d1254)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0xbfd7823a)) (leaf 0x15a2a452885)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x114e2226a)) (leaf 0x1ee39c718c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0xfe1bc2f83f) (leaf 0x13666527e))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0xe0dba24c)) (leaf 0x1722d454899))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0xb4d622c2)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1578fe))) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0x10a60d418)) (leaf 0x3bc3f86f8da1ac3384f05e)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1322240c809)) (.fork (leaf 0x15a2744888d) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x12d82a)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xcd593242)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0x10c175) (leaf 0x12163b272)) (leaf 0x1fa3b4668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(low h 61 [62, 57, 53, 45, 29, 125] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(prev h 11 3 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,⟨(up h 75 [73, 67, 11] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(inc h 22 6 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 66 [68, 70, 98] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 17 2 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(inc h 4 4 (by decide))⟩,(up h 82 [84, 86, 66] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 28 6 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(inc h 13 7 (by decide))⟩,(up h 92 [90, 84, 76] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(prev h 1 3 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(prev h 25 6 (by decide))⟩,(low h 111 [109, 107, 103, 127, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(inc h 8 3 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(bitC h 57 0 5 (by decide)),(inc h 32 3 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x103103) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0xfe1f43d83b) (leaf 0x12964b494))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xd55a3344)) (leaf 0x1de2bc5388f))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0xc21742884d)) (.fork (leaf 0x13a2644a885) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xfcdf225c)) (leaf 0x1ea3646a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x1fe3ec7787f)) (.fork (leaf 0x14622c42883) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1961342580b) (leaf 0xe8dca252)) (leaf 0x1fe3045f8bb))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xbcd722e2)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0xd219424829) (leaf 0x1358ba)) (leaf 0x1da394718c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x1f23645c879)) (.fork (leaf 0x1021fc3b86f) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x18a13422805) (leaf 0xde5b524c)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0xb255d2b8)) (.fork (leaf 0x1422744d81d) (leaf 0x1847012aa))) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x108609264)) (leaf 0x1fe3846f8d7)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x13623c4688b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xf45e1258)) (leaf 0x1ce32463847))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xc9d8c240)) (leaf 0x1ce2a453827)) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0x11e635468)) (leaf 0x1fa3c4768e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(bitC h 0 0 1 (by decide)),(up h 122 [124, 126, 114] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(prev h 34 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(prev h 10 5 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 21 7 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(up h 127 [125, 119, 63] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(inc h 16 2 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(prev h 3 5 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 114 [113, 118, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(up h 124 [108, 92, 60] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 13 2 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(prev h 0 5 (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 60 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(inc h 25 2 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 19 4 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 7 3 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(prev h 31 4 (by decide))⟩,(up h 118 [120, 114, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0x1fa2043e87b) (leaf 0x13d84a))) (.fork (.fork (leaf 0x18220420831) (leaf 0xd9dac356)) (leaf 0x1ea2e45a8b3))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1722d4548a5)) (.fork (leaf 0x1722644a819) (leaf 0x152874))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x103e00260)) (leaf 0x1c23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c815) (leaf 0x5b036)) (.fork (leaf 0x12e23c44887) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x12b826)) (leaf 0x1822fc5c841))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xc2d7e23c)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x117e2826c)) (leaf 0x1f23c4748e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x110a1f)) (.fork (leaf 0x1021fc3e841) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xd212423809) (leaf 0xe3dc024e)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xb7d68236)) (.fork (leaf 0x1be27c4d88f) (leaf 0x2b9))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x10ce12266)) (leaf 0x1c2364688a1)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3205c0a813)) (.fork (leaf 0x11e22c4380f) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xf85e93d0)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xd0d9a244)) (leaf 0x1131ab)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x124e42274)) (leaf 0x1fe3c4778af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 62 [61, 64, 126] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 32 [24, 64, 96] (by decide)),(prev h 11 7 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(cycle h [82, 84, 90, 92] (by decide))⟩,⟨(up h 76 [74, 92, 12] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 23 7 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 44] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 96 [95, 92, 32] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 5 3 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 29 5 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 14 6 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(inc h 2 2 (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 26 4 (by decide))⟩,(up h 112 [108, 104, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩,⟨(up h 71 [69, 67, 7] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 20 5 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(inc h 9 3 (by decide))⟩,(bitC h 20 1 3 (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(inc h 33 3 (by decide))⟩,(up h 119 [120, 127, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x400788ee1d034058070)) (.fork (leaf 0x1f22043c859) (leaf 0x128649490))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xd45a1340)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x1021fc2083f)) (.fork (leaf 0x1a62cc49883) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xfbdf025c)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1fe3ec7b8ef)) (.fork (leaf 0x12621c42883) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xe7dc8250)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0xbbd70238)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x110e1a268)) (leaf 0x1d639c71863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1f23d46c879)) (.fork (leaf 0x1021fc3d877) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xaa12422805) (leaf 0xdd5b324a)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0xb0559232)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x107607262)) (leaf 0x3e86f0dc1b63284d05a)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x670ae13c24045086)) (.fork (leaf 0x1922a444885) (leaf 0x153ea053e))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x12c828)) (leaf 0x3883906a0cc18a30842044))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0xc8589310)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x11d633270)) (leaf 0x1de3ac718ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩,⟨(up h 60 [64, 44, 124] (by decide)),(prev h 34 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(prev h 10 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(cycle h [31, 32, 63, 64] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 21 5 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 127 [125, 123, 119] (by decide))⟩,⟨(up h 65 [66, 67, 73] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 15 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(inc h 3 3 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 27 5 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(inc h 12 7 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(inc h 0 1 (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 24 7 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(prev h 46 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 98 [97, 102, 106, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(prev h 6 7 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(inc h 31 2 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1f23dc738d7)) (.fork (leaf 0x104a07) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1821041f831) (leaf 0xd8daa352)) (leaf 0x1762cc51893))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x1722a44c889)) (.fork (leaf 0x1ae25c43817) (leaf 0x151872))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x101dfc260)) (leaf 0x3d86f0d81ae3184b056)))) (.fork (.fork (.fork (.fork (leaf 0x1320640b815) (leaf 0x42004)) (.fork (leaf 0x3105209411021441004) (leaf 0x1458da))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xeddd4254)) (leaf 0x1101bf))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x11e80c)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x13683c)) (leaf 0x1f23c4748e7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x13866927e))) (.fork (.fork (leaf 0x28c3183305609c11c21006) (leaf 0xe1dbc24e)) (leaf 0x1f22e454899))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xb6d662ca)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0xd219431825) (leaf 0x1338b6)) (leaf 0x1c237c6c8a1)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x12223c0880f)) (.fork (leaf 0x19a2b446885) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xf75e73cc)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xcf597242)) (leaf 0x1762ac5188b)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x12363f272)) (leaf 0x1e23bc738cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(prev h 11 5 (by decide))⟩,(up h 89 [93, 81, 73] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(cycle h [68, 76, 84, 92] (by decide))⟩,⟨(up h 75 [67, 107, 11] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 23 3 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 76] (by decide)),(filled h 1 (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 17 5 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 35 [33, 39, 43, 51, 3, 99] (by decide)),(inc h 14 2 (by decide))⟩,(up h 92 [84, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(prev h 1 7 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 112 [111, 108, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 20 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 8 7 (by decide))⟩,(up h 85 [81, 93, 69] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(inc h 32 7 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a03404805) (leaf 0x1f23d4728d5)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x12a64d498))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0xd65a5348)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ca38c32863)) (.fork (leaf 0x13a25442815) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xfddf425e)) (leaf 0x1be3646b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x1fe3bc6f8bf)) (.fork (leaf 0x11a22442883) (leaf 0x146685286))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xeadce252)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x11d88a)) (leaf 0x15229451885)) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x113e2026a)) (leaf 0x3d0760e81ca31052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x1fe2043f86f) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xdfdb824c)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x1520a413825) (leaf 0x11a884)) (.fork (leaf 0x1422744a81d) (leaf 0x188709610))) (.fork (.fork (leaf 0x1c22043085d) (leaf 0x10960b414)) (leaf 0x1fe3846f89f)))) (.fork (.fork (.fork (.fork (leaf 0x10111b) (leaf 0x11221404805)) (.fork (leaf 0x3285509a11822c4100a) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xf55e3258)) (leaf 0x1b232463849))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xcbd90240)) (leaf 0x3a0580a914c29044028)) (.fork (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x11fe38270)) (leaf 0x1fa3c4768ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 18] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 34 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(prev h 10 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 22 2 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(up h 127 [119, 111, 95] (by decide))⟩,⟨(up h 66 [65, 68, 70] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 16 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 82 [81, 84, 66] (by decide))⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 28 4 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 63 [64, 55, 127] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 13 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 84] (by decide)),(pinD h 1 1 (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 61 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 112] (by decide)),(prev h 25 4 (by decide))⟩,(up h 111 [112, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 0 (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(low h 69 [70, 65, 77, 85, 101, 5] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 19 6 (by decide))⟩,(up h 100 [99, 108, 36] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 7 7 (by decide))⟩,(low h 84 [83, 82, 88, 68, 116, 20] (by decide))⟩,⟨⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 31 7 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x1021f43a86d) (leaf 0x12fe584ae))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0xdb5af24a)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x1f23d45c8b5)) (.fork (leaf 0x1762744d893) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x10215d) (leaf 0x105603262)) (leaf 0x1c236464899)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0xc3)) (.fork (leaf 0x18e23c43883) (leaf 0x15069928c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xf05d93b0)) (leaf 0x1aa32462885))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0xc458123c)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x1378be)) (leaf 0x1f23c4748c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x1fa3ec7687d)) (.fork (leaf 0x1021f43c841) (leaf 0x13be704de))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0xe55c3250)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0xb956b2d4)) (.fork (leaf 0x1c22844e891) (leaf 0x63e))) (.fork (.fork (leaf 0xd219c31827) (leaf 0x10de14266)) (leaf 0x400708dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x13225c0c817)) (.fork (leaf 0x340580a012223044010) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xf95eb3d4)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xd259d244)) (leaf 0x1da2b45582d)) (.fork (.fork (leaf 0x106a0b) (leaf 0x125e44486)) (leaf 0x3dc3f8778ea1cc3385706e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 36 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(inc h 12 3 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(cycle h [90, 92, 122, 124] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(inc h 24 3 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 18 3 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(inc h 5 6 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(up h 126 [125, 118, 62] (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(inc h 15 2 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(prev h 2 5 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(finish h)⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 26 6 (by decide))⟩,(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 20 7 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(inc h 9 6 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(prev h 33 5 (by decide))⟩,(low h 119 [117, 115, 127, 103, 87, 55] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1e23b4748d1)) (.fork (leaf 0x1f22043c875) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xd3da0246)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x820840c811) (leaf 0x1c628c31823)) (.fork (leaf 0x1a626c49883) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1b216424819) (leaf 0xfb5ef25c)) (leaf 0x1e238468851)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x106181) (leaf 0x1428d4))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0xe75c7250)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xbb56f238)) (leaf 0x1c62cc528a3)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x10fe18268)) (leaf 0x1ce39471863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x107109) (leaf 0x1f23d4748d9)) (.fork (leaf 0x1fa1f43a85d) (leaf 0x13165b4b4))) (.fork (.fork (leaf 0x9a12422805) (leaf 0xdcdb224a)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x119802)) (.fork (leaf 0x17626c4981b) (leaf 0x154878))) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x106e06262)) (leaf 0x1be36c6989b)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x7f07e)) (.fork (leaf 0x15224444885) (leaf 0x15369f53c))) (.fork (.fork (leaf 0xc214426811) (leaf 0xf1ddc3b6)) (leaf 0x1aa31442845))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0xc758730c)) (leaf 0x15e2a453827)) (.fork (.fork (leaf 0x1de1fc3782f) (leaf 0x11c63126e)) (leaf 0x1da3ac718ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 120 [118, 116, 104] (by decide))⟩,⟨(up h 60 [58, 64, 124] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 10 2 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 8, 32] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(inc h 21 4 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(bitC h 63 0 2 (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(inc h 15 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(inc h 3 2 (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 27 3 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 3 (by decide)),(up h 124 [122, 116, 108] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(prev h 36 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(inc h 12 6 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(pinD h 0 0 (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(inc h 24 6 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 68 [66, 72, 84] (by decide)),(prev h 46 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 18 6 (by decide))⟩,(up h 98 [106, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(prev h 6 5 (by decide))⟩,(up h 83 [84, 87, 19] (by decide))⟩,⟨⟨(up h 55 [63, 23, 119] (by decide)),(inc h 30 7 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x10117b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x820fc18821) (leaf 0xd85a9350)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x13a25446885)) (.fork (leaf 0x16e27c4b817) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1308b0)) (leaf 0x1ae34c63897)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x3105209411822042804) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xecdd23a2)) (leaf 0x37c3f8600bf16c2b84f03e))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xc0d7a2f2)) (leaf 0x15a2a452825)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x11562326a)) (leaf 0x1ce38c638a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x13766727e))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x12781e)) (leaf 0x1822e454899))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xb5d642c6)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x18c711620))) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x10ae0e41a)) (leaf 0x116a2b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0xba1340e80d)) (.fork (leaf 0x19a27446885) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xf6de625a)) (leaf 0x1b632c4584b))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xce595242)) (leaf 0x1d62b45582b)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x12263d272)) (leaf 0x1e23bc7586f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(bitC h 60 0 0 (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 16] (by decide)),(prev h 11 4 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 17 3 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(prev h 4 6 (by decide))⟩,(up h 82 [84, 86, 18] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 28 7 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 92 [96, 84, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(prev h 1 5 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 62 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(prev h 25 7 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 20 2 (by decide))⟩,(up h 101 [109, 69, 37] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 8 5 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(inc h 32 5 (by decide))⟩,(up h 119 [120, 117, 55] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a02402803) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0xfa1ec3585b) (leaf 0x129e4c496))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0xd5da4346)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ae34c2b853)) (.fork (leaf 0x16a2744a885) (leaf 0x14f86e))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x12f82e)) (leaf 0x1ea35469895)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x1fe3dc6f8bf)) (.fork (leaf 0x12621441803) (leaf 0x145683286))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xe9dcc252)) (leaf 0x1fe3045f8b7))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xbdd742e6)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0x2d03a03c0700d219832028) (leaf 0x11361f26a)) (leaf 0x1ea394718c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005802) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x1fe2043f877) (leaf 0x13466127c))) (.fork (.fork (leaf 0x107145) (leaf 0xdedb636a)) (leaf 0x1f23045c8b7))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0xb355f2bc)) (.fork (leaf 0x13a26c4a81d) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x10aa13) (leaf 0x108e0a412)) (leaf 0x1c237c6b85f)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x3205404805)) (.fork (leaf 0x15626c4788b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xba15429815) (leaf 0xf4de2258)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xcad8e240)) (leaf 0x1d22e454829)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x11f637270)) (leaf 0x1e23b4728ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 18] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 34 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(prev h 10 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(inc h 16 4 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(prev h 3 7 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(low h 52 [51, 50, 56, 60, 20, 116] (by decide)),(inc h 28 3 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 5 [6, 1, 13, 21, 37, 69] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 63 [64, 59, 127] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(prev h 13 3 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(prev h 0 7 (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 25 3 (by decide))⟩,(up h 111 [112, 107, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 19 5 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 7 5 (by decide))⟩,(up h 84 [92, 116, 20] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(inc h 31 6 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x1161f7)) (.fork (leaf 0x1fa1f43d86d) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x12589a)) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x1f23a45c8a9)) (.fork (leaf 0x17627c4e89b) (leaf 0x179eec2a4))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1318b2)) (leaf 0x1f23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c809) (leaf 0x60040)) (.fork (leaf 0x12e23c43883) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xefdd8256)) (leaf 0x19a32462885))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xc3d8023c)) (leaf 0x1ca2b452885)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x118e2a26c)) (leaf 0x1e23a4728a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x1021fc30841) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xd214424809) (leaf 0x128820)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xb85692d0)) (.fork (leaf 0x1c22844f89d) (leaf 0x2bd))) (.fork (.fork (leaf 0xee1a433863) (leaf 0x10d613266)) (leaf 0x1c236450861)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1322540c815)) (.fork (leaf 0x1a22444788d) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xf8dea3d2)) (leaf 0x1e2384688cf))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xd1d9c244)) (leaf 0x1da2b45588d)) (.fork (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0x125643274)) (leaf 0x1e23bc6786f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 62 [61, 54, 126] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(cycle h [84, 92, 116, 124] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 57 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 76] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 18 2 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 5 5 (by decide))⟩,(up h 82 [86, 66, 114] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 29 7 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(up h 64 [63, 48, 32] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(prev h 2 3 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 26 5 (by decide))⟩,(up h 112 [108, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 72 [71, 70, 104] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 20 6 (by decide))⟩,(up h 104 [103, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(inc h 9 5 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩,⟨⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(inc h 33 4 (by decide))⟩,(up h 119 [120, 103, 55] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2042082102202402803003) (leaf 0x400788ee1d83a058070)) (.fork (leaf 0xfe1f43d86b) (leaf 0x128e4a492))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xd4da2342)) (leaf 0x17e2bc5588f))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x19231c24847)) (.fork (leaf 0x13a25449885) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xfc5f125c)) (leaf 0x1ae34c49853)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x1fe3ec778df)) (.fork (leaf 0x10e21441803) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x129822)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xbc571238)) (leaf 0x1c62cc558a3)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x111e1c268)) (leaf 0x1d638c51863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1f23a46c8b9)) (.fork (leaf 0x1021fc3d85f) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x12681c)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xb155b2b4)) (.fork (leaf 0x1422744d895) (leaf 0x15587a))) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x132834)) (leaf 0x1c237c6d85f)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x790da1ac35061092)) (.fork (leaf 0x1922a448889) (leaf 0x1546a1540))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xf3de0258)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x120890)) (leaf 0x1ce2a453887)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x11de34466)) (leaf 0x1fa3c4768eb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(low h 1 [3, 5, 9, 17, 33, 65] (by decide)),(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(prev h 34 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(prev h 10 4 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 21 6 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(up h 127 [125, 119, 111] (by decide))⟩,⟨(up h 65 [66, 67, 1] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 3 4 (by decide))⟩,(up h 81 [85, 89, 113] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 27 7 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 124 [116, 108, 92] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 111 [112, 109, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 68 [72, 84, 100] (by decide)),(prev h 46 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 19 3 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 83 [84, 67, 115] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(prev h 31 3 (by decide))⟩,(up h 118 [117, 120, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x10a17b) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1822042083f) (leaf 0xd95ab354)) (leaf 0x10d1b3))) (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0x1722d44c895)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x102dfe260)) (leaf 0x1f23846c8d7)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c817) (leaf 0x5602c)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xee5d53a8)) (leaf 0x1171bf))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xc1d7c23c)) (leaf 0x1ca2a452885)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x116e2626c)) (leaf 0x1e23a4738a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x10ea1b)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x1408d0))) (.fork (.fork (leaf 0xb212423845) (leaf 0xe2dbe24e)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x11b886)) (.fork (leaf 0x1be2844f88f) (leaf 0x2b5))) (.fork (.fork (leaf 0xea19431845) (leaf 0x10c611266)) (leaf 0x1c237c68861)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x15e23c1780f)) (.fork (leaf 0x19a2b44e88d) (leaf 0x14b866))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xf7de83ce)) (leaf 0x1be33c6388f))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x122894)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x13a8c4)) (leaf 0x1e23bc7386f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 64, 96] (by decide)),(prev h 11 6 (by decide))⟩,(bitC h 24 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 23 5 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 44] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 17 6 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 5 1 (by decide))⟩,(up h 82 [84, 66, 114] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 29 3 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 44] (by decide)),(inc h 14 4 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(pinD h 2 1 (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 26 3 (by decide))⟩,(up h 112 [111, 104, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 20 4 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 119 [120, 115, 55] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0xd75a7248)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x1d638c35863)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xfedf625e)) (leaf 0x1be35c698c7)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x14a23442883) (leaf 0x1448d8))) (.fork (.fork (leaf 0xda17426845) (leaf 0x12a824)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0xbed7623a)) (leaf 0x15a29451885)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x11462126a)) (leaf 0x1de39c718c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1fe1fc3d877) (leaf 0x13f84e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xe05b924c)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xb4561234)) (.fork (leaf 0x13a2544681d) (leaf 0x188f0a612))) (.fork (.fork (leaf 0x1c21842c821) (leaf 0x109e0c416)) (leaf 0x1fe37c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x11e21c07807)) (.fork (leaf 0x15a2744688b) (leaf 0x15a6ad558))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xf5de4258)) (leaf 0x3a06c0d019231844048))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x121892)) (leaf 0x15a2ac5182b)) (.fork (.fork (leaf 0x108175) (leaf 0x139842)) (leaf 0x1e23b4668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(inc h 11 2 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 22 4 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 66 [65, 70, 82] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(inc h 4 2 (by decide))⟩,(up h 82 [81, 86, 66] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 28 5 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 13 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 1 2 (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 61 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 16, 112] (by decide)),(prev h 25 5 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 48 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 19 7 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩,⟨⟨(bitC h 57 0 3 (by decide)),(pinD h 32 0 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x1f23dc7a8b9)) (.fork (leaf 0x1fa2043e875) (leaf 0x1306594b0))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xdbdb024a)) (leaf 0x1ea2d452835))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1fe3dc5f8b7)) (.fork (leaf 0x1762744d88b) (leaf 0x1538f6))) (.fork (.fork (leaf 0x10915d) (leaf 0x105e04262)) (leaf 0x1f23846c899)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x6604c)) (.fork (leaf 0x18e25c47887) (leaf 0x14785e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xf0dda3b2)) (leaf 0x1aa33462885))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0xc4d82302)) (leaf 0x15229c51887)) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x11a62d26e)) (leaf 0x1f23c474869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x1021e430841) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0xe5dc4386)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0xba56d2d8)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x10e615266)) (leaf 0x400708de1b834050060)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1a625449883) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x12e8ac)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xd2d9e244)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0xf21dc3a869) (leaf 0x126645488)) (leaf 0x114a27))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(up h 124 [123, 122, 92] (by decide))⟩,⟨(up h 62 [64, 58, 126] (by decide)),(prev h 36 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 12 4 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(bitC h 45 0 4 (by decide)),(inc h 24 4 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 67 [71, 75, 99] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 18 4 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(prev h 5 7 (by decide))⟩,(up h 83 [84, 81, 67] (by decide))⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(inc h 30 3 (by decide))⟩,(up h 116 [120, 124, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 64 [60, 48, 32] (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(prev h 15 3 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(prev h 2 7 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 26 7 (by decide))⟩,(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 9 7 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(up h 60 [59, 58, 52] (by decide)),(prev h 33 6 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1e23bc748d1)) (.fork (leaf 0x1021e43a859) (leaf 0x13b846))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x123896)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x10218420821)) (.fork (leaf 0x1a625c49883) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xf216424819) (leaf 0xfadee3da)) (leaf 0x1e238468891)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x104181) (leaf 0x142854))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xe6dc6250)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0xbad6e238)) (leaf 0x1c62ac528a3)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x10f617268)) (leaf 0x400708de1b8360680a0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002403004) (leaf 0x1f23dc5c879)) (.fork (leaf 0x1fa1f43a86d) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xca13424845) (leaf 0xdc5b1360)) (leaf 0x1722dc59837))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e23b4688cd)) (.fork (leaf 0x1b62744d81b) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x106605408)) (leaf 0x1f637c6d8d3)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0xf3)) (.fork (leaf 0x1922a444887) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xf1ddc256)) (leaf 0x1ca35462885))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0xc6d8630a)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0x1de1fc3784f) (leaf 0x11be3026e)) (leaf 0x1de3b4758e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(up h 120 [119, 116, 104] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [16, 32, 48, 64] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(prev h 21 3 (by decide))⟩,(up h 104 [112, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(bitC h 63 0 1 (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 15 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(inc h 3 1 (by decide))⟩,(up h 81 [82, 85, 113] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 27 2 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 4 [3, 2, 8, 20, 36, 68] (by decide)),(up h 124 [123, 92, 60] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 12 5 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(prev h 24 5 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 68 [67, 84, 100] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 18 6 (by decide))⟩,(up h 98 [106, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(prev h 6 4 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 55 [63, 39, 119] (by decide)),(inc h 30 6 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x2f43e83f07c0f61c83503a) (leaf 0x12c6514a0))) (.fork (.fork (leaf 0x10ca17) (leaf 0xd85a9248)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x19231444885)) (.fork (leaf 0x16e25c49817) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1005f925e)) (leaf 0x1ee35c698c7)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x18a29446885) (leaf 0x14968b288))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xecdd2254)) (leaf 0x1fe2fc5b83f))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xc057923a)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x114e22442)) (leaf 0x1ee39c718a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xce12423807) (leaf 0xe0dba372)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xb55632c4)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x10ae0e264)) (leaf 0x1151df)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x11e22c0780b)) (.fork (leaf 0x15a27446885) (leaf 0x14a864))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x12d8aa)) (leaf 0x1b633c6584b))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xcdd94242)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x121e3c272)) (leaf 0x1fe3c4778eb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 29, 125] (by decide)),(prev h 35 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 11 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 22 7 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 66 [70, 82, 98] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 17 3 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 4 5 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(prev h 28 6 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(prev h 13 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(prev h 1 4 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 25 7 (by decide))⟩,(bitC h 46 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 8 4 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(inc h 32 4 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x107103) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x1f61fc3e87b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xd5da4246)) (leaf 0x1de2fc5788f))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x1aa34c2a853)) (.fork (leaf 0x16a2744c895) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xfcdf23e2)) (leaf 0x1ea354698c5)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fe3dc778df)) (.fork (leaf 0x14624c42883) (leaf 0x144e82286))) (.fork (.fork (leaf 0xda13425845) (leaf 0xe95cb252)) (leaf 0x1822fc5d83f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xbd5732e4)) (leaf 0x2c8550a614828c41022)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x112e1e26a)) (leaf 0x1da394718a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac0780b) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x1021fc3b85f) (leaf 0x133e604be))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xdedb624c)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0xb2d5e2ba)) (.fork (leaf 0x13a26c4a88d) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x2bc3783005f0b41582701e) (leaf 0x108e0a264)) (leaf 0x1c237c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x10a20c02803)) (.fork (leaf 0x15623c4688b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xf45e13c0)) (leaf 0x1ce35c63887))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xca58d240)) (leaf 0x1722a4538a5)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x11ee36270)) (leaf 0x1e23b4728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(bitC h 0 0 3 (by decide)),(up h 122 [124, 126, 106] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 10 6 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(prev h 21 7 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 127 [123, 119, 111] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(inc h 16 3 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(prev h 3 6 (by decide))⟩,(low h 81 [82, 83, 85, 89, 65, 17] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(inc h 28 2 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 21, 37] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(inc h 13 3 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(prev h 0 6 (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 39, 15, 111] (by decide)),(inc h 25 3 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(prev h 19 4 (by decide))⟩,(up h 99 [107, 115, 67] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 7 4 (by decide))⟩,(up h 84 [83, 82, 92] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(inc h 31 5 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x1141f7)) (.fork (leaf 0x1fa1f43d875) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x18220420821) (leaf 0x12581a)) (leaf 0x1ea2d459895))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1722dc548a7)) (.fork (leaf 0x1b22844c819) (leaf 0x1528f4))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x131832)) (leaf 0x1f23846c8d5)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c815) (leaf 0x5d03a)) (.fork (leaf 0x14e23c44887) (leaf 0x1468dc))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x12b8a6)) (leaf 0x1822fc50841))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xc357f2fc)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x11862926c)) (leaf 0x1e23a4728c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1161fb)) (.fork (leaf 0x1021fc3c841) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xd216428849) (leaf 0xe45c124e)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0xb8569236)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x2bb))) (.fork (.fork (leaf 0xde1a433863) (leaf 0x10ce12422)) (leaf 0x1c236468861)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1a624c29813)) (.fork (leaf 0x1422444788d) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xb215c24819) (leaf 0xf8dea25a)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xd159b244)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x124e42482)) (leaf 0x1fe3c47786f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 32 [16, 64, 96] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(cycle h [83, 84, 91, 92] (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 76] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(prev h 5 4 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 29 6 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(up h 64 [63, 60, 32] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 52] (by decide)),(inc h 14 7 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(inc h 2 3 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(prev h 26 4 (by decide))⟩,(up h 112 [108, 104, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 72 [71, 70, 80] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(inc h 20 6 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(inc h 9 4 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(prev h 33 3 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x400788ee1d834058070)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xd4da2246)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0xa213424845)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x14e86c))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xfbdf03de)) (leaf 0x1b635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x14621c42883) (leaf 0x14267d284))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xe7dc838e)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0xbbd702de)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0xd219c24829) (leaf 0x11161b268)) (leaf 0x1ce38c51863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1f23d45c879)) (.fork (leaf 0x1021fc3d86f) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x18a12422805) (leaf 0xdd5b3364)) (leaf 0x1ee2dc59837))) (.fork (.fork (.fork (leaf 0xce0dc13807) (leaf 0xb0d5a2b2)) (.fork (leaf 0x11519b) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x10760740c)) (leaf 0x1fe3846f8db)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x15222442809) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xf35df258)) (leaf 0x1131c5))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x120810)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x11de34270)) (leaf 0x1f63ac718ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 10 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(prev h 21 5 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(prev h 15 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(prev h 3 3 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(inc h 27 6 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 124 [122, 92, 60] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(prev h 12 7 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 3, 51] (by decide)),(prev h 0 2 (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 24 7 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 19 2 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(inc h 31 3 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x1f23dc5b877)) (.fork (leaf 0x10817b) (leaf 0x12d6534a4))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xd95ab248)) (leaf 0x3643c85b0b416628849032))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1422744c895)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1766e52a2))) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x1025fd260)) (leaf 0x1c23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x4e01c)) (.fork (leaf 0x3105208c11021441004) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xee5d5254)) (leaf 0x1161bf))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x11e88c)) (leaf 0x16a2a452825)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x11662526c)) (leaf 0x1e23a4738c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x140850))) (.fork (.fork (leaf 0x107147) (leaf 0xe25bd24e)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x11b806)) (.fork (leaf 0x17e2844f88f) (leaf 0x2b3))) (.fork (.fork (leaf 0xea1b432863) (leaf 0x10be10266)) (leaf 0x1c237c688a1)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x13e23c0f80f)) (.fork (leaf 0x15a2344280d) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xf7de825a)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x122814)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x13a844)) (leaf 0x1e23bc738af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(prev h 35 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(inc h 11 6 (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 56 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(inc h 23 4 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 17 6 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 82 [84, 90, 18] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 29 2 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(inc h 14 3 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(pinD h 2 0 (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 26 2 (by decide))⟩,(up h 112 [111, 104, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 20 4 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 119 [120, 115, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09404805) (leaf 0x1fa3d4728b5)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13c848))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x124898)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ce38c33863)) (.fork (leaf 0x1aa2d44e895) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xfe5f525e)) (leaf 0x1ee3646b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x1fe3bc6f87f)) (.fork (leaf 0x12a22442883) (leaf 0x144858))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xeb5cf252)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xbe57523a)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x113e2043e)) (leaf 0x1ee3bc738e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x1fe2043f85f) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0xdfdb836e)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x1520c414827) (leaf 0xb3d60234)) (.fork (leaf 0x1422744681d) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1c220430859) (leaf 0x109e0c264)) (leaf 0x1fe3846f85f)))) (.fork (.fork (.fork (.fork (leaf 0x10611b) (leaf 0x6a0940a805)) (.fork (leaf 0x13a23445885) (leaf 0x157ea854e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xf55e33c4)) (leaf 0x3a06c0d019231044048))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x121812)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x103175) (leaf 0x11fe3846e)) (leaf 0x1fa3c47686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 18, 34] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 22 3 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(up h 127 [119, 111, 63] (by decide))⟩,⟨(up h 66 [65, 68, 74] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 16 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(inc h 4 1 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(prev h 28 4 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 63 [64, 47, 127] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(prev h 13 5 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 84] (by decide)),(inc h 1 1 (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 112] (by decide)),(inc h 25 5 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 2 (by decide)),(cycle h [2, 10, 18, 26] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(prev h 47 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 19 6 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(bitC h 57 0 1 (by decide)),(prev h 31 7 (by decide))⟩,(up h 118 [120, 126, 54] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x1021f43a85d) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0xdb5af35c)) (leaf 0x16a2944a835))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f23dc5c8b7)) (.fork (leaf 0x13a26c4981b) (leaf 0x153876))) (.fork (.fork (leaf 0x10815d) (leaf 0x105603404)) (leaf 0x1c236464859)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x64048)) (.fork (leaf 0x14e25c47887) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xc214427849) (leaf 0xf0dda256)) (leaf 0x19231442845))) (.fork (.fork (.fork (leaf 0x105133) (leaf 0xc4581300)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x119e2c26e)) (leaf 0x1f23c4748a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1fa3d47687d)) (.fork (leaf 0x1021f430841) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0xe5dc4250)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0xb9d6c2d6)) (leaf 0x1c23045089d)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x10de14426)) (leaf 0x400708de1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x14226410819)) (.fork (leaf 0x1a626c4a893) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xb215424819) (leaf 0x12e82c)) (leaf 0x1e2384688cd))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xd259d338)) (leaf 0x1da2b45288d)) (.fork (.fork (leaf 0x1021e43b875) (leaf 0x126645274)) (leaf 0x1131ef))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(prev h 12 3 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(cycle h [91, 92, 123, 124] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(prev h 24 3 (by decide))⟩,(up h 108 [112, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 18 4 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 2 (by decide)),(prev h 5 6 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 30 2 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,⟨(up h 64 [62, 48, 32] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(inc h 15 3 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(prev h 2 6 (by decide))⟩,(up h 80 [78, 96, 112] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(prev h 26 6 (by decide))⟩,(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 9 6 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨⟨(up h 60 [59, 58, 64] (by decide)),(inc h 33 6 (by decide))⟩,(bitC h 54 1 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x400788ec1d034058070)) (.fork (leaf 0x1f22043c869) (leaf 0x128649276))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xd45a1246)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x15229c14827)) (.fork (leaf 0x1a62cc4d893) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1b21e42c819) (leaf 0xfb5ef3dc)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x108181) (leaf 0x14167b284))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xe75c738c)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0xbb56f2dc)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x110619268)) (leaf 0x1ca38c51863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109109) (leaf 0x1f23d46c8b9)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x13e84c))) (.fork (.fork (leaf 0x18a13424845) (leaf 0xdcdb2362)) (leaf 0x17e2e45b837))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x119882)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x180efa2a8))) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x106e0640a)) (leaf 0x1f636c6989b)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x2702e03c04005006)) (.fork (leaf 0x15226444885) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xf25dd3b8)) (leaf 0x1ca31442845))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0xc7d8830e)) (leaf 0x16e2a453887)) (.fork (.fork (leaf 0x108a0f) (leaf 0x1388c0)) (leaf 0x1f63bc758e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩,⟨(up h 60 [64, 52, 124] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 10 3 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 44 [60, 12, 108] (by decide)),(prev h 21 4 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(bitC h 63 0 3 (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 15 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(prev h 3 2 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 27 4 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 4 (by decide)),(up h 124 [122, 108, 92] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(prev h 12 6 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(pinD h 0 1 (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 59 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(prev h 24 6 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 18 7 (by decide))⟩,(up h 98 [114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(prev h 6 6 (by decide))⟩,(up h 83 [84, 91, 67] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(pinD h 31 1 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x1fe3e47b877)) (.fork (leaf 0x102a03) (leaf 0x12ce524a2))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xd8daa248)) (leaf 0x16e2cc51893))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x15a29446885)) (.fork (leaf 0x16e25c43817) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1015fb260)) (leaf 0x1ee35c69897)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b815) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x3105209411821441004) (leaf 0x14585a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xed5d3254)) (leaf 0x37c3f8600bf1742b84f03e))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xc157b2f4)) (leaf 0x16a2a452885)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x115623444)) (leaf 0x3d8770e81ce31853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x12789e)) (leaf 0x1f23045c8a9))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0xb65652c8)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x158900))) (.fork (.fork (leaf 0xea1a432863) (leaf 0x133836)) (leaf 0x1c237c6c8d1)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xda1341680d)) (.fork (leaf 0x13a2344280d) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xf75e725a)) (leaf 0x1da334658c5))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xced96242)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x122e3e272)) (leaf 0x1fe3c4778e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 35 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 11 5 (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 23 2 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 44] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 17 4 (by decide))⟩,(low h 95 [96, 93, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(prev h 4 7 (by decide))⟩,(up h 82 [84, 90, 66] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 28 7 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 92 [96, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(prev h 1 6 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 63 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 112 [111, 108, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 20 3 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 8 6 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(inc h 32 6 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1fa3e47a875)) (.fork (leaf 0xfa1ec3583b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0xd65a5246)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b634c2d853)) (.fork (leaf 0x1aa2744a885) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x12f8ae)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1fe3dc6f87f)) (.fork (leaf 0x14621441803) (leaf 0x145e84286))) (.fork (.fork (leaf 0xda14426845) (leaf 0xea5cd252)) (leaf 0x1822fc5b83f))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x11d80a)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0x10c169) (leaf 0x11361f43c)) (leaf 0x1ea394718a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x1021fc3785f) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xdf5b724c)) (leaf 0x1722dc54899))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x11a804)) (.fork (leaf 0x1422744a88d) (leaf 0x15687c))) (.fork (.fork (leaf 0x10c15f) (leaf 0x10960b264)) (leaf 0x1fe3846f8cf)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x9211404805)) (.fork (leaf 0x1962ac4788b) (leaf 0x1576a754c))) (.fork (.fork (leaf 0xea15429845) (leaf 0xf4de23c2)) (leaf 0x1ce31c43847))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xcb58f240)) (leaf 0x1d22a444829)) (.fork (.fork (leaf 0xea1942a835) (leaf 0x11f63746c)) (leaf 0x1fa3c4768cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(up h 122 [124, 126, 58] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(inc h 10 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 127 [123, 111, 63] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 16 5 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(bitC h 51 0 5 (by decide)),(prev h 28 3 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 13 4 (by decide))⟩,(up h 92 [91, 84, 76] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(pinD h 1 0 (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(inc h 25 4 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(prev h 47 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(prev h 19 5 (by decide))⟩,(up h 99 [115, 67, 35] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 7 6 (by decide))⟩,(up h 84 [68, 116, 20] (by decide))⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(prev h 31 6 (by decide))⟩,(up h 118 [120, 126, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x1181f7)) (.fork (leaf 0x1fa1f43d85d) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0xdadae24a)) (leaf 0x1722d44a835))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x13e2744d81b) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0x104e02262)) (leaf 0x1f23846c8c9)))) (.fork (.fork (.fork (.fork (leaf 0x13216410819) (leaf 0x43)) (.fork (leaf 0x14e23c43883) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xf05d9256)) (leaf 0x19a32462845))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xc3d802fe)) (leaf 0x15a29442825)) (.fork (.fork (leaf 0x1da1f43682d) (leaf 0x13783e)) (leaf 0x1f23a4728a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x1021f43c861) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1921a424809) (leaf 0x1288a0)) (leaf 0x1f62ec598ab))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0xb8d6a2d2)) (.fork (leaf 0x1c22844e899) (leaf 0x2bf))) (.fork (.fork (leaf 0xd219c31847) (leaf 0x10d613424)) (leaf 0x1c234450861)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x13a2540e815)) (.fork (leaf 0x1a22844888f) (leaf 0x14c868))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xf95eb25a)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0xf60ec1982b) (leaf 0xd1d9c336)) (leaf 0x15a2ac4682d)) (.fork (.fork (leaf 0x105177) (leaf 0x125e44274)) (leaf 0x1e23bc5786f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 62 [61, 46, 126] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(inc h 12 2 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(inc h 24 2 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 44, 76] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 18 3 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(prev h 5 5 (by decide))⟩,(up h 82 [86, 66, 18] (by decide))⟩,⟨⟨(up h 54 [62, 22, 118] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(up h 64 [62, 60, 48] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 36 [52, 4, 100] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(prev h 2 4 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(prev h 26 5 (by decide))⟩,(up h 112 [104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 72 [71, 80, 104] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 20 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 61] (by decide)),(prev h 9 5 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨⟨(bitC h 58 0 2 (by decide)),(inc h 33 5 (by decide))⟩,(up h 119 [120, 87, 55] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2042082102202401802003) (leaf 0x400788ee1d83a068070)) (.fork (leaf 0xfe1f43d85b) (leaf 0x12964b276))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0xd55a3246)) (leaf 0x1de2bc5588f))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x19a32c2684b)) (.fork (leaf 0x16a2744a893) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xfc5f13e0)) (leaf 0x1b634c49853)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1fe3ec778bf)) (.fork (leaf 0x12622c42883) (leaf 0x143856))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1298a2)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xbc5712e0)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x13583a)) (leaf 0x1ea3b4728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1f23a45c879)) (.fork (leaf 0x1fe2043f87b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x12689c)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0xb1d5c2b6)) (.fork (leaf 0x1422744d88d) (leaf 0x1558fa))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x1328b4)) (leaf 0x1c237c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x1922a444809) (leaf 0x148860))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0xf3de03be)) (leaf 0x1ce32463887))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xc958b240)) (leaf 0x15229c43827)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x11e635270)) (leaf 0x1e23b4758ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(low h 1 [2, 3, 9, 17, 33, 65] (by decide)),(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(inc h 10 5 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 21 6 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 127 [125, 119, 95] (by decide))⟩,⟨(up h 65 [66, 69, 73] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(prev h 3 4 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(up h 124 [116, 92, 60] (by decide))⟩,⟨(up h 63 [64, 61, 127] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(prev h 19 3 (by decide))⟩,(up h 99 [100, 115, 67] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 7 2 (by decide))⟩,(up h 83 [84, 67, 19] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(inc h 31 4 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1021f43d875) (leaf 0x12de544a6))) (.fork (.fork (leaf 0x10210418821) (leaf 0xd9dac248)) (leaf 0x1141b3))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x1722dc4c897)) (.fork (leaf 0x115197) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x1035ff260)) (leaf 0x1f23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x5a034)) (.fork (leaf 0x11e22443883) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xeedd63aa)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xc257d23c)) (leaf 0x16a2b452885)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x11762726c)) (leaf 0x1f23a4738a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x10f1fb)) (.fork (leaf 0x1021fc3e879) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xd212423845) (leaf 0xe35bf24e)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0x1560b41580b) (leaf 0xb7567236)) (.fork (leaf 0x17e27c4d88f) (leaf 0x2b7))) (.fork (.fork (leaf 0xea19431825) (leaf 0x10c611420)) (leaf 0x1c237c50861)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x19e23c2780f)) (.fork (leaf 0x15a2744680d) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xf85e925a)) (leaf 0x1de37c6788f))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xd0599244)) (leaf 0x3543a8570ac1562884502a)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x124641274)) (leaf 0x1fe3c4778cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 35 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(inc h 11 7 (by decide))⟩,(bitC h 24 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(inc h 23 6 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 67 [68, 65, 71] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(prev h 17 7 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 5 2 (by decide))⟩,(up h 82 [86, 90, 66] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 29 4 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 64 [63, 62, 60] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 52] (by decide)),(inc h 14 5 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 85] (by decide)),(inc h 2 1 (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(prev h 26 3 (by decide))⟩,(up h 112 [111, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 20 5 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(inc h 9 2 (by decide))⟩,(low h 85 [86, 87, 81, 69, 117, 21] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(inc h 33 2 (by decide))⟩,(up h 119 [120, 127, 103] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x1fa3d45a875)) (.fork (leaf 0x1f61fc3d83b) (leaf 0x12be50278))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0xd7da8248)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x1fa3ec3e87b)) (.fork (leaf 0x10e195) (leaf 0x1706d95b0))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xff5f725e)) (leaf 0x1ee37c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x18a29442883) (leaf 0x148689288))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x12a8a4)) (leaf 0x1fe2fc5d83f))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0xbf57723a)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x114621440)) (leaf 0x1de39c718a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x1fa3ec758bb)) (.fork (leaf 0xfe1dc3785f) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xae12423807) (leaf 0xe05b9370)) (leaf 0x1f23045c8b5))) (.fork (.fork (.fork (leaf 0x1520c414825) (leaf 0xb45612c0)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x15787e))) (.fork (.fork (leaf 0x1c220430851) (leaf 0x10a60d264)) (leaf 0x1fe37c6b85f)))) (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0xb21240c809)) (.fork (leaf 0x13a24446885) (leaf 0x15aeae55a))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xf5de43c6)) (leaf 0x3a06c0c918c31044048))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0xccd92242)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x10a175) (leaf 0x120e3a272)) (leaf 0x1e23b45686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(up h 122 [126, 90, 58] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(inc h 11 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(cycle h [61, 62, 125, 126] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(prev h 54 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 22 5 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 66 [65, 82, 98] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(inc h 4 3 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(prev h 28 5 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 3] (by decide)),(prev h 13 6 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 84] (by decide)),(prev h 1 2 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 112] (by decide)),(inc h 25 6 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩,⟨(up h 70 [72, 66, 78] (by decide)),(prev h 48 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(prev h 19 7 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(inc h 8 2 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(bitC h 57 0 4 (by decide)),(inc h 32 2 (by decide))⟩,(up h 118 [120, 86, 54] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f23dc748b9)) (.fork (leaf 0x1fa2043e86d) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0xdbdb035e)) (leaf 0x1ea2d44a835))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x1c2364688c9)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x17d6f32a6))) (.fork (.fork (leaf 0x10c15d) (leaf 0x105e04406)) (leaf 0x1f23846c859)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x78070)) (.fork (leaf 0x3185309611021c41006) (leaf 0x1478de))) (.fork (.fork (leaf 0xc214426849) (leaf 0xf15db256)) (leaf 0x1ca33462885))) (.fork (.fork (.fork (leaf 0x10a133) (leaf 0xc5d84306)) (leaf 0x15229c51827)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x11ae2e26e)) (leaf 0x1e23a4648a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x3004004087e0f81e038060) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0xe65c5250)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x11c808)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x10e615428)) (leaf 0x400708de1b836050060)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x17626c1d81b)) (.fork (leaf 0x1a62cc4a893) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xc216424819) (leaf 0xfa5ed25c)) (leaf 0x1e2384688c9))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xd2d9e33a)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0x1f21e43b875) (leaf 0x126e46274)) (leaf 0x1181ef))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 124 [123, 116, 92] (by decide))⟩,⟨(up h 62 [64, 54, 126] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(prev h 12 4 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 58 5 (by decide))⟩⟩,⟨⟨(bitC h 45 0 5 (by decide)),(prev h 24 4 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(filled h 55 (by decide))⟩,⟨(low h 67 [68, 65, 75, 83, 99, 3] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 18 5 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 4 (by decide)),(prev h 6 2 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 30 4 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(low h 64 [63, 62, 60, 56, 48, 128] (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(inc h 15 4 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(prev h 26 7 (by decide))⟩,(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [13, 29, 77, 93] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(inc h 21 2 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 9 7 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(up h 60 [59, 58, 124] (by decide)),(inc h 33 7 (by decide))⟩,(bitC h 54 1 5 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x22aa78ccf1d1e3229ca78eca651dbe299a78ccf191e263c5c5308a63149a293c78e89f5142a36045228f1f946623f451a4d819b0228aa78eca4f149a27ac47b89ec9e2f3c4c78b89fa9e273c4c78489e49e273c4c6c289d49e273c3c78989c49e333c2c78c4f0f9e163c3c4d94f0b9e163c344cf4f0b9e163c6c7838989131625fc4c0897112ba255c46c89589e333c647878f131e2e3c246c28a4b1b0228ac5248a35146626cc4e289d513ca27ec50a89f513ee27ac4f689e313a6270c4d889a91356039c2a988aa9b033c5c7858f0d1e1e3c4c6c28f091e22360478a89f91312284c4cf8a2d1366283c4e289f513aa279278bcf171e12279a78bcf171b0a275a78bcf131e2e271a789cf0f1e2626da787cf0f1e1a2682787cf0b1e1e263a785cf1b1e1625ca78dc96b1db225b278acf1514353c6678c8f091b0a3c5c7898f0d1e1e28bc5188a1b1e22284c6c089f913ce275c4e389b71342263478ac97f11c226026c0ca1b13d623d44f64f119436280447c8a029e333c647898f171e1236147868f0b142e28645008a031e2226844db89c713ae279c4fc89fb13d627944ea89c51366267c6c08973131202944bf4d8192d636044b64f119e1e3c2c4c6898f130225cc715896c9e333c647848d851e2e3c4c7868f0f1e163c1c4fe89ff13d6279c4eb89c7136a26dc4d489a1131a263c4bf8975002e255c4ae4f139e1a3c4c4d14f0d932e3b6c4cc4f199e123c644f44f0993b63b944ee4f199b0a3c644ec4d8593963b744e64f199e2e3c644e44f179e2e3c4c4dc89bb1352268c4cb8d8513313c6678c8f1713793c6678c8f09134d3c6678c8f0d13293c6678c8f1112f93c6678c8f1512d13c666bb8d7512a93c5e7848f1313493c267868f0913253c367888f0d12f53c4678a8f1112cd3c566ba8d7312a53c4e7848f0f13213c267868f0912f13c367888f0d12c93c466b98d7112a13c3e7848f0b12ed3c267868f0912c53c366b88d6f129d3c2e7848f0712c13c266b78d6d12993c1e6b68d6b12953c067808d2e9e0b3c046964f039a563c064608d289deb3bd45f44eff9dea2f9a77ecef517c93bee77a8be29df33bd45f04ef797be3bd645b8bdc9de7002448e800a9de3002448d800a9ddf002448c800a9ddb001448b80069dd7001448a80069dd3001448980069dcf0024482800a9dcb001447980069dc7000447780029dc3000447680029dbf000447580029dbb000447480029db7000447180029db3000446e80029daf230c45c88d09dab230445b88ce9da722e446188cc9da322dc46088ca9d9f1f2c0054ecd8f92002a765c7c700153b263e2800a9d8f1f0c0054ec58f4a002a761c7a300153b063d0800a9d7f1e7c0054ebd8f3a002a75dc79b00153ae63cb800a9d6f1e540054eb58f26002a759c79100153ac63c7800a9d5f002c3c680089d5b002c3c580089d57002c3c480089d53002c3c380089d4f002c3c280089d4b1d1c0034ea38e8a001a750c743000d3a7e39380069d3b1c940034e9b8e46001a74cc721000d3a5e38f80069d2b1c740034e938e36001a748c719000d3a3e38a80069d1b1c4c0034e8b8e22001a744c0070e1e0012743c0070e1a0012742c0070e160012741c0070e120012740c0070e0e001273fc6ef000539f637680029cf71bac0014e798c26000a73bc611000539d630780029ce718340014e718b22002a737c58f001539b62c6800a9cd7162c0054e698b12002a733c587001539962c2800a9cc7160c0054e618b02002a72fc571000539762b780029cb715b40014e598ad6000a72bc509000d395628380069ca714140034e518a06001a727c501000d393627f80069c9713f40034e4989f6001a723c4f70005391627a80029c8713cc0014e41800613c40004e3f89ae000a71ec4d5000538ee26980029c7313440014e37897a000a71ac4bb000538ce25c80029c6312dc0014e2f896a000a716c4b3000538ae25880029c5312bc0014e27874a0022712c3a30011388e1d080089c430e7c0044e1f873a002270ec39b0011386e1cc80089c330e140044e178706002270ac3810011384e1bf80089c230df40044e0f86f60022706c3790011382e1bb80089c130dd40044e0786e60022702c36f0011380e1b680089c030dac0044dff86d200226fec367001137ee0048365001537e60048363001537de18d80049beb0c640024df3862e00126f8c315000937be18980049bdb0c440024deb861e00126f4c30d0009379e18580049bcb0c240024de385d600126f0c2e90009377e17380049bbb0b940024ddb85c600126ecc2e10009375e16f80049bab0b740024dd385b200126e8c2d70009373e16a80049b9b0b4c0024dcb85a200126e4c005059e001a6e3c005059a001a6e2c0050596001a6e1c0050592001a6e0c2b5000136fe15980009b7b0ac40004dbb855e00026dcc2ad000136de15580009b6b06840004db3833e00026d8c19d000136be0cd80009b5b06640004dab822a00226d4c1130011369e08880089b4b043c0044da3821a00226d0c10b0011367e07b80009b3b03d40004d9b80ea00126ccc0730009365e03880049b2b01bc0024d9380da00126c8c0690001363e02980009b1b01440004d8b809e00026c4c04d0001361e02580009b0b01240004d83805600026c0c029000135fe01380009afb00940004d7b8046) (q (ReplayFast.packedGroup 6 0x430e457807b1f61430606280c91da142fe0a1813d1da9426e84480b911e2426a85ec8af0352075285dc21b0d2622ca85cc219043a22d485bc697116142d603280eca167023c03c80c09f9321647e450b19046214a857c0d3201a3b42856c77d1d221de2855c1211eb13d8645d88a90d7637447b08f4f04aa0f1c1ee50a9915212b449184a6a14f1f3c76b50a58df61c14851c29f1179428640689411015427e0a68ed4a0ff15a44554fad9f5a0ed483f8806a0934124458509d80f2426e0428ed0a133216c20f88c4a12f1f344415095854222f2849cfbf0401424607888aaa11f1c0416188baa11b0d147d7508b8dfa22f2844c0bb11aa02fa843c1e7116142160ff88b2a1071f5c45f4f35915a048c79a5081865e0cd43bc907f8df622f283ec245053d41ee6d28ed4a0f322f41508911054941de462821507ca3eba83ac7310e563b4a839c8ab0aca24942b15071915a06340ca8da51c3a3b52837c6ff0ef141b607688aaa0d708541038217118a22cc42c88a2a0d31f6445f506784f222ea832c4790469418e3f387e31dad41860f288b0a0bf22cc455853d0ac638ec342505d8a6a14f4464505b9156406c76985390ac93f6e2dd8fdaa0b3397c3a788c8a0af137427088c8a0ab22b427690538fc21802828c57f0af608e2827c20d047141363f687e51dad412e458821d2085412630b88b2a08f1d04822c3051175410e0f188b0a08322ec35a84c90f821bdc36d5031a062325281fd031192540be8178cf0a07b40bc679503ba062325a81cd031193140de8178cf4a06b22ac819c53f0ac540c66478eeb192140be6768ef119dd40b6458821503c53fbe2f08fee9fff3ffc656502b9ffe32aa814cfff195d409e7ff8cb0a04b205440b9023839e22ba810ceeb1da1407e7778370a03b1a24459501b8a1e146c769501983d622c280bcee907920b6a80ac8af0796073a809c7050dfe404613f88baa01f0fe40dd500d8a820354459500b84fa22ea804c2fb05e63b42803c2f705de3b426eac8c51baa375c2344f5f916622c43128f5ea00b172c0a488b0a00705ac1d6818ea0033bbc1d983709fff329c7768ca89ffb0f4440f88ae9f6b17ac7da4ffb916a041c11a4e1f88ca387c2344ff9835207627fbc809100e3aec7638ed69feb22a4041812f00393fce3aa8ed29fe322844624fef8bb63b5a7f3ceef0fa63f9a7f6ce131da93fae39a872f1da53fa601b84cb11513f5e3968fd69fcf1afc3cc4fd7918a1ccc7eb4fe5901222fa7f1c0fd04693f8674c8ed29fbf1d2c7694fdd824222b27edc5c91dad3f6603f88aa9faf3b4c3a5885711413f563d787b71dad3f4e32f8651116a081c4584fd18e961dfa7e7c82b104e22c41f888c49f9b13b445e4fcb8b62166c76b4fc9902a220a7e3c033010602e27e2c41310d223127e1c8ad03263f060b28fbf82d63b527dec1270b6622b27ddc73f0e7a1cdc05c803d11753ee603288bc9f6f11ac4624fb58bda059c76b8ef11da93ece45f87e70f5220327d8c1d3115d3ebe23488c49f5b0edc3ef88ac9f570a0445d4fa99ad235e2771cee318d13e9e7718c669f4b3b8c6324fa39dc6318a7d0cee318c136066c08b229f3f36045904f9d9b022c7a7cdcd8116393e666c08b1a9f2f360458c4f199e322aba790cf2115313e567908a969f273c8454a4f919e422a4a7c7cf2115213c7678e8a709f1b3c745374f8b9e3a29b27c4cf1d14d53e1e78e8a689e2f3c5c52f4f859e2e2972789cf1314853e0e7898a409e1f3c3c5064f819e1e282a797cf2f13e13dfe79789ee9e133c244f04f7d9e12277a6c2cd8513a13dee6c289ce9e173c2c4e04f299e5226ba7bccf2913593c36786899c9eef3c344cd4f1b9e3625c27bacf1b12dd3c1e783895e9ee73c1c4ae4f719ad625227b7c8c310d53db646188309ed7230c3154f699182108a7b3c8c108413d9646083f49ec722dc1344f61916e094a7afc8c103713d7645b800e9eb722dc0064f5983ae22ba7abc02111513d460f488b09cef39dc45f880d0fa21f347a84f55840e07a27a9c8bf0dfe20227a8c5b90b863b5a7a7c8c1102e0f627a6c23911693d2e04b807f05ea02fa7a4c8b30a7e21843424f47917222a445e82510d913d162ec8f438b7e174476b4f4191761bec38288bd048a09e279fc8bf0df61f744034f3d902a205c0e94f3b90b221fa79cc7d90fb622b479bc1211e6b06940c64f33812a00c40614f31915e01fc0e94ee398ba3b8c62f4d81962a3b8458b4f179e26291c78b8d809e57026404d88b11da214ac7748ed29e273c3c7898f2a9e2f3c4c78b8a149e1f3cbc78789f29e273c3c78989f69e5f27ac4f68f2d810222ac28c808711513cae5088a2714523c445054f0f9e1e3c244f14f0f9e1e36144e94f0f9e163c3c4e14f0b9e523c2c4d84f29935226ac791cf231156139c27788a900c622b2791c05f00ce22a427588ac9e333c8478c8a9a9e432a347738a8e9e333c6478b8f13151229d47938f211456284c50a8a0113ea028c4f54f219e3a3c647858f0f1b0a3c4c7848a891e4e2a2c5388f2514ba291479089b113863c8c4e989e313ed3c9e53b8a7511f6286a792ca7714ea29344808a4e9e473c2c7878d851e1229dc53a8a45148e28cc51a8a2714223c844d889c313a6278c4f989eb13da03842a688aa9e4328d45198a7714ea26a44d580e30a9e) (ReplayFast.packedGroup 6 0x2ef28f1d13d177d478689e8bbaa27744ec64451dfa276321a8eeccb3196d476e6598cb4a27344e467351d9a27233a289bd13719f5475e89b8cfca26b44d468251d5a26a341a897d12f1a69474e8978d36a25b44b469f51d1a25a3502898d1311aa1473e8988d52a39b2c9459651cb964a2cba8e4cb811711471e5c08b8aa38b2e045c651c397522ec28e0cba9176546fe5d48bb4a37b44f45e051bba27a2f0a8dcd13b191546de89d8c8ca36b32cc65c51b3996632ea8d8d13919d546be89b8cfea35b44d468451ab964a2cc28d4d13d1789469e8988d549e433c8455551a5a25e34e28d1d12d1a8546867908aac9e333c64563519f8bca177476b519d823204ac76a519b9bc6375c05f5199877a0f0476a51979bca0d447684fb9915a1f6c3eb8fb9031d465645687db0fae3ee40c651938922122c4645191807a00fc36d518f91560c9c06480eea31b22fc0d291711159462e7968515017200cc4544e91918a3a4474988a09fc722bc798807f03b602fa86cc7bd117d45c63ec8806a30310cc21b9181115645c486c86631fc603f403f906d0306073a7f1d181115610c43338fe2a1bb22fc3dd8806a1b3198c4575171a302247c39e830522e222bc40a90d9110d458e40388bea1b322b43ec88bea2e322ac07e8431086601fc8b880bea313076c4585167915a42ec3028e6322cd45ce8319106a2b73cb48ad516da2863ce287ec825118946068c090fca2873c8c032855ea2eb198c45750fd8cc622ba8c0c73d0e7e1cb439988bf123e4604459915521fa45d44548035010602e48a180fd0ac63c8c8b6812f115a1f643dd8806a2db22a4812801d110e09148b6515b8c7604e40e751758e5a1ccc8c088b322aa1cfc39e84310866247c8ba876922b641428a2cebf1dad456e32c88411162085410b8ff0a2eb41cc07e807f22e202fa87ec72d0e66460445991550e7a1cfc45f84350866247c21b877122b203f403f90fd017e45d48ad8847110d456e21b843522b622a403f80fd0df622f43e887cd100a1f64456806501e642946fb8d93048204cc7689145012e22c28acd0730ac622a47919158a3031cfc39988bf0866247c21b8419082223148c087670df645cc45e9189100243648b188b10352079c04780971da2022486e5189923e211c4435187a30a42ec7318604a30b3c8c27191591151460e0448ed0a303198c20888c5082e106445f8433123e460445687bb100e20243e890631e4a3b9c8638fb102623b5403d808903823b4432c88b1040e0fcc04b81e69eab3d544585181917e1f644438845100d45fe0c888aca2fb0f9c205517b8efa157c2b18ea3203545e6103823aa2ef091c14f51758cc6073a8b9c207041e23144588825114145c632c86630cce22c47d881db047145be7338ed6a2db1f5c45e516b8a7e40728b4c74b0ef9459e7668ed6a2cb1ed483151639f9e11744524e4d9c9a40728b0c8ad0b42138c85d5145a28a3f6c32b85d90996457e07e807f0171457680a8da31f61456e37d88bd00ba456637d90a522af091445e51558a7214fc76951538b52165c83151518362046c863514f895222a28a6c2170d4622c28a5c5a50b3e408a8a4c283228f0a2446351458c9e22ba8a1c1030afe22aa8a0c40f08d144fe45789390c8142ee30088ac9f0b22b42ed86089e2f22ac2b290731e5a22a409781d89ee715ec2bf82349e0f1bec45f4f1d819a3b42786c8bb025e22a426487c10db93ca626384cb099222ec03f80ff05fe02e2792c1a90cb222c278acf1514453c6678c8f219e423c947878f2f1e1236147858f291e1a3c6c4c2897f1e3a2a1453a8f811e4f02ac5004f259e4a3c4c78e8a851e4e288a792cf1d150e3e345428f2514b13c5678a8f111f02289278acf151e3626147868f291e1636147848f2f1e22281a78dcf1b1e0e3dc44a389451ee6255c46989589e3b3c7478b8f83146a28cc7c28a4d11fa293a89ed13d116642ec45a8bb9041e2eda89ed13d118a2ee434f8bb6a1772ee485d8bb6a27b2ee485c8bb6a277320c7748c84a273338c7778ce4a26f33e445f87bd19ed44d66808ef31a0544c66a68d4f226244ce43188b2a263353c84c8d4ca25f34c440b8d32a25b34ec7e78d3ca25706a40e95129839e22ba893d0bd1165449645f87b9101d448e0a38141118d44865f586b717d9447e26188c8a23b024c04a88c6a237187c80e51199dda3b4a88bc61b036e22c288acd611ac5444e10088b2a1fb01fc87e5111916a11f411a510f827e04ec463510d84c6231a845c2c72115442e1d88ed4a2133b644645107917e1eec8785105953a04cc54f51039562172c55951018b8e232287fc8bf0f7a43c287ec03d017143ee25288a8a1f309ec46b8faaa1ef097c46350f59e1a3ca2879cc7317ee3e946078c51184a30ea878c80d117d4386455805b21c143be45188c4a1db22bc0d490aaa1d722bc09090c6a1d32fac3608beca1cf300c602825b04ce231a850d0a1117d43960d48f58a1c70174870c08b20d9437e45288c4a1bb090416d50db918a227c49e88a4a1b3231441288a4a1af202c45f50d5841a083c85bc89f118942ee85d90b6a1a70f441e58880a1a31bfc3bc50cf8d221a5445981a9116143361a083451da1432e458892f0c9943262f585db115a06940c950c783aa22ba859c1072166401c84dd09b012e02ea862c7570ef9))) (q (q (ReplayFast.packedGroup 6 0x2d245b24d8195ee36027cbcaf91b0144de57c91369e333c6456f4f8d9e322b72789cf131f193e0e7c18f8c9f133c4c7c451f39f063e2287ad0f5143d3c2e7858a1ea3a33c2c8e851f19abe358a7bac9571ee9468e4ab91a2a35725648d151d9a3b2344289cd1391a1d46e68dc91aaa39b46e466651dfa372331a89dd13b23bd472e89d8cc2a35744ec66451dfa3be33128f2d1df19813c2e7858a069e1f3c2c78750f59e1643d28d3cd4b234d473e6a491cea263351c8984f019a4e3c02782cd251e093c0e6918f02a363336c8d8513d99b246c28dbcc79236d478e63b91b69dc7316c77151bd98b23b8a7d3cc571f4d46ee62a8fa69f4b314c7d251a998a23e927d1cc4f1f4540fe6268fa29f43312c7d05031a06230227bdcf7b17e540c67bd8bee9deb2f6c77a503b97b23bd277fcbd71dfd40e65ea8efe9dfb2f4c77e4efb97a23bea77ccbcf1df540ae8158ef89def2f2c77c4f7b9ef63bda815cf7b179946fe5d391be9fff2e948df51c197464702814cba12381470e5cf91c2a04f2e748e151e79736479a8f4cb9923cd476e8ed91e8a3c32e548f44f7b9ef647828edcf7b172d47165bf91c4a3bb2df48e251c796f6471a8dacb79238d47265bb91c8a3672dd48e451ed96e647b28f7cb7123d940be81791eea3d72db48f74f7b9ef647aa817cb6f1ef73dec5a8503d96aa3dee7bd8b36a06f3dec59d4d819622360289bcb131b013e7e5878f9ea3af2c347cf4f9d96163e728d7cb091f393e6e5838f9a9f332c147cd5135a26a3e628facb011f313dee7bd91f4a26b2c0c7bdcf7b15c947565748f7b9ef62b2a8d6cacf1ef73dec55a512f95723dee7bd8aa0a3a73dec5524f9595063e527c9ca811f253e4653f8f92a34b46947c84f8f94f63e427bdcf7b1f1d46967bd8a7c9f1b296c7c64f8994b23e327c5ca571f1544b68968f889f0f294c7c44f7b9ef63e1a896ca551ef73dec51b4f159ef628ea787cf0f1e293e067c08f149ef73dec50e51d194423dee7bd8a04a1eb3dec5044f1b9e3643d28fbd1f721e93ea66b38fa89eeb25147ba51a3928e3dd2780cf0123453c1678291d09e073c0c8964f019e024692782cf0523a53c0e781912ea36346c48d651d9a3b2475289cd139226946c68d891aea3b347648eb5139a27244da8d8d1b1206d47668ec903ca27344e481751b199c246c28ecccdf23b144e666e9138a36f46dc8d951b9a37246d289dd13b23b9477e8ef91daa36f46dc81351b9a37240a289dd13b1ffd477e8ef902aa36f46dc65251b9a372328a89dd13b1941477e8ef8c9ea36f46dc81c51b9a37240ea89dd13b2061477e8ef903ea36f32048db51b998fe46e289dcc7d2275477e63d91de9def2f2477b51bfa37e46a28e0d1c12375470e8e191bca3cf479c8f151e9a3d244f28f0d1e1172647928f5cb6b23d536066c091aa9f3f3e7c8e54f9d9f3a47327cdcf9b23e13e667cc91f2a3eb47d457f8f969f1f29e47c74f8794a23e1a785cf0b1e5d3dee7bd8f7e9e173c2c7844f7b9ef63df2785cf0b1b093dee7bd89bf1ef2260c7bb4f759eea3dc44ad5133a13244ca956cd651ace3ea283dc38720f545ee8bd88aaa557201c45f5171a2e222fa7fbcff7117d486690c88aca317144c8c552a9a25622ba8cac7d9232942ae85588aea0cb419445a5003a00622b27a0c6ff1e814a9e796851ca54b43641ca4f619c063d82951c809117d387e70f88c4a5433bb418e529f9dca01da94eced900594a6e76d8054a5333bcc1d35297840622ca94ac1fd11654a4e23288c4a5231a344594ee19dc21852947c60911594a3630388aca517180c45652898c0a22b2943c80f117d3b7e76f8572a50b1a0c45952838d0a22ca940c687116549fe15288bca4fb063c456527b84f622ea93cc89d118949de2b288aaa4eb1a2c45952738c9a22c2938c561115549be76d84d8a4db3bb43a4526b9dce164a934cee50a153cae0488f2aa4cf3bc43d352659dd61ca2931c6df1175498676c84bea4bf3b7c07c525d9dd60bb292dc467118949660fd88b2a4af118c4624f659f9e3d9292ac6e11175494e7778798a4a3129c454524f83a222ba7b6cfcf1ed93b7676e806aa49b064c456524b846e22d2924c1951159491e0c688aca48b08f445a5243847622d2920c235116948fe11c88b4a47b158c455523b8abe22aa91cc567115548de25688a8a46b12ac45452338c8222ba918c0ef115548be15188bca45b3ba416d522b855222f2914c2a71179489e00f88a8a44b007445452239dba13e2910c6dd1175487e36d88baa2df3b348b74fb582e23ed290ec1af0c4a22c290dc8b31cce39a43455219825e06326ffc8ad22fe06340b581651bfe3b5290bc87f111a1e0290ac8af2186431c768811b02ee3b5414383a6a42739d4908c7e91191483e37488bca41b020c01a80b89f8b42647e288b2a417205443e4e319c5238c42ec5209917e459440487d520c5481e04780971da1459645f880722ca202a902cee90e2d480e103821511662164462507b91620e34200907b03d1480688b81a90c8147fe103821511663cec46251fd8fde1fc446451fb917e1bfc3df8806a2df3afc8b751f9902e21f278dcf1b130d47de78d8984a3eb2c9459351f3964a2ca28f8cb25165547be5c08b84a3db2e045c351eb97022e0a8f4cba91759479e5d48baea3cb2ea45d5513da27a) (ReplayFast.packedGroup 6 0x4e0642388ab0ef21dfc45693311152204c40b86591162198c4579129217a431c79680b100f6022405788b303564ccc91d854122aa3c8c2728eeb0eaa491c45e88bf1da24a841d683b30526423c9b88ed52026382c833537f915a1f5c3ed88bd248e01848a1851511514df64558ed322aa143483f537b8f7622fa9bcd2031101443e10688b2a6e722b49a988b3117604848a3937300ae239c926816b02c640dc0b09377118e443c6c18e0320154dde45d82b724f6419c12c8e031f854dd68aa9332a6e722b409088b326a64d2645d88ad228e015c473924d02d6058c81b8161203e443c7e182b72691451e45692472492400c1d9816902c6451c76a53718e6e43428a3c8bb206e443493d829720153ee64568fb9117d426e8448093012a22f40309311006a091415b909b228e42527f1c0651fc622f29b7c0bf11be0302820c09705e602fa7f1c07f102e205479e8fe303b6411c06088df20814db6839901d035e3cc27dcc065030605e445e8fb926d71bec86e53699d2e1dfa9a0c8b303524d0485e536791161dfa9a5c8ab1da64d6c9a55365810604bc7ac5363a64616649978f58a6c3303c77e8bf6a6bf081c459535d892649a29add15511663b4c0d4853b21094d662a1853b1da54d5e01888c6a6ab3bbc8cc4ff5915200d412280611fe94d4e45981b102ca444a9a8c8bf0dea1df473f9286a69f1f343e88fdaa69b40940c1906ca697143491c5349a21a49ea998c815115e020c99853479156143426d9238a68b49144849240a6874734957534182ee444a99fd31323994cf661f93289f7f22cc45790c72226046c0988fbea65322f4624933926514cee26088c89e4f4bac9598f2712fd4ce65f5824717d94cde571816d15c14cd645f870322c54cce40a88af24ee41cc79688a9266304bc812532f810622a2996cea31da544062e09100a6571c146fa922ea6532fd48dd8c1118ea30947b88c3b227a4c9e8d48cd518e6477a918c8ab218248c280fc243203d36767aa90871afa367446353258bda17ac76b53238b5604cc4575321848248b287cd0f911754c7e45584e30a2248ea98ec6f50ef14c6e7ef877e9e1f3e247878a4ca63302cc81153179a2e34541e283c3118d4c56599911716693c3e7c48f0f149e4bac0728a32a627345c8268d14a13f2acc0a28ab0a21b09648864dd3917649ec833825d1ba53f7e3a88fdea00b401484f4e0f8b3216b48314fed82363fb47078ed4a2b748ec8ad90ba9fdb046c7f68f50a62322f4030907ca60b4a3c7c29304a61f28d40658a329cc730141328c029c2f421c70b9018a0fb41f445e4e659cca398c93a51738b4616548b95123a24643c27f0ce4f1fc1369e6d38feca5f33c8c97c530d83563d6297fc1ab218d414e2749052a5db3b5c831882121dd378e6f19018a06f0e441c58ed4a34b345c3f98d149e37474c78d8f8b1f222a9c8d28f9315a244bc7cc91f31f2a2aa455f8ad71e423e345628ad91f2e2bcc8eb8f09206e2bbc8d78b4716864bb45af8b5b16ae3ffc8e391c923da40ec814902723d2361481c8efd1df22fec5fb8bf51826303c6058c29184a30848de8c41187a4bfa985ce6b092239bc245919323fa3b82891c9431fc9443e88791231da94c2676c88c6a60f1b3c36688c8a60b178476b530391663ed493a5301982a30447bb8c29184a30fc61d92ffa3764bf68d48c7518e63dc48ef8cd522794bee79185fd24f9374e6e98ed0a5f317f492352f7807222a297ac6fb25553e867d08c6ea5e7307c61c52f1983e30d277bcbf1180d3dee7bd8c0c9df72fc460651e1a3c23bea8edd1db1ded4bbe8f08ef6a3db2d4c8f651eb96a647aa89ad135167147d68fa8b38a5db44d459f4f0ba3ea2cfa8d6d1ad15cd4ad65668ae6a25b46b4576512f959a2bb281ecaa3156d3e4e5518abc9f0f3e1c7c94f8f9f0e3e3a818d0311ef73dec815d02b23b7476c817d02f207a40de81b9135a26a47568ea91ada35a474e8e9912ea2f742b48bd51d3a3a646968d28f15225945e68bc88b49e373c6c95a51f7a3ee3c2a958d1f725613c3e8fb8f0e9f1347dc7c452eba3ee4ad2818d1f720613dee8fb8f7aa05747dc81551dba3ee476a817d1f7205d40f68fb903ca06f47dc81b5135a3ee44d28ead1f723a946b68fb91aca25f47dc89751d3a3ee474a8d2d1f7234944b68fb912ca1eb47dc87a51d1a3ee474278ad1f71e294ba63578836a5cf1abc3ff52e58eca1d8a971c7650a954b863b2852ea5bf1ff43fd52dd8ffa1b2a96dc7fd0be14b66438886ea5af088c19f52d584460e5a969c22306ad4b4611183e0a59f0d5419e52cd86aa0282965c355008d4b261e3826aa58f0f1c0a952c5878e0112961c3c700254b061fc83f6a57f0fe404f52bd8852004295dc42907b54ae6436862ca56f109c2124f13884e0362787cf0f1e253e267878f88a56b3c3c51e4f819f023e22959cf8114794ac67c092b0a1eb43d451c51d1a3a228e2785cf0b14714ac67858a3e9e2b3c2c78a51a7a34e3572957d1a71ab53c0668f8f00a39b347478051b1a362344a89ed13d1a2546de8db91cc9ee346dc66551e3a3c6332a771cc451dc546f662291bc9eef310c8de4f79983230b26c2cc17185946fe60c8c2e9deb3bd4600503ba0762ffa8e2d1c5237d47768ee91be9fff47147ff4f7da3ba3ffa784cb4b16c53dfe5a48b629e5f)) (q (ReplayFast.packedGroup 6 0x1fc03d8f2d26ca22a40b5817902f642146c5934126a622d445f81a3034e24d46dc923f1b7611d44628feb2472139445e92bb11763d84264909521464e4c845901921ba3f943e890630b323ca295dc8bd11620afc6c190a31c2e380c76a4feb9162034429d80d50a8642bc8039207210e406470b80bb1f9e377c76a8d7b10a6380c6fe88c71fd63eac15d88ba9b77198c4578659116222cc0d4911302ee3d64044807f00f63cb49b288a902d605e40bd90851b164d049a988bf0346069c49a9371117636ec462847f09064aec7a78eef1c0642943be8779215a43747f291691cfe22643ac873310823f5c9a5908320c61fc49ad934709be360c2cc88c91e4e40642e785d89b7722c46dd923909ca360c8438e1707de3b547688e031bea42526c1c8bd012a024c9c988c7056e48ba6ddc8b101aa42bc9038dba9b73041c07d80b1015e028c9b890191c2e3b547018dfd2016419c6dc8d83118d397e45888b526f2397c45f4db590b2220272fc8af115a22d492280fd020e4dc445d939110fa1f6c3eb88bd1fea41cc704ce0d10a61dfc3bc8e9722aa145c90291430d8a4292706c72d0e6645529c8c10501f6041c07e88b1115e22b4459935303524214889936502d2058c0b588a927064e449a68ed502620f5c7018dfd1c023d649238f2d016202bc0518f232016421c91c8ddf215d4d3645d88b11c2e443404a80ab015a231c9a6927b1c1a38247a8534d857a0adc3bc90ad22d222f439984e526953fb6396931aa72322b445788b1116606a49b288a9222605ac0b18169210a4d4c07e93911fda3d6479680a32472385c79184e51daa491c1d988bc9fdb22c40d481311fda3b540568e16a723231445988af116206a4889816b02c605a484293531176035406990091fda3d6404480a3215e36ee1f790869fdb231445881a91176041407d81311fda3b541f68e17221a3d5492b8d9d015638346dd927aa70722bc45888b303523efc9c18fb09f03198c45788ad116a3e049c888ab01fa01fc9a65391916a4cc44548811107a205c32c88b1126a198c9c882152406085c83588c51cbe3fc29c8c8b5272236d491f4f298b7e17629cdc1af03524a0a82fd0630b32417a9cbc4c90bb14db60d781a92039417e8b785e9270d36d632c88b10cc622bc40b9341272222fc0d181a7266222a44098811108e20f449a8db5118a216479d9083117a417c099818326da3cb403f92770a6a4e5c7f890df0d36418c400939aa6db22bc09988bf0f9a1f6c4628859266222a44098811102e3cf40d681af03524db43bf8ff121be1a7434d906310024e6c83992831e52498e8b785d8a7371fbc29e8f270bb216f482e922389be488a9b6c8af026622f446288bf272e41cc9b6928301e622647f2908f214648bc6fa939b1176132435d85d924c6399c7628ed6a7374dbc804932127254e5e46285391fbd417e46286591162198c4578935225242f48638f2d00f601fc04481af247649dc82f84df0a6a45547758ed1272e437c8318f2723fa16649ccc5bd0bb14e5e29a8541118a1d743af92a12726497c8a48ed920ba4e568fe869b21dd36d632c88b10cc622bc9a088bf0346069c23a877f0ef24dc437d8705117622f46da811b0262060c0c2922f214a09049c9936f0382421c70b845107de3b547799214a72702540499149240d36d637d88bd0cb222c433188af22523cb403d807f011249dc29c854122aa3f7c77587551da236d495083ed24ae384c8168095012645229c8c8bf1026211c40b86591162198c45780fd020e089411793410efe4ccc3bc93710a7215048aa86fb0e0a22ec7ef8eeb0eaa23147d7925b07da36d408d81310306061476a8e21245d36d637d88bd0cb222c433188af2252431c796807b011206ac8a18ed125420a1c76a83b3048642927c0c8ad266222a441e86591162198c4578935116a3e0492092451212480c10b906b1fe236d4455807f1fc641b26dac8b5248a490448488c5115a4cc44548811102e397a9c5d2811cda407272fc8b5040e22cc10b9203115e4db472f853d117e418c2cc921b270f1764793c4c5098247f27c0c813108e196445888ad116a03f408388ab26663e0410a8207118a22cc9c2c53926353e0642388b5020e03f4455877f115a198c32c93331d4622bc9c0813102361de46678a4d193a204c40b8ac9220a3c847c68b6911622d3c53b8afd1a8a3ea45e38d5726b63bac3a88e991d2a1d5446291151406301465e92af1f0222fc6908f9526e21bec3828aa91176307445e8c4918d62b1499c8ad91f2e4e142a08a331e4e3e2c7c88aa715822b5457a91d71e124e1c5c78f7d207636149c588e7228605fc6858f2d15c23cf457781ad035e46bc59a8b4716822d7c5ad91b5236640a481390391dfa2fec5fb8c13181e30a461291bd188246ec63a8f711b6a30ec8d48c7323be33548d891cd271f345c8cc8d149b6b30cc618828b052a40249168ed0a717198c4578659117e1bec45e88ad020a03ec40b938b1e7a430c0518db51c2e4e361d68ed4a71722fc37d88bd118a22b432c88b10cc622bc0d68db5075a1f6c76a83ed24ae46648835389a32649aa6dac6fb117a1c1446288b1214a45fc91782411c4e3b4476a83ed24ae384c6da902d012a45229c3c8b103523cf410280a302d6385c76a5385916606a479e9085011242ba9c1c0a31c2d) (ReplayFast.packedGroup 6 0x2aec5ad8ad123662bac8138f991dfa2cf45fb8b57181e47bc61291e918823be49948c33050a30c2915c1ab115a22f47fa870527564b8479490a5245e410c9b78243048e3d0c0e0920524fa3b4c7138ed51de23b5c2cc8e35892649aa974c8011d7639e43c086a51d2e1ab49748f6ca62322fc3dd8f81270222b445788b5021243846dd92451166196491f8475110221f484187db0fa2426c4298fcf193a35146ab8fa910b244549578d0b189222f442f886116d22e3c2ba8579199e34840d181a7159244147908f8d169e29d457e8bc725be345c7a98fe5239a22ec60e876b0e0a1bd47fa9339262232fc6359239035a06bc59a8e350a9a150429e85510cfa28cc5268ae323e636047ca8f7f15523df4562903b15b22bcc8eb8b4516be46d4814903917f63de491591551dd63a7c74d8a03180a4acc6098f8b18523e448de8aa715822b5457791af16822d6c8d990271dfa2fdc6078c25188246ec63a8f71227a33548ef8c73235230ec6198c3105160a1414890091da2022405f8f330126231a915cae318d63f3c64e8d0b189222f45648a1b1dd24814362922b272628048218f4315663b8446484c1130217642cc849f1dae468c7608c051e3538d60d788ad117a3fd437a870511661eec948933b1dae20a49d592e11e5242949b7824303823ed493e52e19e46019493853ab8a1a145c769533b8b32399c2f485e72676176291cc8bd115e421c7a8808f012a024c7948f4300ae060c4638f591e5a022405393a9240e4e4c2a0834925414b7e7e788011d761e047fb8e971cfe3db4419883525be4b943b08457069a0d443fc8e752472397e45991551cbe3b4a84dcd451aae3ea44598859222a4abc6858c49117a217c43088b5021243845c788af115a36ec91f84750aea15e466792451a42068c0d39105169e1eec5648a7515fa2f1c50d90470ee21cdc39687691c1a1ccc64d8c6d1fca22ec60e8ed3197e28d47fa9339213614349d5866d0cde39e457186a50d564b8490891a324d202642968a0126de130471a8e3700fe260455985d9180a29342cc8f1b267d4846249848f0912484476b535d9dca22f44578ff527523d0c75f935d20314eae77288ad117a22bc7fa88b30f763f9c9d481af25224eac03f8089038207149388f23274e49f405d8fb50486407c13a90a2a75702e405f8fe9013217649348599091e12249098ed6a75322f445793a500fe02249388f23274e421c80c8e1701760fbc2298d7b1fd23b442ec932325f6431c6d2814f02ae4b447a78e03212a37d492f9148a74f22f49c98f29121642529d2c8af01723d647f481330bb13f9e4598ebf22de3b5c72fc62925214e0645a8f81021222bc45688bf21c236ec91f92450f7623149c081a926ca22a4440885926a6444c842817702f605e46c58f590112397c3e885ad21ba3f9c92988bd0d8e423c8514e5f918a215445781a926ca22a40d181a70f76397c7e78825104222248438f551dae448c6c18f4326c63ef69cb88ba9cbf068c0d387bb0212397c3eb92f4a6bb3b5c04c935c9cbf1eec4298659208e1dd439b847f1176121c6c192c72032385c05d8d7b1e86053a7b0cf6121294e0646288b310b222029c5c8c5203a4a0473692ec9b7722d46dd82150cb222c26ddcdbb0cb222c26ddc8b526f24cc46dd4fb9840e22cc90188c5229a1eec3e68fb9104620848aa938b1dad3ee61039203118a45348358ff11cb63ee26ddc8a91022081c90188c5229a1eec41e906b1fe2396c7dcd06324363994459905f0bb24a0429e8f26a1c322bc455807f20da43847dc9244a1c322ac457807f20da3ee487086591161438645788ab00fe41b445690e111523f8c6dd5195a4064de49b68f3c9c13231429c8e0922a9403e7048ed29f033e0445f900f232a4e0433188aea70322d445681a502424e049bf920aa70322d445681a5248a1eec32c88ad024222d408380fd034a4e0472f5195916a465440a865126f222c28cac8b5232a19644584fe19d463f8284bccbd197e0d0c1a38ed09f931ad49075195915a22bc09081a5240646547e48f3910fd3f267919379204a3cb491d519580fe46548128882a01f22b445a81a5115603f49209245121223148c88659116136ce6d98da9043e3d7c8078220a32322ac07e81a52406081c4599191102a3f2484b87d70fa2465445e81211f7a01948368f2d227e187476b9063104241aa8c8c8ab115e048403f90e120da3d64454806503b622f49b780bf018222ec82387b90df21ad48c853a38a1e146c7f6901aa74341cc91e88a91e463cd29c2c8591102211c4099385266538267ef88231fe13e0645a86630cb222bc4588f811c1222ac07e807f20da3ee445788b5115603f403f906d1b7622fa9cfca1b193602e478d939d9fd226026ddc8b501fa491490188ad00ca22f43eb88849c133e0432c88b1116a4de44568663126a19647c08e5f115e38246dd53479cd24a0a794c8bd245e428c12093929c1322d445f81a3034e22c4440887d10b2420c3ed88c5117a4aec91f847526e222ec7fa8e0920e601fc032936f01e602540498f29048236de84a90a31b1a36dc4634f299b06031c90352bb918a22fc45880fd020e08bc9b888bb1fea41cc70688530efe3f3c74b8faf22aa0d441a692399dd23fae7689207035a421a6ddc663115e196445888b30352444c0bb8f590112)))) (q (q (q (ReplayFast.packedGroup 6 0x46464108852a747215c9d14fbda29a23127c0c8b5115a3e040848fbd034a49049228909232220547e990c8a23314ac88c8ed0a32322d44568fbd1f0222fc08481a52482491448491910cb222c2864c8c5116621644405191915e0484462914d2406081c8c888b31102205c408881321d606bc9b6927522aa47fc41187db20d643248314fbd8cc63ef432c88b09f7b3ef487091fb1175438645a88bf1f02042487088af115a36ec91f92452702205c9a08fbd21ba1bec0d181a71ec221fc42f86591c8e06a485e81852471391e45f87bb115a22d44578f81021243846dd92452702204499888a9102e4d047de923f1ec211d443f885f0cb2218486e876b197e1dc464e8f3b0aea333c37d88bd211e43c473d8e471a1a204c0d181a7178e4ea40c4817b030a0eb41d99025218e3cb403d8089035606bc76a91991de20fb476b92570b324cec97392911cbe153c2a08eeb1da237b41a4834b2452091c87d92511fd2125c94d88c7221a02540a5929ca5cf39e435287f925ce1ab29d4cb8f0f7622b44089331115222bc40b934110be19645b48d451aae3ea488a92af0dfe307445e9339211e31ac6248e7b1026348456491051e423e345a78a7515fa4ea47b28f2d00f601fc04481ab035e07045268b352096150433e915514662b8c77591f31b023b447ca8f7f24564a845548f7d14023a7c562903b25662b647c58af31f22475c5538b4515822d7c56a91b5205240e45fd8f791eee4c5c93e90a5245e389c1218ded1daa46649a3c3ed24ad4c5e456805721e6473468a93170fee3b6482e504b917a423c73d88ad25c249f48528f29245e389c1218ed51f6a3bc41f692911dae412c73c859923263d0c9354f61916a22bc084924526823cec462509588ea23127dec8ad116a22bc9c093311152204440b8f81021222fc8708dbb248a068c0d3923f0f76420c3ed87cd0cb222f47de81a9217a3cf4099818301123d9445d84c9108e17647a19019272648bc84a908f1b053d9691c8f649f7b22fc3e688b5115e3e0408488ad21c236ec9229083270221d440b9341266222a440988110346069c91f87bb1f7a11d42bc85751ec222ec26487370dfe3d4c3c092211cfe3a5475e91551dae166499d93470bb13d8645a8f81021222fc87088af115a36ec91f9245034e068c9c090831f7a11d42bc8ccf171e19645b487db1a16312445e87cd10ea205c9a088131022348456491051e423e345a787bb14ea2bf46a28fa9178e355c99c9239035a06ac0d78847166a32749d48f2d00fe02240e08a4d1ec215048aa8a331dd647cc7688f9515522b1456c8f971efe3df4988903b1a2e3d4c7f28c1d0ed61c1437a8cbf18d64a8450092b31f163e445538ac115aa2bd48eb8b4516be46d4814903917f63de49158f771d3e452487991cd255e445441e9308a2931c1445e88ad24fa42949178e27048645247da8ed524ea0fb40a5904aa1e74ce457e88ad00ae05e48738ae118262bbc61491af187e2d048dd8b5b18ea3dc48d9913d204e335477e90f323bd3a7e1a5925ea45730cc1458c30a54322f404a80931e524e4c02b92a10692231a984c54108b6229c950869b27260a24141905d24be4c22988c54110021e0473f875525420a24141939324be231c76c905d1cf239d493a4f61917a22b49cd92e124fa4e9c7da8243203e428c13a827301754ea645e8817204a4dbc0c193a705f64c8291cc8bd102e22bc79e90c7011204c40c193a7210e385c97ac3ef08a248527dec8af102e3ef49a04d838d76487a7dec6590f9a1f6c43a87bb0af215d47de8fe5107a4b027dec8c5266222a440888af0f761fbc3f8906320be464c2cc935d035e39a47b28fbca6bb4a0c84dd26b0b7a4172960c8010ed6437a7b2c811102e22bc79e90c7011204cc0c193a7210e406470b8f430bb23fa405d82f305fe3d9423f92c109094e0645688b5115e3e0408488bf21c236ec92281a3034e1eec9c0909b03524d949ae93532682444c842817702f605e40b581691eb201ec0448d8321ba4bd48fd87710e0a22ec4298f290cb23f3c8434d838f76420c32c8d8311794d7645a88ad1f0222fc08490e11b7622bc9229381247e11d484d888103524d9445481a3034e1eec340886110be19ec32c887d21061f6c3e8935d10a63f3c7a88f43247222ec26486ff0bb216647fb52399f9e3d447a190870126025404788bd115e4d9445487bb24721c1415b8781118e3a5c02b93ab274e0bec9d4535d915e4d9445490470ee21cdc39687331fca22ec9d5935d1da5360e6c188531f9e421c9d393931ec1360e82387371176360c05d8031117a421c70b83ef1daa3b4470180cf2292425284dcf81116a042445f90e1115e22b46dd923f270211d42ba8ccf248a34840d181a7220a2d3c3dd8ac914ea2bf46a28fa9178e355c4598b8f0cb2220443e8b6910b2218442f90830fb61f4488a88bd255e426c64e88531f9e4c44338866d0cde28d459a8ae325d2345c7a98fe5239a22ec60e876b0e0a3fd465f9239245620a474f8e9b1dae280c602859925663e0c7ca8aa91e66410c9b78f431e5a01fc2ec926b093249c2799cc491e423e346c08f7f1efa22f499c903b1b0a2b1456c8af323ae2d145af91b5205240e45fd8c13185246f46358d0b012a024c0ee8f291562019402b8abf149a231c56a8f8b15de3e448d78aa71682) (ReplayFast.packedGroup 6 0x396e7da8ae315d63e6459e8b5723de47a477c9329239a34549898ff79dce46627f3cdcf023604c40e49199268d41be458920720dd4d1e6e38de5268e48529d2d3651152220445888ab1c0a3d647d88dc51bca046c0988f4f07ba4b1c9d290c91f9e421c7a89257012a3d0c709814ea74b15e42ba8861117e1eec823872d1c1a1dc405f93a51c7a4eac7f280991cee48447f3866d24d13aee45888ab117a1eec9b888bb1fea41cc70690c90ef21dfc7e782c31d2e4eac8aa923b22863ba490286c50946128493f85d927263d0c816506fa10e0fbc76853ad916a22fc3eb88bd0f761f443e680fd00fe4eb41968325066619644589207017e4dbc060904711763fa48648f5320de1bfc7e78ebb1fee1e0490f9087205a396c74b8e7f035a3d0c7b691970bb220cc41a859925ba4b947a38e830ec1438687087d9117d38167ac8fb11c0a373484850e1918a3eec7c088b5115a4eb46da8dd721c219643318db9916622c40d490851bd6444c0b58169117e068c082810702124d4c9a08db91bf9438646288ad1bae3e047dd93ad21c223144408857116a041c07d8109115636d445988ad0352377c41290c90e5a1ccc789935b274649da6efc8c5115622d43318dde9e2722cc4559113210a05a46f58dfd1b9e01ec19b83391e26035c760c5431d8137f67d88f591b9a04c4848c33721223d3a6efc107021236d49c89371117d375e7c08fbb275a22d492281a3034e196445f87cd0fa2198c6da88b3116206a48428deb222605ac0bb88bf0f764d4c9a08f5926ca373403d88a9240e3b448438e1720323f3c6eb8ddf1daa3d0c86480bb1bfa380c7f48d7b0bb2053c2cc815702aa3b5c83192d725963f9493383370086422c36c8faaa75b22d407e807f117e420c32c87bb117a22c419683250666481c05f936f208e22ec86486ff0f02224c7f24fbb9f764eb2705d0671c163b526cdc1a5115a1f6445f4fbb916a085432c88b0a75b23149d688af102a3f4c459885911014eb64628f81275a3eec6cd8817102a20444098f171e7622cc7dc8fdd1e5a373c04188a92766138c43f927110ae3b0479985a12516431a9d9c8ad118a3c5c0908f3b1166205440b8f25218d3f7678b8815102e408c09093a911593ee678b8815102e01fc8118121275222b278bc813102a205c45a88c5229a21d478b8fb91e5a020c4548fdd27621f6445f53b1915a069409090c703de49349d7c7db117d3f764598e09203a49c490e84e31fba431a7dcc815102e408c09088ad0fb222fa78bc8b501d63ce445f5091a59e0f7a7b0d1a31e353eee9d68fbb115601fc45a9025024222b445f87d9025a3cf407e88c51ec2216445981f121223c8c85d4f61915601fc8128121115a1f6443f4fbb915622d47dd93ac9f9322f437b8fc89f7701fc07e8fbb118a432441288b1240622029d6c8b51f024eb48ff865911614eb69d68d9b102e204440988751ec219644584f619ec222d28cac1ad21853d8610388b3118a45347048f61232a4db445680e901063c5c4548fb9117d366e45a93790cb222c29d6d3ad0cb222c29d6d3ad115601fc45a8d9b1e7a03f40ed936f23f622ea799c8591e4a22ca6cdc8852406196445853ad915601fc45a80fd118a453445f87d70f9a1f4445e832d064a23941999091275a204c43a8f3d1e4a366c9c588b31da215142a38f329fc7196445853ad917e1eec03f80fd118a4eb4903936f017e22ec82386ff21921e044498fe4a67f22b403f88b5204a04c479e8811267e22a407e88c5229a22cc90e92751f6a45fc7f1865911614eb632c88b0a67f22b402d92189c9f0ccc9034ef39e863bcc80252e3a3de47a477c539da73a25fa97ecefb184e31048dd8ef7184630f497e4e3da08e1ccc05f8ed31dda481a8fcc8b5117e49140d293a923f221f443f920b218e204440990251e5a01fc04480831cbe22a42ba84e321764a24938859d1c7a19f47678ea51dae22cc3d48fb3217a06d476090f11ede1fac75d916f10e64b6497186a90a921a9c7279272a33b1f6445f4feda756145c7f6528b916604840e0928b24b205d48ce919e9d8342bc29d8f339dd63b4a8cecef123394ea60968129275242ea887c813229a4c6c41d8e0d221e3f5a74dc57911914c265018f1aa29324ec42953118d724812950d0090171423e02b8059118d4a7642c8882a3e732f43ad8cbe9c6b189c71a4f819f0219644584f819f0247cc40b8815115e4c5c45f929d0fb2423c95053178b424cbc8a5508f8fb21eec8b188b5102a22bc408908f021203f479f91fb0e0a21fc72f88bd1176409479e8da3035222cc7b290bb251e45849828f230cfa22a47789159048a04dc70d8ed49ecb205445793331fea19f47b2508fa48a1f6482587bb22c62054457881110fe4acc8b09055115222f4041908f204a3cf46d18137035222cc9828ef11daa47ec45d907d048a386e70d9228a5672054457881726824cc40c388a92046138c796807f0c1619f493852a1916a22ac07e807f248a41b48a5904aa3e722fc7c087d910f9412e791818b21754a7645f8f81253a19644584f6589c6182a94ec8b50fb2480c43f5239a47248f272fc8ab1e5a020c91d93a989c622a291cc5f52505391e41191549ec3085c1039203232a4a04796807f0bea49c29c0c659116136ee7ef8ff0a1c3196445850c9926a214a9b3c84126cd)) (q (ReplayFast.packedGroup 6 0x19646dcc109115622b46dc9390a57722b43eb88bd020e04249b888bb1fea041445587bb0fa21f343ed8db5110241cc4308e0d21921de43bf8fcf0cb20b0c74b92bb1d764eac9ad91431dd24814362917f24fe36c46f392072059375e7c08fbb21c222b49d688b5248a48fc32c84751bae198c45888b3035242146f593411c0a373403d906e9baf3e047dd88b521c222b49d688ab248a1964440923f08ea22c40d381a31bae22fc3eb88bd0fa21f343ed88611d7615d42bc8663274a19ec0d4868126ca22a47028f2d1b9e01ec970927120de37946f58de7040a05940b4816b02ee42f46c490c91f9e421c7a892570126025470988c71daa36f4701927e9b1322c445e88bf0f76411c39687370e661dc445d8ed31fca362493480991c2e3a7c05d8ed50062090c46382b724fd362645f9211093a12646c44e059c0a3d646f5817704094e965c790e1116a3eec91f84751f0222b49d688ab117e1f6c3eb87cd0fa249140d181a70cb222044308ebb0aea35146ab8fa91bae445495788b1149a22f43dd8d21220a2d3c9d281ab035a06bc59a8e3d1e5a373c04181c1038a22a49948c9d21923f3c9748d171ea63f948e688bb05861dac65f8e07066e481c804833b205a02ec9638f431fd200c472d4e07978e2da457e8ac91e423e349ce8f8914ea3e545548ac515b23e5c7bf8f7d117a22ec99c903b18d6307445a923f08ea333c45888ad248a069c0d18c491a1637946f58de72456495c51992eb1f163e445538ac115aa2bd48eb8b4516be46d4814903917f63de47bb8e071d3e40b48798e1324fa49fc71182431da9381e6358c1d1176312445e8d0b014a029c04990f324fa49fc71182431daa381c708927aa65322ac2bc8575199e2da44588a4d117a22fc3dd8d2115fa22b45e388b5208e1cb470687370e661dc43b48ed325c222ec60e8c6d1fca32fc93e9329066e481c768833b01760fbc9638fe9006240b47a18e5b829e176477885991dad4ca65648f211f1a4e747c48a751f2a2aa45628ad91f2e3dfc7be88bd267240ec51a92eb1f163e445538ac115aa2bd48eb8b4516be46d4814903917f63de464d8c491a16286c6f3922b26523ddc50080bb23ee3e3c7c98ad115e246bc5a08b5b2366409c77e8bf7182a30a461f8e5b0486407c13a927e9c7b22d445692450cb222c40d781ad169e2e3c9d688ab247e11d445f87db0fae1f343e881a3034e3aec2bc8575199e29d45268c49117a342c3dd8d21220a2bf45648bc71c7a35ec86492e91a2e3d4c7f291cd1176307437a82c30ed64ce47fa936f201248346358cbf012602640ee92070172280c5588dcd1fd2408c09981770bb22b847618e771dae464c2de91a320ba232451a8edb21ce4e7a6bdc8ab0af215d445f87bb208e1cb470687370e661dc405c80bf11763b4c7f28fe901323fd4286927124d2484424e8d899cee176271ecb8f16d22bf456488ad220a3c847c6939d1f1229d47ca8aa9158a2b647cb88b1035e2cd47bf8f7d035622d491f84750aea333c92281a70346312445e8d0b117e1eec6908bc7143637146f28deb1bce48ac65e8a3325d63e2c7c88aa715822b5457a91d7168a2d7c8da902920723bd471e8c9d21923f3c92b92e325d2345c7a98fe5239a22ec60e82c326724dbc6358bfb0126026404a81dd1ef2280c5588f7721e649f493f8e23048a090c76a8fb51cc60efc5718f1b118e36247ba52e9916222d423a92e9117d4b8e0d78b350356312445e88b5178e04c40bb919915c23d4c57788bb183a46bc99c936f16822fec0ee8b5b1ef22ac48d98f771576409c5688efd15d62fdc7cc8c15167a4cf45ab92e29c7b06bc2bc8575117e411c3968e0d0e6e1dc405f8e3d11763f9404c81df1fea495c9d5904d0fee1fd48c99268a74b2d3c5c790e1116a3eec91f84751f0222b49d688ab117e1f6c3eb87cd0fa249140d181a70cb222044308ebb0aea2bf456491051e423e349ce8a4d1f1229d47ca8aa9158a2b647cb8d451aae3ea46eb9115255e333c5b488b1189222f468587bb178e286c5998f7f1efa4e946e7807b20de37946f5922b1af632f45198c9d21924bac7e78f8b210e3d447c880991e862a9c5018ab3158247dc55d8ad51f1e2b4457a903d15e2475c89791af168a3e645a08b5f167a2d6c8da8b57236640a48f79027207247a477e8ef51df22ff45fc8c15237e3ddc99e92e9a5d24b7a99ec475199e22f46908d171ea63f948e688bb183a0b0c6148c6b267935ee45e8dcf00f641bc9158de71bd63cb4456936511522ccc5a788ab0af215d46a28d571f5244549578b69116229d45268c491a1622fc3dd8d21220a2bf49ce8ac91436411c3968e0d0e6e1ccc3b88769193628d49709271117630747698c6d1fca32fc99c8fe724fa431c9948a01210e385c80c8e9f017611447a18da51af63fa468a8ab3029e17648e681570b3212749688ed723463d3c75e8243180a49fc78d82b715c605bc463532995923c847c6939d1f123e545548ac515b23e5c7bf8f7d117a4ce481d8a3525d63e2c7c88aa715822b5457a91d7168a2d7c8da902920722fec7bc8c491eee342c50d80930132025450191f71f1e3e4c5688af1235e2d045ad91b3204e3bf45fb8c15185230fc72d824324fe0adc463816f15c62bac7cc8b3d16ae47bc8f48ef92652473468a93130fee1fd48c9862924d1) (ReplayFast.packedGroup 6 0x3f9473f8fe71d7e45bc0d481af26ba3b5a784c8b5115a491432c9083117a4cc44548817102a22c49a088bf0f9a1eec95d931d108e327445585790aea333c57e8ac9220a3c847c68a75273a29347c48f9515522b1456c8f970fb6342c8ca8b69189234840d1923f169e20445e38a1b15662afc56a8af523ae3c2497288010dea1c1437f876b1a2e31ac45d8c1d197e473499c8e991dd64d1c76b8ef124ce3a7436a8a0318064ac47c58f91154e2aec5688af1235e2d1c5af91b5238a40ec6c29215035206ac0d78b8f166a40a45a0903916b62fec8d98c13204e30a477e91bd17ee303c6128c41237631d47b8913d19aa477c63991a9187630cc618922b051e3b4476a8dcf0262409290ac8bf0f7622c440a88171e7a431c6e78133023604c490a85d908a23fa48438f51012a029c0a7927b02ae4b549525347916a491484188bd267220545a78afd159222b48828f211f1a29d49ce88bf0f9a1eec95d8a4d1f123e545548ac515b23e5c5598abf15aa2bd48eb8f0911561f6c6858817116246549a08b691892069c0d1923f266222a443a8bc71436166499d85d915c63fa457791af168e2d7c8da91c520764d1c0d481af27362e3c59a926b0a8240a45a08497146640e45ad8f7525d62fec8d990f51f163de48138f871f1e3bf45538f93207a2fdc568912f256a30547cc8f0b23ea30a45ab91eb237a47bc8f38ef9267a48ac76890091b9e02e29a3d3311152166477388ab102a205c4589195117a3cf48638f2d1b9e060c098817720de37ac6f3934724fe114412390871ea2024c04a8e13257a3b542a783bb24a2231c24b929a9d3322d49229083117a4ce465f8815169e2bf456488ad220a3c847c68a75273a22fc3e687bb257629347c48f9515522b1456c8f9715662afc56a8af523ae3c244558817116246549a087db16d2069c0d1923f266222a443a881310222f1c8aa8a3525d63e2c7c88aa715762b4457891af168e2d7c8da91c520763a6476b8ef124ce4af40d481af26da4e6c5c78e73205240e494c8f2d1b9e070493892e109b649f44648fb502de3b6436b8e331c6e090c934927f1da6379c9c9926d1da2402414283ef24ba0d3c463529983522e3c0d588bf0fb6342c3dd87cd116a420c45e88ad034e068c57e8815169e2b24812929902624b8c76a8e2118614af640a88171162465499888a91e7a431c7968dcf030604cc08d813102ee49c483785d91daa12646f58de7268e0eec22890871ea2024c04a814f118e054494d92bd1eb93a6640988ab22aa205440b88b1232a21d42cc933b0bb24e6c79e8f2d1b9e49c483784991dda49ac3148ed2a5cb22d44569245210622f499888a9102e20544589341117e1f343dd92bb263a211c64e88ab0af215d466787db16d2312469081a7034621d44088bc718da1e047f28e7f1fce06a40d792e51d323a543aa8cbd1e1a4c4c8e68ef5117613249104ef58f9a204443a88ad266222a43dd81a9035e3c3476b87eb171e20545a78afd159244147908a75273a29347c48f9515522b1456c8ab3157e2b5457a91d7166a2d145af91b5205240e450d8a0325623e2c7c88aa715762b4457891af16822d6c8d990271dfa2ff47c68f971e123df477a8c05182646fc45587db1a164ce45fb8c0f185646f48cb8541146647dc7c7903d225e3e6459e8b5723de47a477c8bf520ba4bf4260926125de12348f58f7523aa47d2786c599267649d49358e792325465e45587bb0f9a1f6c99888a910ea20449b6939b1ce64cec82692991e5a49c426d88c90982498424e85d8a5cb22d49229083117a22fc3ed87cd1fce39fc3dd92bb1156205440b88b1232a4d040d381a3266222a443a8813102245549b6939b1ce64cec3528ed7209a1aac75e92e5232e373c81292991e19465e8cb92570ec20fbc7768ed09fcf205440b88b1232a3cf48638dcf1fce41ba75dc83d117a4cc44548817102a22c49a088bf0f9a1eec95d931d108e22ac2bc85750fb621d4409881108b6115422c8ebb10021bd438286ff0ed622ec453869b25f6174c7a18f51208606a40d7809920b249947628ed72583399c9aece6b26b9416645591552736399c76b85cd1192136c71f927124da4eaa97dc8ab117a4cc4454881125f64164464905d09b64a64770cf2d24e1416626085d90b323b5c3699266a5f722ac40a8817232a22f499888a910ea204c408915525323cb46e7927125c2136c46484c10bb21664991849d1dae4bec8639267035e4e6c36b8e371f6a49a41218ed324fe3bb49c98ed12012497294cd331115221d440890251e7a4dbc6d18133026205dc9cd85d926763fa476b80b91de2372c76a939325314c7645588bf0f761f34409881126664e448aa87790efe4c74400870320b239dc82e85bd0b9a3b5a82cce951d2e22ac29e853524ce3b5c2cc933b0bb2130482c8ee10cd649ac24c849b24754e1645588bf0f764cc445488751026204446293850aea211c75d883d25813aee45f87811fca1d4444c8fdf20c6417c8aa86290d1d4e16462938511554aee40a881711624654408807f064a0ccc81292071da204cc060919b1e8b3fa47a29042a1c3438443e4dd79402148c50153ad9166198c32c88b10352444c0bb8f58a1c343843ec88bea1c3438445a8fbb1f0222fc9d68dd72576196445853919156383483952bb820e04249b892bb0cc6))) (q (q (ReplayFast.packedGroup 6 0x43c29ced06321e136e676881b31f613b7e3ac8edea0a70c0c45d5067a0ce198c45750678cc63e044259066a3f313247f488bb1b970c0c05c506790fa22d407e8f8120ce48fc2028473118a491483488ad0cb222c46da9340a06f0c941998ed0a0cf419c45a519da406085c9b650678cb222c49018880a28b486c8a24fbb8fae22fa7c0cf810cc622ba9c2c663115d393e6f08ed09dbb0b0476e535780764d5a7c0cf81116a393c9c28fbb021203f44559067233a397c81281212751419e07e88ab020e042440a8817115a06940909331204a431c4548f2d015e02c491d8f2309ca491c92488bf117a0a6c14e83ad1b524dc4833903711753eee9c28e4f116a3eec7c09245034a366c4568dcb23f222aa6e5c8ad00fe409479e812d0252057445480b90182372c6ec8d971da20c9482988bca70b19649c253699e4648ea9c2ce4f1f763e0445a9385021203f408388ab26d221f48ce8d9b115a048445f937126fe36e29b4c8b5020e03f4455810910fa467444088ad10c222fc3ed87d71e721eec9b893a1117a450c45d85391c1a3fd428b8ed326d2214a9c2ce4f116a3eec9228d9b10f9393e32c8e4ea6eb22ac40993749c9f22d47278109020e22fc9b88c1d11764e143dd9351266a34845648a77273a3c3c7ca91a11f1a333c07e8a4d115634348708815169e204440b8fbb1a8a3ea45e38d5716d23f8479d911510fe4abc88391630e0a1bec63588bd18924ce499993171cbe2a7c7b2928f260a3e148128f3d15522bec8b0867d0cee19fc2f1916f1de23af49898da3158a22a451a8b35171e2b845598c05239a2b6409b92eb15e6360455f88471daa3e2c8eb8f7f15aa32747c88b451efa2bbc5538b5f207646bc55d91b51b0a2d04568902916b62bac81c91b31f322fec8138b3d18263bf45ab8c2917ee47bc8de8c0f23d2309477c8c4117ea46ec6058c75184230f48d48c73236e44f466a91b918e240fc61b909598660a3c6184fe19162205440b88b3270606a44568e5f1e79393e32c8fbb116a49149c288bf0f764aac91f90e11f0222c472788ab1fc23cec84a8e7a9fc3205440b88b3268206a479e808322c222a273dcfbb117e49149c287bb25561bec45e91fb11764ce4624870518d6307499a8ccf1f0222c47278a4d11562da48838e7b1a4229d468690e1102a2d3c4088817273a2b246a28fa9178e286c6ab8f3b222a21fc9578fe10aea1dc43b58c9d197e3f9c98b8a9f25662bec94791611f0a4c1433e867f0bbe178c8b7921326263af451a8b8f15c22acc2ec8e291c56473460291ab26113f9e42f88c5115622f45b488b1116a22fc3dd8d21248a20445e388ad0346069c7fa8fe7035606a40d791051cee3afc8b78ed70b7a417473c92911e5a4b9c81281312331441645e933903522e3c57e8ac914ea4e745268f891f2a46847c688ad220a2aa45628ad91f2e20545a781af166a3dfc7be903b1fea4cc465f8c9d10be22ac6248c6b102e46543dd88131022286c5598abf107a2b5457a91d7168a2d7c8da902920722fec7bc92a11e5a373c6f2859912423b5c9898ebd0fd647346028c13185246f4930867d0a82455482e8ae3146649942948e2f14023d82930cc05149a3e247ca8aa915662afc56a8b35171e286c51a92711cf24bac24e8f8b234649847c890f501322a9c7c78a01157640f48ea8ad1225e3e6c78591f515e22d5c8f591af23de4bbc5a091e916b63be48d98bf5204e4d8497e4de5917a4ce45c78afd159229d49ce8a4d1f123e548d08f8d15522b1456c8f97166a3dfc7be903b15662afc56a8af523ae2d145af91b5205240e45fd8f79115a312463588ab143617647f484c11cf219f42a0915520ba2b8c5198eeb0fd61fdc7688ed71a2a37946f3922b24d6473492b8f77092e077c7ba8a010176497c78d90f31806439c136929b02f649fa73cc8ab24e2136c4648e791cea4a42950c1ab118a205440b9195204a4dbc098813303be46642ec92571fd237949504fe7918a205440b90c7030a3f9a7f0c8ab102a205c8ca8a751a1a204499993171cbe3d9479e936f22c23e140ef88a9209a483492b8de520114cce4559339199e4e745268f891f2a46847c68815169e204c4088a1b115a2bf488293331fea2aa433e86810cf214d42a08e0d22aa2b145718b8f166a28cc64e877f1d2a1d5456c8d8115e64bac7f08c05197a3dfc8eb8f8b14063df45a28f9123ee40ec5af8aa71f1e36148da8ac11f2640a456a8ad120722bbc5758bfb235e3e646098b41167a30a45ad8b57237a46cc8f7902723d23bf477c8bf717ea303c6058c251842310461e91bb235231d46398f7123be33548d891cd1a2a4c4c3fb85992326426a727c07f1c9d3aee90380be9c9f22fc8fd86fb117622f49b783251c9d4e169c287d9117d4e168708fbb115a4e1432c88b5020e03f408493311152205440b931d27054e167dd8f81247e0d647c08fbb116a438445692450cb2420c45e8817102a22c49a088bf0f9a1eec95d9385266222a498e8847115615e42ba87db034e068c91f8875102620446a28fa91aae20f475d9115255e3c242e98e771e864d7437a86ff0ed622ec97a81a9035e41649608ed71d8a1734932905d1192026426d8ee126dd4bd64588815102e3cf48638f511b9e04c41f692f4a6bb22fc3dd8e77102e205445893410f9a1f6c43a88110f02) (ReplayFast.packedGroup 6 0x4d8c8fd936324164982849c8b3203e06a4849527582d6444a930cf8124c223149cb865911614c2e98586a12325454e0be8afca4c322fc3dd936324c23e0445d88bf25561bec32c9152a03f0ecc80f51539e7622cc45788b50346069c45891ff035248fc9a0911307f605ec92bd257210d4d8e9b18663115d46e6602890d1805488e2bc9222a6c32fac1288beca6c74d8c32793631f0222fc9b087bf11624e5c46291b922a61bfc7f251b99f0222d445891b908fa49d491f51b99f0222c49cb88c526c622fc9b087bf0dfe3f948dc83070f02223431c8880a3733e0445a88bf0fa222c49cb88c524c24d843df86ff1fca418c83388ab26c61f3499785d91e8639a473586370c7246e46da8881247e3d144598857111a360490087810112421480c9075215e3d926cec07b1eb2365c05f53638cb24d8a83dd15524e143ce0418ff9825e408a9b1cf8111624e5c9b188c4a65f3fa4264932f01714e5e45a8473264f085491f5363917e4d843df86ff1fca1f448318f81116a22c49b19327272e22cc7bbc207247d4d8e991859926c622a40d480831166408c7fe8db4a72f498445a822711623e0445f93610f7e1f4499388b3268206a41fd83cd26ca3d444548ef3272d4c9e4258db4a6c34d848ba4f7198163dc4610913d187a4c9a9b0c6591f0222d445f87db1f7622f445d901f26c248fc23983030fb249840d181a711623ddc7fc81cb038e43cc4599113210a05e40b58169200641ec1f48d9ca1e7231440a8db49e3723fc1024e2b946a15045194ff991623e0445a926126c248fc2398ff91c55497e5598ef315613fe6462884b1b693dde46283030fb602fc92b8f771ff206a40bb9113109636d27bbc8c51166212c6da52579ffa0f3c6da9207116606a4889908502f237ac9d34de795c63ed457053619f0222d493a86591161400e93e900302ca3b5293ac84b26f13a3642785d89d8732f465f921b86a20d347685145a28a486c8358ec31dad407e1c683cd0262407a97ed1f3260138ae45988af116a081c91f840526813d8650080991405367645d8f55210e367470c80a5056e49ea930cf8124c20c0c45d91fb1f0222d49208473118a11f483388ab24c20c1c45f830311761bfc3c08779080649148a68fbb117a3d844588e2b25fa22a4041864f115d4bf645d86ff0f021efc46284c9243e1ae47ef92fd11662164748862320394bf63ed87d925fa3a349234e2b91761bfc3c087791ec222c432788b111761efc4579023266604bc45491f91fc13d863ed87d10fb222ec3df88c5229a480c10393791166446c4578f611e5a020c71588a922fe491c26481311f6a49d288dc8b3118a2074748911b1fbd3d8610388b3240623148a688af20463ec4999812f233a22a4748854d0a9e47e47b05261a4c222d492291ff1d1f19644584edd80763b72738cc33121e30c274dc7590aea1df286ac4910916124c7ef90d50efa1fc43f785751d3538d645492371cde22c471a8e711fbe3b4c3c08e930a5649ca757ceaf22c936ce7ef877ca4c322d47c09245248211cc462914d20ce22ac23e88bf1f761f643ed88bd24c236cc72a820711624bf49238e8d1152020c32788ae9d1b4ccc3df84c91fc14bf69a78f2d0dfe1f343ed87d10fb2231403088a909924bf442c885725c2193c92cc8a909923c8c79688af0112496492681ef02da431c1e68fc31de23b5c2cc8e3521f61ae49735259915213247918f2d266605fc0e090fb24b21ae47604e559e5a38a293ac8b30dfe49d49408e550a7e3a347484e2b8dfe1efc03092e1115214e429f8e9109923a3683a8e8d243d36ce45a9261248211cc23e9245115602fc05c8db3040e22c432788b5248a22ac920847d08e6498405f80b91c5636ca97ed2fd0f7e018445485991fc14bf64628ed720c64bf26d9cfe9117e1f6c3ec88c5229a22cc6da88591ffa36cc40e8e910c6240726d9c8b31b3e1bfc46288af20463ec4999812f1b2e48740ed88a91b6640748bf853f1d223c8c7478f60a4c322d47dd9245248211cc462914d08fa22ac9308f2d26c238a297ec82d21dd4d8645a92451e17081c32c88b09ec33a3487d4e29917a22fc3ed87d10fb222ac46288b31b6a216471488c51166216445588bd117e1f6c3e887d9115e3d848bf924702623ed494088131d213d8646288b310b222fc97088131d21498645a8fbb117a22ec45f924108e6231423e9245229a02fc05c803524c2081c458864f1c5538be0b4805722fd38ae45784051e4a3ec2930c8a90fb61f443ec88c5116636d442c8ffd24c21454714c81d1d224b8480e917f0c3e38a47154e91918a14e48aa8fdf1d22499685b88010f0149867d881db0cb222c28d1d1a3092a3dd2747c50d1d1e4b9a6f2c8af0252408a6e7cbeb0d762fb2950d27b1216402a973cfdf20ea1e02948cc3318620a4414288c69cf322bc09090229b9700f46e54ebf926e48ca882c3eb210d4c263d687b51dad46ae5598f4315613d167a288b09c573f7c85b4e2991661f9c83193250c3a49d2909cc0504c2300a7a2c3eb012e3d1405d52b38e0a1bfc79488ba9fcf18f443e4e7ba41a22ea8dcd203110136064598fe10bb222c47a181a91ea2444c1fd81771ff1368e2918f2aa2df468c24b8f749ecb02649345333a64616944564fe192661762870d06d11fa03ca8d0c5990b5a3c3e76b90630f5a)) (q (ReplayFast.packedGroup 6 0x22bc9bf8117024604944548515228645fc9c688b31c5e05ac0b18ed5221b4434950538d88e623149c68db49d171f5c45e88c5117600f44568d9b1e724dcc7fa914310b236d428b8e8a9b4b45d445588b501f60424181803d072622b46cd812102c222fc3eb87db1e724dfc45e93a1249a450c7fa8da51e5a02f473c8f591b2e07846be90d303de22c47528f5f275606fc775852b259a02726cfcf811176443c45a8d9b20ce3eec9229241222211cc6cf88af118a45344568dcb1e5a366c71482070c9e22c26cfc8b51b3649149208473118a45344568fbb117a0ee445d803d060602ec6cf8dcb1e5a22fc88881211e72493402c8e2902ca4ddc0e69348a6ef22ec01e88b51b360e4c45688af024205841818fbb248a02ec45e820b04124ec445f8d7d07724ddc8478f389ff322a47968ff8a6a322b40b2811b2491374e3be893f0efd4d7e9af88b09e8b48ec724923ca21f443c45a8f45020e04249b888bea69724c491953638b32418a90cc8ad00c24862887d10f26c64d2c90588aea69722d47c090671e8a443c9b1934b1ba6490c083810910fa3ff445d8303117e1eec79f88bd26a243c495580fb1cbe4c5c825930b11523fd401a824522b64a3c8099261017a48949138387071a047c6bf86391f6135fe76a8d951afe378473a88ab10fa3ff498b8e5f10fe3b2c79988c523323edc92d8fcf07ca37044588fe125923d7c33f8175036a4a546f88d8724ee3a9429b8f6f1b46415c96c8e2d0d521a9c9394d879be2361c6ca88ab0aa6035c06e80df01b64b0c96992bf1eb60d4c04e8e4b1d423caa964c8b11afe37840de81bf25924b347b1809d1c6e41da799cf3310fd41de2929056a61722ac8b091a1030e408a6e9c8b51f02419c7a2910f26c6041c08484731ba5468645584e30a2a48ea6e9c8bb117e21fc46293850606374c4548035080e3d026e9c8ab118a21fc42b84e3247614347f6534b820e03ec08491ff116222fc9a5864f115d4d2e45d8303115621f47fe87bb23fe22c443f8e5f262e3f847f480bd269622a46e988c5041a22cc93090ff1e7e458c9a89335117a1c147fa824521764a3c8088f2309ba19f473a8de11afe48949139277023e365431f8fb11ebe06fc966809d0a4a149c46452619e8249826e9c87d10fe3cce7998f3ca69722c445584e320e6182c91d8ea50cfa14549d588b31f6214ac106820f036a2314417893324e54d8e3ec88bea21f443c9b1920b115d4d4e71c88c8a6c7443c45688bb117e4d8c7fa88bd0df61eec9555363916a3e048338f450212041c456910f117e4d8c9a9934b1ba622ec18191a1261641dc32c88b0a0ef41dc747887d27224dd43aa877ea6173e048878ffd10f949ae8cc8fb6a34322f437d90dc9ba71eec878889110fd4d2e7c088b526c63d1408388bf20ce042488788c526961c1437d8dd311794d4e7c088b5115a4d8c45f910f11763d14083810501f604248338473118a4d2c37d935321273fd445e5353918a22b479d93530cb222c29a5d38510fd4d4e9a988c511764d2c849838707d21eec88391630fc64684935534b915622f437d84e5215a45a490786bd269549ae45d86fb117a3fd438187050dea4d4c45988c50606424c0d4911302da058c0b4910d24f63fa4055908703da3f842e586470c861924984880324d649e43ac930aa6c722d48879362a70b435c446877ca21f443c9c24e938cf248ca887cf81116a443c4628473117622fc3eb88bd115a0c0c74988b3041a4a0c747865911613a3e9a9909307ca0e1c2055283879e19649414e93916a3d1408490671156041c45d8f81117e1f5c45e88ad1fea41cc8878e930cb2231423988b120ee0f94706877f0eaa3fac77491549fd722c41a8834d1fd53a4e45a910f118a085432c88b0a5072314459820d08e622c483b81a907ca42148438df1240d443e8879174a71b207442c87d7117a1f6c3e888ad060622ac083810908e608bc9bf8e8b247a41cc93b8f231152143c319917f006a04d408e8fdf1f6a1df49c692829d1714e474591551fbe4c6c4008e92a21f3e0445a88ad20ce3d1488788bb117e041c08481051d1e490c0d1931d269a495c32c9382a4af22b492b88b2a69b22b49a988b303460424455810711761f5c45e8ff5020a03ec32788b10352424c88981692699495e3eb87db0cb20ffc45881a924ad4c7645688bb0fae22f47fa931d1b693a3e45a8f450212419c455810711763e0445f87d7117a22b47fa901f221e1f6c08280fb045e3a3c45993531c5e3f4c9bf81c32226058c0b58ed51bfe22aa7e9c8ad080a19649c14e8f915a4c746da4e939d26437a97fc11b25fd443e45f88b5020e042488788af1d1e3f4c4594e8f902a36d2887c8bb0fae22f445688ab116a3fd4839910f1e1622ca887cdb50a72443a6ffc65926994e367a088ad070e0e349c68dfe9ba722ec43e88ad118a3cec7fa90731ba63a3a97ecc15185246f48f98ccf25f9374e9a988b311760c0c0d49093210a3cf41c380d301aa02bc6e952fd98224bf46128c331862310414791bb1daa31d47318f709d171de48568e8a9b031df44469286a4c321243bc5363a3fe19644584e8b9d1645527a2cf4523f64d8c45687d9117d4516901820722894bf666792fc9e8b3e049b19067115622ec1818f4522c221f493088a89e8b22b43ec88bea4c3483440a88aea6c7) (ReplayFast.packedGroup 6 0x373c45d4de7a66e379c4594db7a0c63f926e8c0950126481c6e88db69caf395c32c88b09caf395c73592030cce48fa9d6c1ad2759395e45f87d90cd2395a785cfb121c24db272bc8ad1cae22fc3e8807f1e16069473587bb0cce198c8948f4d1f624ccc0ed80c11fd245142ec4e57915a22fc3eb88bd00ca01fc45f8e6b102e199c7a690b9042a081c44087d7117a1f343e8833521c24e2a9a9cbeb04962fb29d6c08f210d498e0b988b2a5cf1bfc97352bb8116408a735c6691cd5367e4008d9ea65722a491ac24524494c3608d930c9e97069c7a5514da74e4dba7a5c065274d39ae78588bf0fb608c43ec87d70fa2366c45688bd034601940d38e6b08f211f4239910f118a22fc20284090f763d2a735cf0b1b3622fc3ec88ad0cb222c43dd8e6b034e1f5c45e806503461f4403f87db0cc64534238847b10f221ec220843d118a432407990e122523ec48ca9323025e4db49cd88a9112a48d49958780a29b3c2c6cd88bf0fb222b432c88b10f7639ac0d387d7117a01940d187cd0fa201fc3ed82270462443c899914d102e4aec81293311e7a465407990e1264622a49cd8df7246b22fc91a900911761bfc26492631fc948d645e80bf0172481c9598fe9264248b4127921ea29b443c89988809e9701fc05c8fe9017e3d2c4588fe10c9e45327a5c8bd00fe22fc7a5808f206e41b407992b31bee3f9474d92070fe21fbc831922d049a093c45492230b32464c8a78925246939ae78588bf0fb222b43eb88bd00ca01fc32c9047116202fc0478097206e41b4870808f117e1f5c45e8097206e366c3dd87d9115a069c03281a30fa201fc3ed82270462198c4238e6b08e211ec43c8431087a23149d68f3122524acc9cd812f1fca3a6c82f88a89cd7443c8998880a547214c44992a2a5db4bb44624e679cce39ac73485bd246e4d4c9424f0b8cd23c2a729ce531cae40728a6d33320454ebe0d786351f613c2e3338f0a9f7b0cd445e5145a1721f348a250b9a1723ef2785cf0b0fb222fa785d2451e1649149208909275e22fc45688c5229a01fc99f4ffda6de030445d8fe90dfe487a7c0c24711754cfe43c84410fae1f443e688bd2716019487053af80fe443c89988811e7a07cc9d7933ea16b0cd485a4d9f91261e02888c3e91ea1493e08f81ab249d419e456928f251216947919224a7031bc43ab8780a21f443c45a938120ce44446cf8f8110fa3ff49268109044a3f9c40a88ae9fcf22ac43f887d117e06949d48e5f20463f9c40e881b0c7e372c8259055251e49dc45488bd0cfa00cc4599225049a091476088bb252a1bfc8cf87ab231949367c090672222367c43e910f270249347e38815115d3f1e18088b5117e06944558fc71f9a22a445d84e3214242ec2da91670f561bfc8c6524da0ce22ac8888d9f10fe21f488788b5270222fc0d28f81249a22ec85086ff1d9646343d987ab1dae459c27184dd09c222a40198fc9115e20747e5928f260a39bc73688b3242e413c4625217917e1bfc850887f10ae485c74d938523fa4b9c18385570a9e49a429080ba9f93459c27188a910fa3ff445a93a91f8e020c81183071fce485c98288c5209e22ca926cf8120ce367c43e910f116a4e040d28fcd102a22ba6e5c4e30b5e42ea7e6c30311563f1c8b088a8a09f11cc82753819b3e21f49c08815115d4e067c09067221e367c88888b5270247ec0848e5f10fa3ff47e688a9102a37927e6c8ab10fa3ff408488bb1f9a397c8d093a920453f3672f88ab1cf2468431f8ff51f9a48ea9c0cd9f116a49148ff9380a223367c8888dcaa6e722b41d6816b22fd372e90588aea223443c45a88ad034a367c8338f812222042408380fb020a21fc6e5924308e622fc4628f3b26e24dca86bc3b320e14dce45f88bb007a0c0c9b988bd0df6435c3be4dcb916a47fc32c88b0a1af223486b5111915a22d40d288ab248a49048888473118a3cec8a691ff1166082c43e8ffd1b9618e44568121116a069473c90c7010607bc454924d2492239c7e44dcb9e7622cc9058dca9f9322f42728fc89b9722fc456812111760e4c01e83031b96483405d81611b3a3cb404488a9120e3f0c75788e726a23b748a34eaf915222fc45e86fb09ca3abc86b920f0fce1afc36086bd1dae402c2cc8de11da23bb471a85d722c53f0e923924d1e4607bc86383cd1f86386493d900b0e0a0a6445e86c1241d367e83488b51b3e3eec084810726e222fa7ddc8b5221e366c83388ab1f024914920911108e622fc7dd88c5229a22bc7488207223622c275fc8af024e3afa88dc64f115d3a463e888c5116621646da8e912236407485b861d20c53eee45a910f1b363e04922924108e622b445f87d11b3e444483388ab1f7622f41dc8f3924323c8c4548e550a2a42a49704e91918a21646da881d1d2142a64548515118a453437f84c90b4e42a487d8e530d723f7c97387811d4a14fc18390b711664cbc8314e559f02419c8878d9f116a366c7dd924108e6491488888ad117a0ee46cd8121249a486445f8f39118a45343e687d10dfe22ac72a8207276207bc0fa88b121a642ac7ed88571e5a49649704e55918a22cc42c90d31caa39e2997c8a90dfe4cbc2cc90fb246e1ae486a4d9f915a22d48878d9b20ce22ac7c088bb072600f41818d9f0212041c07d81051b4a490c23988bf0fae1f6c45e93a11d16))))) (q (q (q (ReplayFast.packedGroup 6 0x37bc223881707961eec8a451ff917e392c08386ff0e0a1bec45d88bd05fe0c7c1b08def23fd392e3b6877308f611f423a88bf1c9622c486d91ff226621fa8ffc65b0caa443a86dc801100a436c43a91489c97041c23d8475118a1ddc03f8e5f117e1bec7258f2d0eda47fc4008df310b236d486f881310463f326f9c07f1156397c45688bd06b20d7c04188a91e5a22cc10381a920e6450c806922f1be642128ffc07f08f611d4462808311523cec8ff88b3035222ac839887f201a4662725c8ad20aa3cec45986591162081c0d48df702f6199c9224f5ba1b622c2733c4e51cce22b295fc6ff1175386e70d90a2a6430bec1999320a6ef4a2485d8eb91fdd4c8e99193771159423e1ea908e9fb33c8c2718fd920d9379645780831bc94b4e60591a9184e30ea7bbcf771169411639d90449c5b38b4455532b911243c297bcf2309c64bdc99552a3a5461dea869c6fb0ef148961039244a1fb081c10690fd1161364e6c99084a2af3c8c7de84ed1152455c91250478a66411a6eecdf11bba434a961d3770b3e3d62939c515006622a2916c2f72459411e82380be9c5b13b491d5343918a47c48d29342a65f4cbc45a52d9915a1f5494750579f8249226fbd1131bee4a5a6d1cc1d2372306a9a7d34f11613dbe899887e9b0f215c43f52c99c9a41b26e0c76b1fc93ede71486b3217248fa8b5c8b310c245aa8ccd13321093cce0d490849f8702347e14d7f916a042499752618fd21bcc7f2515ba2b6022403d9207200e02ea8adc0b90182023c80352ab9be648ba847c2fb01120cc499053499d82081c94b4fbd89c63ef2993c471264d46368c690dc9e031ee48b14e67876a22f26ecc0c11bb2434a82ac7db117d496e949925b07da415289cd1391a3139867308e66a583398496052b38df64aca8acd159115547668ec8f009e433c8456d4e6f9e422b627c4cf891cdd4dde2db88a9027216cc4574e29820222ac2be810911693fb62868feca2cf459c4625003a00622b27decfbd11553afe0908ebea75304849d45305a60a22b29c6d38d11554ebe40b93aea61b4c34457524fa49e22ba97fd2ff115d397e03f8e5ea2a3454445751f9898e47e29b2d365115d4be699192f8a247448c45f516fa2de22a29b5d08326d622fa966c415088d3d7e459820d0822444a6bec7d710f94a8642c901ca1ab308461190d5183938be3eb887e9fe71d347f9538d8a2a4dfe272923a9c03048c4545121a6c2448445e50fb9d6a3acc87d5071a0e238049234e8b915615dc91d511fa396335a6cdcd9b0cce22d26cdcd9b05fe47ec45d4d9b86ba0d6c6cd86672481366e17f88bb06ba0d6c6cd86630f82199c32c88af247e22c472b90b9040e085490188ab1166231445f86ff0f9a1f448a292ed1fca4e2c73287f10fde14d429e85d9099a447a9d0d13311013fde7fb904c9b4b2ccc90e8b349bb302e46ec80c0a28f22c40d49146a1ab306c8dc8ef6a4b30fbc7d74e4d9e46019485d4e499c9239327edcfa7236e31cc855d1a91f4a39c461b52379e4648da871d0e311553c6640b8f18a1a7364c76853b19272214a997c1a5248142a6455857b2475395690390090175446e791806500ba42ec2da88a89d233fa405d4fbb8fb222fa70cca35146638ac85788b29c6b334c805d1d91a35485e500809114053e467c89216a41f03f4084923ca28f481c8434d83848a091c4548925229d487e90f8d8326a30944454513d95c6178c57051b798ea46dc8ef913c9d5f30143688c02a6731cb43998ed2a0f722ac9d5907aa6c34d8499c88a89f8701f4768513d99aa44f2925c57b249536ee46288591b7536762bd8778a62b2ccc59a93150c4222ca9c2cae315c2413e2f18175116540168028ab09f2b205c1e5887ca6673cb4999863b20453e5e37f88bea0631c1445f4dcf9bca22a2885c3ab22154bf631d8f58a25340d445593ab24754cb691e8f4526594a763ec906310224a7270ed2491c3a491a95dc8af025e4aea99fd33f22524bf2980d129267e4c0289dd33f2275479699f91e49cd739ac6e79030a05739ac6e7902aa05f39ac6e7902ea3ab373c73591d4a3a739ac6e791d29f1b3e347cb51379f1a44da8fbcdcf23ed4ac66e792b0a1eb373c87a51d19b9e474278acdcf1e2944b66e78e6b22593e4e7358f929f133e247ca52eb9b9e4baa7bdce6b1b9e3dea8dbd33f236d46c689491b0a07b39ac81e513da25244f28ecd12923b144e68949138a3c74cfc8f151dfa67e477a8e5d33f239546b66e78e6b2359476e6e78e6b23b544d66e78e6b2269485e7358aa69cdf39ac5544f219e422b1295dd2bb115d387670e8da91da93f2e3ec87db248d3f26796851520454cb63bc90ad0efa1ccc9964ecb917e1eec79f539d917e1f649ce51679fbe3b4c4338ff09f9b22ac8aa92769f8f22b40308f34a31b1bec45f4fbd9e4613a47de906ca4d3481c05e4d83917613246c14e539ca649a294acf2309da491a82ac40d1da9372e12f925c9fcf045c0928ed4a49b40fc7d18f839ce24bc278fc86110fd3c66796863f1cf148760da921d11653e367908f8d15923c64558890715653e266e78f89149e293478f8f829ce3311c7388c48a67f326c39f8c9ca25322fc68687db1a153c867908e6b953a4ccc54f4dcf9302373c45d84cf12fd373e4c0804112fd3c665618f189f074bac7c15339a672) (q (ReplayFast.packedGroup 6 0x4a7282cc88110fe205472b88ae9f833f0476a841b222548d601a9234a5eb231497a84710cce22d297ac667116a443c89980fd0cc622bc72b887ea75b4eb4458535d85ea3aea951c8bf0dfe1ee49515221a29222c29a9d10f226622127c5cf8b26a5495692a892324413c2691591b6a07b4c8c85d4e6b9cd640f284dcaeb1efe2d5a90bca011406026c90b5275882e49d26e8cdc51ba24c8294dc8ad07120e3c82bcfe720ad44660b98ed4a5930cd496452179402280c6eb921722313d9671591f6a35346a46f750759f1e40f280bc24d202d436695f90d89fa71fcc2365343a68622fa6fdcc49117a37ec84a938f1fa548068e19282a7074ad477c91f520ee47ac60892ef27053dc677c90771bff304492b4fd3a36e47329c1cc2b24af3bec61391211fb731047718fdaa69b40fc71b531da04e4a0e77e8df2a6eb2b8c9928ae09eff3e647474f919dfa3be46f98f909cd747dc7c7533f9df241da7c8d077236d4126901820d20914c3e9878a32a1ab44bc7cc8e8f16ae47bc8e18efd1be646dc83b8ef923b347a48f38b8f23d64cdc95a91f4a1b343648b151cb9df6309c8908c3b215630dc6f7903f23be38dc66a91cb19a634848ec5121a24243529a9d3531f2137b66f6933ea62b4c549a991211cd540ae98a9353205540be98a9353205d47569a991d4a3a74d4c8e9512da6a644b27d0cded1f413e3e9a98f8e9def448477b4f7ba62a4d4c7bd4efba2423bea8f1cded23c546b69a991aca3b74c549a991daa077448481d5135a6a64c5489a51f5a62a47d289bd137262a3dfa797d315226e3cba747d315167941de8908bf49c6f37b46384f219e422bca7c4cf8915813d8e7908af49e574c545a05199a62a2d126f9d12117ed436e8908bfa9bdf37b46394deb9bda31d26eecf89157d4d0e69093429e3b30946058c411e3943a617c90e8a15f44cc3eb887ea61f28d498790aea1d3092480b4ea18efa42b47508ed2a5a7231434c882f1fe1460e03d9182a60316d42ce8ed6a36f37b460a8c11185630fc8dd8ee3236e4c046398da325a5411e71490469cdf22bc03f8f589ea306a479850a78faa429a6f1cde31ea13e3666791f31fb540168028ab29b4b302c78ecc211fb737b47ed4d99916a0694922524da5e649327edcc3d1fb538663ec887e9eeb3c548fb8f75146a28cc70c8d991e3a22aa89bcf21226e36944598f8d227a2bf26d2cf21226e3e3499b8afa9e433e247908abf1b4a22c47379361a13e2b226d2cf891e42440c55f5315a62a36944575121a24222ec9b090e9117944de57991369b5b0ae416288c69f133e249a9ca771c5229d2874d0e926a622a26c5ceeb22a943e681890f8a54322cc34c92a09b2332f47f98cbea15f151c45951b9982a30a46158c1b2372303a8abcb5b236538d68ef91cb19aa38d2841cf2d2105392e3eb9162a4d749ac46253518d764d42875c8af035243aa6f6cc6d206231aa723ce470cc622ba84cd0b924063fc28ffc1a722994afe1c992be9c8f196472391ff020e22c410a8667247d43363318f58a3ff1db48ff90cd2132210c7f85099918a216484c50838a26408a84cc8b32132420c43c91ff079637b472383011c96041c78388bd0656111c45f91fb076a0ea41d788bb115a4c5c85d904b1f7a41b445480351e82455c1c3811f1da9420e45990991bda391c8ff83011c96041c425887d210622f4857923f0ca6197433288b1017e02e40d480950126364484291131f62362c6d683cf118e481c6ee82b91bd60d82857cded0452081c88786571161496690e8fb09bdb391c6f688b3020e490411f82070ca622c26f6c8c510b247fc3b690cd10863fc2866c1071c8e42e4358923ea76322c46198c31212a0a141488ed5223a385a8ffd1ff0cb222c4723876d020e199c91f90b924063fc441e9378a3ff196445888c51c8e392c3b6810723fe199c7fd923f217236bc9d890cd115a19a40d388bf0dfe1bec7d68663117622f48478ded065645340ed81831eb143363b98853117e1f648788889110d37b6334936ea57f4afc45f53b1907a21dc7f851ff8cce391c3b98107247e42e48ff883f219147fe3b6883910ee3fc2723ce4b0eda1dcc3bb810708f611f423a8359117e391c45991ff0fb221f479e81a90cb222c28ffc8ad0cb222c410381a91e7a43247e786670cc6421c9228f590346069c0c281832565391e4628e471156395c79d4e47918a216437f88bb1b6a3cec40990551cae20048ac8e4721bd392e3b98777020e3cb403f808900f6392c76890071dd647fc23d847d08ea22fc4628e5f276222cc6da88131f994ec645687bb0cb222c490382070352451c80c8fcf2762214c334881710223a4485e90eb264604c477985d8a6af4d5c72a51ff80f602247258ed11dd601fc455808311523cb43b987771cbe22b48ff88b324763f3479184e5117a22fc37f88bb0cb222c44099205048e37b46da93791102231489990cd24b137b61da832b214947fe08386591162199c7bb4e4b80fe22ac04188a900f602247968777020e371c72591ff1162397c456923b1e46139445e88bf063e1bfc3828ded117642bc17f8def06c137b645e86ff0e0a22ec17f8361219a37b4462922f20aa0ed479d50af915622cc10381a9210a42bc83951ffa3fe0c8472587730eee041c72f88ad117e1bfc38286fb117622f417f83b506c2) (ReplayFast.packedGroup 6 0x1dc437d936f229222c40ed8f59264644840c28f4aa24322d44578e571f7b22b47de90baa5471cdc9514efb9df644826f7c45f08c23faa82cc667116a196445880fd116a4aec82c92031e9940165648aeb225e3f8c80290749bdb23146f693429f3f486c3bf4e37917630749098ef725e53e8e93591069f074d347c18fa2a363486c7728ff2a277391c3c15235a46a22a28f1d20726dd447e8ef934d223e478a7d0cfa1227547967d091e4a3c7478c8d84fa39f4638da790cf211f3d3d8e7b18f9ea3af3c848eb4deb9ec6475a7c4cf8915ad37766ee8ad6a0ef3e2456a4f939bba2b527c7cf8f1f2547868f090769f4f3e9c6f54fa59f4a37ba77fceff21b53e7e7cf9198a3af475c8cc4f9d9f3a3caa8d7d1af1e5539862dc8e60a58339a496050d1a1a222fa7e0cfc11165496e92d88c4a5134a2483351458fa245128b9d173117d411639e9044a1cb43944575099842a4262930c7ab24c13aee99388b4a32b46544575007a00e3aea9a9d11d017d4aee33392ba9fc72b8c0b88ae09e3b22ec60e92131e393b165ab8ad11d894aee45a92bb08f23f8a95dc8b50cd203f445792bb26a53f8e7f188b51d1e3ca411388bf0f7619a407e88af00fe4aec7388211250e22ec9b781db1e6210e41ea843b26421bec8b15321917a0194990528788e2231423d87371f2e4a1c3c051258e6e4492990c8bd1dba4532794c8b5117e1eec33480fd115e01fc7389245034e068c86e918d1e023eb481888bd1176019419a936f1e5219644584e8f916a03f472b88aea6a7395c9a951b9985246e460e5287a50e214a892c8bf0dfe1ee4892877b1126214a7cdcf9b1d1d4d8e0bb92969d733ae49b1529d84e2497295dc667102e39c445788b50cd203f403f90231f624aec484929d1cae069c0d1936b030a060c78088bd11764c849b78d97208219644585041a6de22f48209037274d4aee95d865911614aee3348e71115e205c8ca88b5257622a403f8fb1204603f449a88bf1ea2395c2648fe91176457c060900903b64a748b181a703464dac0c2818325660c9445e4f51916a03f445788171ea222cc4628e571e7622d407e88af102e39c403f90231f624aec4548f511cae24d499a88b3118a21644098811107a48749918e7925ea110483690ef1fe236ec78587f10fc61d649089236a0db4cd4459932300fe22d407e8e7121721a6c94e818321ba1764883906d0dea4b0483151bba37637aa81cd03921b53bf68138efd1be644bc7cc8e8f16ae47bc8f48ef920ee304489b8f7d207630548df90d5239647349778d171a2a47ac3f691f526ea4ad2926c82126494a1e44992869c3b491c1d88e1ca22330446058c13185630947edcc211fb5468e8d188a89e0322fc37f8f00a36f42548db50a18e7215dc868519ba336428285fc8b1217e444476a50aba156493471a4dfb982a30a48de938f239a30446fd8c251daa31047318da49ce319a4738532ba656214a788d075256943d687a8f1123a14c1698288b3040e06a4456928f260a467a737ce6f21b5441604b9104a3231ea48c84e719ce239ec07e8ee32452395c43e5229915a39c4771807f1cf603f423888bf118a3b2c45e833524a622cc914917323f642ec72688bb1fb203cc84788a9019200d46ec52299cf63b8c07e8e56a4a722b445f8ecb117a0cd43dd807f01fa395c8b991fb2176458c7878e4d11763f64818925301e6423c454824b006a48a46fa8dd89dc7198c4574e719ce239ec07e8ee31cae21fc8998667221d39c640a88ae9dc73b8c32c88b09dc73b8c03f8e7b102e39c481193231ea222cc9d7847b08e2231445f80fd115a4bd476587bb117a0cd442392591d4e1f5488d88191d6e4ddc88392c921c23ff42ad80990efe4c6c44c888d1ca549664628e571e1d39c631c8ee3927222ba8ded1bd1dc639c461f4f09917a31247844dd79bae3b4c500852b1405467e8cf9112a33722fc37f87b322c548c679f88bc9e1f4a3c45f88ad1f0a17847874ec595d63dfa850c8bf20c6428281fcefb2242309c61e8c37215640fc71acdef1c6e38d2860c359199d4a264569289124e4a3a73dc6671169411682287371cf54bd633492f4a70722cc5c7937523d24e0a94ec0fd248939be8149038a6bb370c9ae52f5a5ea39bc07e929d0cc622bc72b8667221e44cc44252f58cc622bc97a88171ea219644584e6f8cce22d28c7ce351e094a7694e847b117e198c8c7855926e222ec7378659116139be45780fd25ea3cb41038f510352410421d83d5085e39bc860820501e605fc762518fa31e1964458518fa5ea4a7407e8f2d231e198c45782071ea206a421d83d52462481c8cd8659210d4a7633388b4a5cb22bc0988e9987a6408a97ac8b325ea216474c80fd20b24bd445992e510b23cb421e929d0aaa40743319259115d4a7694e90b51d33199c45a52e591664bd442c8691116a03f482c88b325ea1a4445a929d08f64b9285ac8bf1e5a03f485a88bd0df61eec8b18e570cc622ba972c8bf0f7622d407e8f2d21721a644589245034e068c7d692e51d3222f419a806501e64dc445d936f1ba2453274cc0fd231a395c33188aea5cb3cb42ac90b5117a463472b8663115d3b8684788baa53b22cc97a929d1d8b4bd44568663115e199c45a80fd1d9622f472b88ad117e3cb48b990bb0aba4b2294ec8bf115a1f648b991071f0a))) (q (q (ReplayFast.packedGroup 6 0x3e0c61e91cf1f4a463a81fc771272140ae5c78b69169e3d849588f8b1c5647dc7c78f8910b2221c3ec8afd1bd62d7c8da87cd0fa246ac83a8ad315e246bc5ad91b3238240e484d928323722b247b28f7f16ae47bc8ec933f18223cac62091bb226e471481d8c15237e4bfc8d291f3199e351445787e71002418c9ba93831d363cc48b791cd20be383481591a72736473c8638f0502624ec481f52198cce2f1c77c8f291156435423d8471118a216444387d915fa198c5a78a4d1ec2286c9588f8b1c5647dc7c787cd0fa246ac83a8ad31f122bc48d78b5b2366426c94188af211e10f48ca87bb23e6333c69084791a8a10fc90c9225248a44b485c8801271638347984fbf917a22bc45990bd040e44ac0d491131f7e385c0bf817702c6028c76e93a6a25b2f1c7b08a1b25623e2c8fb8f8f1f1237ac5af91b5235641d45698af1235e2d6c8d991c1207244dc8e2903b182a46fc8dc88c510b246948f89245244a42e4109821120d62e3c976882122de4dd489691ad1efe47d45ab91ed23d647a48f092ef1822495c79591cd1882469c8dd91cf1e0a40fc6198c3124560a4414293569df3435423888c51e5222ac23d88ad0fb2221c42b8ef9088210fc23c932b1c5244949b388bb230e214c6c09339230a3d128c3c8ad0f621ea44268ed7230e1de2995d0d508e223144568f2911561f644438ef90cc622bc23c8fb3260222a482287bb26554356440913321a938d68aa938aa60322b427193012175472e0188095017543563338669221d3be642a88869e53198c6d7530fa61e3ca44554f998f9a217443f4df380c235f445e52378f9a1f4476b5119a36647245b48b57220644647bf4f118e6e43429bcc8b524824de4922510d9176041405a910ca44b489445a4ec59f1e3b1478850c58dea43126f6c8bb183a37b2908c8b1035241ba785c89b1fc941b649485d8a5eb22d41039179120649128afd243120636627a8c8b5042a490a9d0d3a1221d364e45781a926c9365e6cb8d92a06f14544575041a5de476c7158b909d833b0451a53219cce4a1a798c7811126214a807d00f1189399e2718e66a50f3c8c27192469ce33f8c45f8227217224244558877087e20544088813115e196445882071166382480e928127164ebc2f685e11e5a45fc79192709fc719644558909117e08b488791331162081c85c8811102622cc43f8e090f9a4e2a9bcc65926f14e169c28fe311594de64588817087a4de28dbc8bd189246da90cd2190cc622ba794ca3526b228ca747cfdb23994c469d593109ecb4ac47c58abb15a22bac897933720ea3d94459509ba04e470c5c791ef266e426a7edcc13181630a47ed4f919f264ac47c58abb15a22bc47b18b5f236a3e745ad91b3238240e47bf8b5723de470c84b8f90a0cf22f419482bf0482428a795cc27184a368c6054fc586463b427a5d0ad1f993a4e45788ab0a2a41cc91d92f91d2540f6433901c9c9722fc37d8e4aa1c70c8c2235349a69222ca9d4cdaf115622bc72f93a920454a567009294a3ff00cc09181609c0313b42728e01115945061a091409f7b22d40d29242a4a70cc47685221a43a431a735d2eb1f1641dc57791af15762b445758f7f16ba46cc8e48b6716b247d47b08e6aa41b47ac8f3933ea743205c21993a09ee34bbc8f38f70a4eb49d4459511f9d063f327e1cfc320453b067608a32a6234c448aa5097a3d247645c88f6520e94dfe9bf88aaa5fb4c8c79692fca58722a404192c2a06740cc4554f8d987646a47d38f8d186e425c88f519983523f028a9d15315f5395e45991551da6218494052638bc6498a8dccc15237145f61c3917ca4ab22ec37f9254a55b1b0c90250e782d2439a735ce6b25694466575907515a5413e8279118a26344c49564f11a3de47b45b491f522063c42870c65d1b5d40061219000a2b73fa48ad50db8cb222c27b7c4311edd441688288b0a4ab495445d4d9d8dfe3672956cd592559445e88b88b29f53473495791149bdb37b47d45343a6863ea288ad1151f5147c68f88fa8a1032bbc7b15231a4623b527a6c8bf0fb247ea918c3a924613eb67d688bea59b0ea496652bba2fa06b41f48ed105f2102a8bec2f122f944ae89588aea64f4c9c45a5059a46a22f2890d1cf234d36be3348daf01fa199c45a4daf9b5e22a4457807f224222fc3dd90592576199c45a8f4d208a42e484090db117a017487080f31cae3ec48cc921d03e247ec45d901d26de4834181887703b6488272bc8af117e1eec33388b520b24aec86d88bd1b5e22a482288170796452472b88b123f63ddc75d88bb116623147fa92529b5f36bc07e8667116936be45f87bb115e36bc45e866721b622d26d7c8af117e1eec82c8667116a436c8cc91fb1176423c6d78659116136be45788b500fe4dbc95d92411e9a36bc19a81db1eb24c8c7de8065076a47fa890c6691c5222fc3dd88af20b201fc89088a90cce22d486d88bd066a438c02e855b1cae47ec45d8ff5207a48d2890c8af00fe38a445f87bb20b24aec33388b51e9a3edc86d88bd066a44847a590231f623f14991921d03e646647de806521c240728ccce57115d436e45f86fb1cae458a7a5d0591c524aec45788b500fe22fc19a9121088e408c72b8fad26463ef2890d059066a38a495d88af116a49047a68daf00fe22fc40b83cb07aa395c8fd91631176) (ReplayFast.packedGroup 6 0x3f9c714923b1e4622fc45781211e7221fc7ca9133219e4c6488750cf9df23f9c45f88af1c5248ec7918f391f2a39e409090c710fa069411990cf21b2231405880af27523c642058161117a0f8c86b4d7d9b4e3be46be88af024222fc7f381a51b6a23142398f7324763c8c79c887f1f2a44cc7a986672632443a7a9c1a51b6a23142398667248136d66d38ef91afa22bc09088bf1fce069442c8db51e763d4c70c9055248e38a42bb8f730af639c46cc4d7d902a369c45f8fe7034a21f46be8db5117a2314239934b1ee645b29a5c1a51fce22046da88c508e64d2c77c90490cf2492c93b511f9df23a1488f4e1588fa06943338ffaa74f0eb445e524b9b4e38a49254fe78cce3f9c23c93a7040e22c470a83cb0c9e22ba7f3cfe7006622fc7df92bf26cd3efe6d38e15079622bc459866708f206947fd93a71f7e38a4995850f0a3636cc462821511620f2c32788aea6573be470a83cb115e3f9c091932b0066205c33381a522ea3efc714923b1e463f1c45e92951c5a44948858e1d20e236ac9a591ff1eae185c1fe80a320c13f1e77c86671f7e38a470a83cb115e48ec7f3881708f206949d383b51f8e4be42ff92330c3a185c458821522ca23127f3cda71df238541e588af0cce11e40d28ffb1f7e45d471488a90a2a468499581171fce442c8c388b324764e34791917f1c4e45a47a587330ef145a68188445245d461e6d388a90cce3efc7148e15079622bc28a881708f206949d38207230e22c2995cda71df2199c7df8e291c2a0f2c4578515034a4c8491d4e159b4e3be433381a51f7e38a470a88af1cf237940908f2d11524c8491d4e159b4e38544548515265538566d384790cce06947fd93a721723efc7148e1522d223149bf8215116622c430b916b265642b480d51699b4e199c7df8e2922d242b480d932a9c2b00cc95f9367117d45d63338479034a3fec8ba83891f7e38a470a840b1e22414a70ac66708f206947fd83891f7e38a470a88bf10a21de486890311c9622ec01e927aa30f3be46d3923b1d7e4c828d0cef9234145d61e59174a6cf392c7a051259b4e3c8c2769248a657198c6d386671f7e38a40d288af079604849af93211bca22a29afcef924753f1e1da8fc69d27369c77c81a5250e3afc749935ea6af199c92151e18cb2199c7a888b0a0b3369c79184ed20b13e6e7bf8f9b15fa44f495a512da1aa22fa8c7cda709b613747fa88aca27744ec3bf4fa5875e3b529b4c207234d4a5694a8da6a5e73be4979518b9b4e0c048c552479df2408c9238f2d26d1410e458920720853e0e23d81072299494e22390e324a545ee77c86fb22f54bce37d932ca34f041c8a64d8b9df2369c79691831b1649c27bdc57b1b4d3efe7df88b4a3233be45264da79df222aa7b8c0350179483640388bea26b081c8a651b79046437a747c8af217a236c895537f916a08342389242a2bf22d40d2915e9e3322bc40b8de51e324dfc4545313a35e3e7457e913d15d53abe69088bf1d5a3abc9898e8ea70b221c901914c9c6b38d445950d7a1ae491a78ecf1d1da136e68c18db8a18706cc86151d5a5d63e2c83b91f71f1e2b445789075225e3e745ad91b323aa3e6c5ab91ef23864a0c7b18b5f236a470481c9385236e44d49064dcf95a6440c83a4daf925a36bc4558f2d0a22373a9a5d34b115d3e1645685951f09474e8eb92eb1f1647dc7c78f8915de46bc5b091d315a62bac7bf8b5d238e40a481c8f2f1ffe40ec95a91f516b247248139283182a46fc8dc8ec51ee2474c95a91f523d640bc8818b68a0833c5483a92b523ea47ac8205043a086369c843503fa29a480c44353a7916a0694921502b88fa041c8a6c667247d39fe45f86f51cfe3f9288bc621222d39fe73f877c9c970c0c72550e18e7e43828bbc817102a42f26ced0091c95438687088ab06060c046ce88baa16335149a152198f763eb2795cc111e553efe0d290649c971bfc45d510d81f64432960d2c111654c3e741930e9e5344cc4404f53902e0f2c4404f319fd2010a7b5c8af243a3daa7b3d1331ecd3da68998f689f233d947c8510d816e443295dc38725754b062dc92c0a62314fc9884e1d9c3a22b28a0d14111894b3619192cca6bb371c9ae5261a4c222fa854d0e121514c3e742930ea317041c8c553ad9f9e4eb277cc6631b5d435686a86591161435686a86591df1435686a847b08e2231423c88bb0f721cdc37f8f311ea53be63348663115e3be43dd90d508f63ca44558471118a10c421e8441087e11e472588bd211e3fd47df92191c5208ac83993911fa21de48588fed26b640c48a191772409486686a8471118a198c21f8441087a10c44578ef90f76392c45e908f1f7e216444387d10f9a3fd46248a1b16d211e490c8227034a068c0d3914d205642f40d4932303064e9c84390191f9e3d0c42985d90e7e3a428a6c8bd00c2020c8a6502b971e435423d8e4b1892199c5e38b690cc62d3c7948a4d1ec24ac47c588ab1c5647dc7c78f8908e2231442c88870fb22bf46f58b5f236a1f343e891ab20ea2b4c57891af16b646cc8e090391df2426c94191b9034a2b247b28f7f16ae47bc8ec933f18223cac62091bb034e068c1139137238a40ec60a91bf117a46948f991f1199e348423c8d45087a40ac7a98fe5183a40fc8c8923726ea4e0c8b78f7b239a4c5461091a725e6)) (q (ReplayFast.packedGroup 6 0x22bc33388b51d063a1489f927711664d6410392f526c742f40d49362a05722bc33388b51e5a3ec4895921d234e42e48b55199a3324bfc8155199915e205c1e58f28a0574dac45e910d115e199c45a82152056199c45a8215117e4e5c71483e526d622f49b888bb0606102c1c391991b5e4ea68398ff4a21b22bc33388b5117e4e5c714901f1176041c9b850a18cce081c9215389917e205486a529b9b5e49c272ec47b08fa11d46ab90b0a5f320547944f35902e44aa846c8c5042a423286cc8af07963a3a762cac91d89427e5688ad31592427c83a5057916a48f4714903f117d3e56433936ca74f36bc7d95373916a06949bc4da3969e18e45a64f7995a22bc2844c12f010642240ed90cca69f45149a75369a36647245b38b571ec23d947bf512da25a4da28dfd1bf1ef2368c6094e018cb222c477cc215234d3ca63338f290cd2443a854d0a91df2443a727c87d1f031f6445f4dd79bae3d844585351a6a23e026cbc0bd1b2e393a865c66711693cce3398f32a2033afc91e4e8b8f7622fa92fd10324bd369e71491349cf336bc9385157a5623e2c55d8f6515a22bc484d8f9d22ad449e65f8cbd069a47cc462507fa64241fa75aceb51d6649427cdc475234d497e92f88b0a71b4e3445e512fa25e3e6a961c5a12585405e92093211c523f9a9bed12526f9427604b9207213a0bf419890169ee30c0c7b850f5a56a43d483a519d915a1f648b05199a33222ca97bd1251152020c09492f6a07b22cc6d7903c9f674d6494b4ebb915e431c7d8818711b64584454514ba24a22a281fd0410cb222c2820d041207e452c40a8ea19d423aec81f88770fb23ecc85c8207116620444098e09250217849c54fb3915e3a8475d88c510ee205c8a692451ede20447d9919d218e449c40b8fef273639e498b860aa33b4c8c0c39304a297410481f8877102e1f6440a88af1cbe44ac7d8914b116646748a6843f088211c47809107118a20443dd88bb0fce458c7f791850c15467685c8215233a204c704503f8fb2435481f50419c3244cc3348667221d46468c890411b4d3be677c8e8aa3ab46448ea51d3a322474a71ace351b4d373e8c88dce9d8b46447625321a642369a733ce671b4d4a1e9438da6a6034c046d34ec19d82369a8c2d1851b4d39c677c8e709fc73be47f15119a3224462722cef91ce14d669ac8da6a0673be48194f919b4e46447c850979b4e464484b4e6ba32239aa7b2cda723223d9272bce571b4d3f3677c8fcca6934d246d35311a622369a802d191200941d68c890749f1f46447c74f8ba3223e2a841d0831b4d4bde97b8da6a71b3be49c6516ba2d6369a996cef92659360e6c18da6a0f73be483d51299df244a27b9cf731b4d3f267e48da6a27f3be47e6523b9df248ea7f6cfed1b4d3a6e74d8da6a447488c6d34e2b9c56369a91ccef924713d1677c8f44a5834b046d353919df24e42985cef926154df677c937ca6b74d6c6d34e099c12369a9d5d3ab1b4d4c7e77c931e9c1b38346d35315a3224c52817d191205d46b68c891aca3b746448ed51599df245628b0d1611b4d45568aa8da6a287450c6d350cf9ee6369a839cef920e541468288da6a0b73be482d505da0ba369a81acef9206940368068da69c73136c6d350bf89be369a93bcef924ed3d267a48da6a4e33be49384e938af2369a75fc4ed1b4d445e2728da6a41724946d3512589c6369a7a0c5751b4d4afe2bb8da69d4315ec6d350e19256369a7bdc5171b4d42be2868da6a2f714446d352739df20cda8c5c5411b4d37ce29e8da69f9714d46d34e798a9e369a6d7c53f1b4d40de29c8da6a0ff3be483f523d9df248f27f3cef9247535f66be8fe71b4e048c090903711513f9e7f381a51b5e205c43e8e791f9622fa73ccfe71afa39e445488171be622fa73ccda70a22199c9d04daf9b4e35f47968fe71b5e39e47e488a9231649cc7918061117a22fc8bd90af1ef6443a939cda71afa3cb473c8daf23163f2445492730a36143c7f381a5117e369c7e5887f2266443c2bd90e11d424afc7a04d7d834a35f44599125241622c410386672489482e89281a52416199c922520b8cce44947f381a52482195c70acef9221e3f8c79451259df235f44598fe7034a38a491d91251c2a482c09181250242045c45488af222e205443e88811d7e415474990bea4173be47f38e291c2a069491d8f23117e3f2c43e8817102a488691088ae9c2b3be40d28fe71c2a35f44598e292476482c93b8e391e4622fc33390cf041a081c46288b1218a44fc7e5887f2266443c39e877f0ef21d644458e452202432a89fd323024244fa892cda71e4605ac89281230242380445488af117a46849b951259e46065c89293a6a19f3be47f38e2924763c8c6be88b3117e06943339243219e22bc79c8f951ede43ac88786571161433e77c8667034a490c7f38e2924763c8c45f90cf2646048489f50cf9f963dbc330910ea417199c6d38ef91fce3854714923b1e4622fc6be88b3034a482c7e590b9219e049408b90550fb245fc0b590571de248dc86c8f351152137c0b692f924ee39749218473118a431494d910f03ee42fc350864527114a6e77c8da71c2a38a491d8f23117e35f445981a524163f2c09290550fb245fc0b590572536058c0b487d7117a428488650d9a22e186485f520ba19e3f9c90550cf9df2) (ReplayFast.packedGroup 6 0x4c841178e91274e3c8c85f8e39224a49f4423877f0f023d0437a903d27361a6c2f588c9241e441c86f8eb12499483e4548eb920c638c475bceb7229d4e9e6d79270a64322bc40b90f311524c849384e71834a00f499080bb1c524d7a8e4c8b51fc6447c7148d989f3b199c7ce4eff916a38a495f8e1524893e763348bc7261e4bac7c588af02422b2483b8131169e44dc50d8f6123ee3e3c84f900515e23e747b18b6116b6471c8e2903b1dfe2bf47bf8b572392470481c91bf1ce13bfe77f88b5115e04bc4548eed1d06060489293a7116636bc6c5920f268a49149bc88c521723e547d853a7916a3a0c74281a9040e4e9c94b4e719ce23e6294bd2251c5241ca7fccac91bce19647628b69212d3e667b08a1b1dfe2f1c45a8f99199e22bc09788a90262048408d909926d6312445e8eed1d063a1479493a11c2a20448ca92451c5204147fc907311664d640d4912b252e460c0448163220939c645f8eff116a3e64457812f115242647418e851d1211c44628fdf21aa10c421e8e71248a38a47fc90730efe22cc9ac8f3310763f5a77fc8b5213222fc86a936b169e4264457811b025e04c40908f99116a061c57e8eff11662e3c987817715c222a46d79073257e286c7b091f71e823a4c0c18185199e4c8c7418e891096351488c8471118a3f7c433922f24d93e5e39b8f970f0148be23888c5117e1eec408887b08824374883903127321b949175119978e4c3c9758f8b159241dc57791af16b63e3c88c8ec523864a0c8f4933f182242045af91c7205240e48dc9137238a40ec8df8d211d123a0c6c88d57221e204432c925f16d241d495a91f523d64bbc92b9343271e113c7d45399a0c63c9c9cc91fc9dff2f1c5a7930f25d63e2c4578121159241dc0bb8ae121022d7c89b8aef030e2bf48d78b5b238e471481d812f11524c8c45a9099117e19a47b08a1b23ee3e3c88c91c11d8a470c77f91bf0352060c0c281a3034e089c7cc8ccf0262046c9b58c49117a3bb486a8811102e3cf49b191951e5a460c044907324e23a4c7a08e39220a21ec238844121ba441c78088c5214a1bd48318f270fe222ec8c98d82a20b497c5648b4f115e3a247418d911dda355c32c8b6924224ec48828f9121613e6698792eb1f1622bc0908ac920ee04bc4548131264642645a7913726d63bb433388b5178e397423d890308ea3ca445f88c51022205c7cc87bb10ae379c92f887f21022bbc55d90550fb22d7c5688afd15d646bc7bf8b5b16ae471c8e491c5238240ec81c91bf26ae4bd41139363030619a432c8a1b22b62da47b091f70bb2426c8f7909720ea3bcc941933f256a46e460891f523d64ea40d4912b1bc6460a9d4c8bf1d123a0c6c88b8f25de495c8608e930eee1dbc1af922f1fca49b437192c120c54bd645a8e831d0a491497a93a8a6af426445a847b1e52205c7fc907311664d8c97a5099a132199c45a4ff9915e3a0c7428daf227e41cc7fc5099915e42649ab912d21e6459c4545363915e3a0c7428daf26b222cc1039362a2cf211c41e91670efe3a8c83951679d063a147448fb720a2369c10a9167116544b63339357102222fc7418e85020e3be48d38f77118a42e49018e350f9a1f8c8835357917e4dac45e90991e52199c45a83b51d063a149ab832b088e44cc44387d10f9a3be47c1912d275342e471a5357917e4264457936b117a3ca43339357264e3d44714937111764ea48ccc8af0cce22d445990bd035205dc7af5357915e426433388b51d064d5c87988a9233222cc6d390bd035244ac0bb80892691466645790990cce22d487988a9118a466482893911fa1466646288590cce22d445f8e831d123f7c74290b922ce21049328886a6af3a0c74488c50cce22d4742935721423dcc85c88b31fa221048b35099917e42644578667116a4dac45e91991ee642849b888b3117636bc8398ff4a333205c7948667116a19a47418e851d12466481593271eee453445990b91082459a815c8af26d622f439b88bb1fea1cfc40b8f290cce22d477683d5240e0f4c1da8e29044a19648158e17261a02f479681c926be3c8c8929003272222ca986c8af0cce22d41128e2926d622f439b88bb1fea02bc9868ed5272249d2815c8af26d622f439b88bb1fea06a49c888b2a33342648cc88af102e3ca433388b507a61eec1ea8eed1d063a2486491491f9e40ac71482250efe3f447f98e1f20864a4a815c8171e52199c45a90991d063a249938f77229a231445990b91fbe219c9328886a133199c45a8ef9118a205c33388b5213240ac10a8f9aa13322d489688b2a057215c44388bf0f9a1f4433388b51b5e40ac896938aa057199c45a90b9234d46664579199102e0f2c7945349a69241ca8ccd199118a22bc33388b526d622f47418e851d1240ac7ef9099248641446e988bb275222cc74790bd035222a40bb8fb320e54ea66d793a8a13346644628e831d123f7c42b88af0cce22d4742820721724264459916b1cae42dc3258daf244248747368e751d9a3dac936812f1f6218bc71f88a91e5a4b6c8398e79219e17dc0bb85eea057466446288af0cce22d46be8eed1d063a14744902b1e3238a47db8f77248245348b58e57117e22cc91087bb1cf24c8c0c381771c7641b48ad8e8d109645149c2506d917e39b432b906d1ed639dc8a2862f21e24b6c3f185ee9e33)))) (q (q (q (ReplayFast.packedGroup 6 0x4b347d284469e8b3d1499c50998cc64262705c8b508e608548a650dfa1be231270dc663213140468088e1b1c153e263ec8886a13342644568667116a3e2486c9069253622cc8a588171c9d452e747914b1fcd4a6e457929b1dda06b484c88ad21b236bc72788171f014a6e4579099115a199c45a8f8921b241a41e7929b115244947f388b310c2386445f4fe79eee44ac7148f2d1fcd4a6e7c488af079e426445690d91d1e22cc4308e19117d3bb67768ed125363c7c454529ba13222b433388b51f1243648349125253622cc89a8e291fce3cb479a8e4ea0d311cc8348d8711893c7e86c9099115a3c7c4598e8f102e393a78fd099115a3c7c3ec88bea53736bc7c4929b247a3cb471490e126b93c7e78f90d99f1222bc84c8667116a22b49b588bd08f20f2c86c88b31b5e4e5c4338e83243a4e6c9b685db21723edc846923911524aec046919b066243a445d4e839f0222b295dcf89115e43644598667116a11e48a68e29211a22a404188af213243644598667116a3e2423c914d1c52423445488bf115a490c9cb88671b5e0f2c9b588bd202a3ec4991921d2736176c2f093092472458c825903125763a0c45d907d065649a2741c8af213222b433388b51f1211e486c88b3272e219c8a68e2907963ec490e92391b5e4e6c2ed919aa57722bc84c88ad0cce22d47c4847907964364459914d1c5242344548daf272e219c7d8939b0bb6487491c9015026e45749b588bd1dda0ea476a92bb233622ea91cc8b31b5e48e29cbc8c5115e43644598f890cce22d49cb8e29042a423445488bf26d622f47768e831d0a020c7cd909d1f9a4dc445d85311ee143667c488af0796426433388b508f222b486c9135225622a47148f2d224a3f9a7c4c8af213222b433388b51f1222cc6c588c5208238a41038f9b1d12205c0d48eed1cbe3ca482b91251152452445f4e89915e397c8954d8b8cce22d47c488b3040e362c7448f8310ae21fa744cd8b1b0e3a0c7448fdf117e4d6445d8e831d123f7c32c92bf1b1622bc84c8667116a3e244598207035222b49b588bd1dda423c90390191c2e3a848958f591f2e0f4c9918da11c523b547e884170e7e444c05e904f006a22a4892928ca6b31cdc37f87809d4322bc84c88ad1cbe426433388b5117e22b47148ea0a57f1cf495f8fd0a0af3a0c742843320ae4d648424d8ba132362c45650df90421f9c86f4d8b8fb222fa7c4d099115a3e2478f87d9117d3e064578fb1218e3cb446d914b24e13e267c488c51f023a0c7448fdf115e426433388b510ce22b46d78d8b1f624db485c8f831ba638a495f8f969ba73a0c7448fdf26d622f46e98ee124d13e5e4578667116a3e0c9b588bd1dda3e5c45d908f23c53e0645790991f1223144568eed1d063a241ea8f811fbe49a471492bf240e411c3c08d8b26de22ec37f88be9b173bb474180831b15411e7148eed1d06411c8228d8ba296362a934ce831d123f7c6d78eed1d0a3f447e690731ba61cfc39e8f2d115222ec01a92689f03426433388b51f12231443388ad1b5e11ec7c08e291f6e44d494085e1117e4e2c3db87d50eee458a7c0ce831d0a44fc7c08daf254e4bf483988a8a54f22bc33388b51f1223144338daf26da42e47c152fd915e426433388b51e5a3d6497e936b117a0cac23d83d51dda4a9c85d90550cd242cc8d38107240e00bc00d8015003208441099007214641e494f8d8d1b594a9e45790990cce22d47968f5902524bf423d8f89118a22b47768e831d12449433492a72166469c745851f1fd242e495c85d91fc240f47348f6a9f03199c45a82071f053e2684c88ad0cce22d48208107115e42643338f89116a3bb44568215208238a47428e831f9a3cb46d79073115244ac45f9149902e3ca43dd83d526e219a445d8035240e02f439f900910a645249d65041916a410445f4f89a13222b47c48f811e3d3e264579099115a3e2433388b5042a4dac45e8e831d0a11c49938e29211a22a44309033227e17cc2fa8f2d110e205c40893af1e7a40949278fef035a04dc77887af1daa48c4206925307de3c3c6ea508d9b5e41ca6eac8ad1b5e199c45a8e831d1237548468faf24d622fc7f98ddb20e648e49b8877d21fe43e44544f8990c236bc4579099115a4e6c9408667116a3a0c7428f8908e23edc89f92fd251e1f6445f4f89a13222b478f87d9117d426684c8667116a3e247ce847b08e2231495f873d1fa13e767c48f9d1d063a147948817217a420c45992bf227d3e2633388b521323e2486a88be9f132d3c98792eb1f163d8450d91f71f1e3e2484f8af11ec62d7c3338bc7116a3e7484c9137115e4dac45e8e891d0636447768817217a408c91090f3232a22cc5c78f2d230602244548daf26263ffc04b8b5b2076471c8149039237e39c48878f1f223e4724408916b1e9239e497090551d9238a47218ac9235639642fc8e731c724a1c93e907515fa069c71293251f6a22fc89793690cb23d9c3d68b57204e2da4215842d23de4a0c96292cf23d24cfc79590010176395439f88bb260e4952800d00111763cc49309108a00322f49099001048609dc13a90a3183a43049398fdb1cb939c67ce8667102e42f445790f311523bb48119183012e22cc6d78f2d232a431c91088b521324dac45e8e831d1211ec1da8471117e23143dd8fdf10ce3e5c45d90091ce2) (ReplayFast.packedGroup 6 0x18e440b90f3115238e485f8659116222fc3dd8e811d0a375c7438d910e5a3bac77c90ad0efe4c6c73f937120621d4c74a9115117630746028d851566482c5584d85a02a35f478481a50cb22da46d19137159219a450d92b11f1618e440b90f31152449457e910323ba40ec6c288b11df2333c88b8c49117a3c8c83b919525fe348445f8f651576455c7bf8ad125062d5c5788c0f23de46bc612909716b64cfc8d991c1207246e462091bb1bf6408c85e8089230622cc5c78f75245641d44088efd255e355c73390e29bf73c2445e8d21026206146fd92af1aae423c8718ed09ff7199c80a872d1d023a1c7fd90cf26364784462517d902644fa784cf5b1a89449e8938f08a59b43249664df7a02a22cc0d482071bed36e6457842f1b71407e3318b4ea65b312445e8dc51b9248ac7c64f079f1e427a873c16321cd3b7680a810500b2069c76e4d7d8cce2f1a80ac6671169474e8d6936123a541ae46288591c1241ca82ec8131e513926724913e9ef3470481c5103a0ee37ac5af91b5238e2da45ad9103235e2aec7bc4f5b909e3d6a6dcc4191b714ab63998819255940764598e0920393d6e45f8f5b115a41748358e29109621443bf8f89202a35f443c888d21e13d6e6be905d202a199c45a847920d638a432c88b121323d6c7f680fb020a198c4578f0707964d7c45e92ff232a3c8c8928e67265a22ec181908f203e21443bf87790eb640c48718ed107d645f42058ed5240e497412b825f04de49fc1468e27118e068c8bf50e3917a438c19192aaa417173c2e288c89eb722a46be86631eb53c1e6be905d202a41ac7148f070efa1d2c7ad88a91fda445c9af50159afa4054456920b20aa0ed48c688bca41735f480a88ad20d638a4331920b26be36a445e91171eb622a26d4d05d20d638a480a88ad1afa23142378663115e0f2c33388b50cb222c410a88bf26e222ec7a8919907ca482c9af8f231b52443493b8e0d0efe46548478feb2282496c70f9042a65b38a49b888be9b5322bc456811b218e36a493e520ba02a22b482e8d7d0cc622bc1e5906b1c523cb4811812f1152482c7bd90af265a3c1c45e88bf26e222ec84790210cb222c2810cd7d118a11bc45783cb0cce22d48358e29213208541f2919526723b4c8a09020a02b405433188aea02b198c8358e291cbe35f433388b507962314237906b1c5240548ae884b0cb247844588fbb044a4c2c1f288a9026e221c8998fa29afb212c794506b917e199c83588b51afa40fc456506b917e41ac4568667207e22d2835c667116a22fc81f906b10963ca2835c84b20d64dac45e506ba0d622cc8518e8d0cce22d423c914d2172417445f937b20ca3a4c7a08ea511761cdc78086ff09924d6492a88791fca3af474a8e7d1d8e3b5c988933b0b324a1473485d89d4b41748328f4120d622cc8518e8d26f63a9433388b5117e11e47d6914d21720f2c4288e0b21c644cc2078887118a49949a787cd0ed64bb49c58fe51cca37cc9c34e0ba0d622cc3348ea5211e0c0c7528667116a11e48a690b90796198c42186591162382c8ca92071caa2314768885907d63fc4205875b253941964288ea520ba428c33388b508f20f2c45f93711176423c181937b0cd23eb483281a703461de491091f91d223cb403d923b1e4619644588097240e4acc6f49252a44341747528667116a22fc23c83cb0ef21c0c3bf9371117619a48a6937b0cc648849af8f2d26663ec49b78fe123114886752901f20d622cc8518e8d26f6199c45a88bf08f23eb48a690b90796198c791918f24424c8c7f088431162382c46288590eb24e648775221a172488493e93032406436a851c6631eb622a2746c667116a22fc23c8ea71d52453491b888724061964458506b8cce22d423c8f770cb222c2752c663115d417633388b5020e41744568ea50cce22d46be88bf08ee453485c88430cc619647008f5b116223144548f77240641ac3f187e71166391c86e87d1269e48dc9c585991be63f2c7938e8c9eb722bc1e590f29d4b212c794505d917e199c45a87d91c8e1eec8b153959f9637cc462939520b93aee7a881ad1d753f4e7e98fae9d5f22ec60d8eae9c3711ec33381a51ff5485e7b09217116148f63b3923d1e8a386c7528f5aa197432c45f5351917a4d448a190a2a46b3a147408e87118a216480750cba196199c45a9235219e4df46d78e811d0e44047fd931b23c223129bec667116a432c91a90cf26fa3fec9b8537d8cce22d49be90cb246a433c45d8ffb1fea3afc45e51018cce432c45a9235219e4df439b872d1c1a22ec6d79101212548d633192349d7f3afc979517ba21e45ec8545235a46a44cc33388b50cd2443c2388859118948d63dd8667116a386423888c5246a38a44818479263e22a49be91a1102e4a8c45d8f3f1fea22f28d0d0f326f94c7e4628daf1d0e3a04396931aa46b199c81f88b4a36f23147698fdf236d4df633188aea197432c45f937d207d36be8929128a6fb4df433188aea6fb4df46d7866711694df67718e291cbd36be08388bf0f763cfc45e8e29030e062c3338daf26fa4dc43bf88bb246a449498f912923423a5c9d090229b5f36bc81a937120e6416445d53a19f3e4e829bece290e6e1cb439988bb26fa48d2864c3cb102e432297bcebf25ee22f27cfc8170796214a8a0c40f22823e7c7d752cd881e)) (q (ReplayFast.packedGroup 6 0x3ada862cf73118a364c9b590991fda4d7c45f865926e23a6c862887b241a23143b388bb222e22f484790bf1e464bdc80c88bf0f7640ec7e78821111622548a388b320d648dc9608e65240a12842ec5147a1da06a48a3908706464aca74dd20d118a364c84c8fed26be42fc71c88bf0f76437474d8fe51c1e1f449cc5153a38e440c5af915315c23c827bed1371efa477489e8b90a6d7364c45f937111763fd49b588bc9ee719644588d930cd2490c85c8f73117e42648bc88b3246a391c80b88bd21a63bfc39f87331152416c9b250179c8e490c85c9179116648d47fa9099275645e4459924321723dcc45f87bb24064e4480b917d1c9244a49918121240a221c250934f0bb1372e99c8ed3207620649cc5393a1ca3d54618922b25224e4c8048dcb1da1391e6c98f73117e4dc445d536581064d9401a81db01793926459900f1d0e39226c9c8c51b2622fc3dd8e471c36205c997930f01123be490e916506b248b43348fe321ea02e492290550fae3fa40c188bd20ce211c90f521d9c36205c331930f01123ec490e8ee91c8e364c91f904d217221d4792901c9c37391c46288bf0f76364c79486690cb2459470d8f831162437485c8f771fca22cc3f187e70fa24d3c9019237271639942ec8fcb1be63c9c4548d9b21113ace45488c5255a3acc87d900f1c12453c71c8e311ca23b7c8fe530fa6d64c3c8b28e5d0cd243d272ec8bd261e39748b28c491026485c4088663102e43cc4548e47118a22fc3dd8d93203e44dc3e687d910ea46ac57e8e1522be4914564866920324bdc7c98a1b1fca19649848deb25623d943f787e71d7222c45b48ee722de2d7c55d91031efe465478a8ad1238a2d5c83a8af123de47648d7933f16b646cc7bc9201237e46e479591bd188246444598b8f26ea375c77d932d22b6488c81751919026485c958910316d23e4c55d8ad115e246bc5ad91b31ef23d947bf8b5723de48048dc8f1520ea476499f8f2b188237ac5af9137238a46fc8de88b1266e45dc0d4919102623bec9d88f8c9c2b19a470a530f9026204472388bf1b2648fc826930f217221d43e688b31c124e2a997c663102e43cc4548e47117e1eec6c982ff06b622ec997923f209a13246db91d29f43333c7d08cd320163c1489091cf222a44e48f991e519a144f671592eb238e440c5af8afd227a3c8287ad0f5226145ee759914e9dff445c9d5935e9b6f3ae49a785d8a05f4b042ec51e7a3d2479c5c88e2b205d4c2645f93091b6d444690091109bcb22b40908f290c723794899887f20aa35fc77f92469bcb3ca431c8de5115222b409090c7226245ec98c8f23268a491479c9249118a07bc79d88b2a54322cc81b862325414d8683b93611bb935fe456920d024235fc9234fc3825e3f0a6ffd2ef267e37fa888d33f2221413645f87bb22c54d569aa904ca3a722fc37f8fe4a413482445f4d7d9afa474a997c667265d45ee333917a9c37386c80a4f379e6e405275dc6671d7538067009014a7134e2480a4e5d9cba40529a7d34f20294e8633393a09eef199c7bb4eff8cce3bfa81fd03f2029405e33390169b4f369c80a4f9b9f364052921c667248538563338e15202944ee89d90149f073e0c80a51919afa46429a2d0150cce4d129bfc66726fd457e333915ea3ab35f48ea52258cce48927f1cfe320293c267848dec9c8b391480a4f518cce3d4286ad0d52029443e333910e9f7b199c7de4f919afa3e4299fcd7d267d4c169829014a70735f49c153439e124d0a723ce47202936663338d989ebf3d7c80a4d7f8cce35fa7dbcfb720293dce7b99014a17342e480a51318cce443a901d20320294c566be9314a55f3c2495751db9afa476a977cd7d25dd46068c09014a2f3199c8bc5051a0a24052816d02d20293c0e1069014a5ef069c80a501983464052872c10520293d5607d9014a55308bc80a507f88ea40526c9c107202943b61039014a143085480a52458cce491287ec66724854dce2389014a41b069480a523f8cce48fa8b2c47b20293ce679c9014a41348248b287cf261143ae8758663115d43ae33390eb241a22b49b98e29102e43f4399872d2142196445850a1a02a048433181a5040e42848768d93085e3cb4454935b20fd43ae8758659116143ae90688ad0cc643aa906d20d21fa196480a8667102a205c4588207217a4aa40af9224a1fb405433389350cb2198c81d88b1115e3f3c87e81a91eaa421c0ad8159244a028c87252a99162205c40a90bd255222bc0ac81c101464062906d20d1dc624fc45d92f71e8a426432c88b0a41b175445f87d92419430e86188ae9eb73d6c781503b9eb6214a91ec77124794d6e84c935a9e8b1dc47a250f3a1e622ba82cd12520b13b7e7a08edea55b3dec9564f03890211fa8e7cf09239e3c0a890cf09224147166be91c520753ffe6be8fff207547766be91dd20753df66be8f7d20753c0e7848f0322614ac69588f8aa5d74bac7c54f799afa3de2737cd7d1cdd48066be9200a63b35f498e4ef9902e20548114f0b9e161df287ad13310fd4c3e3338f770cb222c26ebcd7d25de46448f58dd723ea4c3c87a539d917e4c249ce4e85a0c646da6ddd0f3115d3a6609b8e989ff7047c0d590cc9d0340547408e870cb220f44588ffb20a2369c7db82151b7622ca7fdd0151ff61cb49af8e85118a1d4489d4e85a02a) (ReplayFast.packedGroup 6 0x19a489588ad21ea22fc7478659116242847cd87791002345c6908d571e52204c8a89331115241cc81b931b222a4abc8e6913b22aa3a546028b6925f22d3c89b8e2b25d6286c7b091f71f1e4d8457e8deb16be46d48ee8f0715e24c4c5ad91b31ef246fc6c89371183a20443e691ab199e415440b8de5248e04c46f38ff91d8a44427decedd1d1e196445890a11f36333c7b08b690cd2286c8a68fbd23c23a047aa8ac920323cb47c89291245602540188d9d017944ae45f86690fb243d28a8d2f922a219644585151916644cc4568e8f1e063ca440b9151218642f40d4912b02623f0432c80891d1e3c0c70b92110152107488751338cd243d43ec88be9d1f3a3c89991730cd2443a8b9c8c51d1e22fc3dd917310f221dc8838889207545ce8b98ea91d5a19644588f0f1d1e44cc7b98879260945ce7b98e8f118a3c3c45f88ad22e648243b38fd50ee23b2c45e87371176423c39f86692266397c96c90b9111e441c91e9055224a46144548323048a00d46cb9012a5b33dcc45688c524121dc472f876720623b2c45e87371176423c39f88bf1e1e19a474792d91d9e49e485393011dae42ec4548eef1e4641641228035023e404c05e9227202237846ca8fc4a4f3231441087e724f14b6645688c525b24a3c831919d214d3f5646286750cfe219496c8ed720c646764109278a2e72314747885911653c3e4628e8f1ee622b498b85951e1e22cc4338865241245cc8ce8fd50bf620847a28f9e9e1f3dcc45692c3035219644584e8f9d1e3dcc45688c51e1e3ab47558ea727393c3e45f88b31ee622b478787d91f093c3e8ce8f73118a22b445f90a71e1e20447c4519d917e3dcc45688c522e616548534e8f9ee622b47c488bf0cb222c43318f73102e3a3c8ce88a89f133e2445f4f739ee619644584f739ee619a48758e451ee6435445f50eb8cd23dcc45f90eb226644c443b90d4a1d73dcc45f90eb10264352875cf73117e43ac79e8b8f1166432c57e88c51b2619a450d8f61256238ac8fb8f8f26c237ac7978f0715e24c4c5b08fff1bfe368c5ad91c71cde46fc31c88171b76426445f91a523e6333c8f891a326723b4c7ef91b725a6437c3f1906316d24dd48d5916f23662bac8d6931d1efe47d48dc8b5723da47ac6be91e925de4cfc77d8f2b187a31047d38d21239a448498d8f0525ce38a460e8d9921562b2498a51a39e7a2e3c45990cb15fa23146c9866914363d849588e2b23ee3e3c9b08deb1e5e3c1c578931316c23ffc6ff8da316b6471c73791bf0c72205c6dd88a91ee622fc8f98ccf206e468c8578e871aae44c471792a11ede22f49708b6920aa1f3479b91ab15923d6c9a191d5256e3da2743cdff0c72205c6dd88a9215e3cf44598e8722fa3cf44598dff118a18e440b8dbb11523a1c84c88bf0f7638a47a08e931b3221ec83d91071c723ae49cc4dff917e43547b94d7da56247dc7838aeb1afa3dfc8fa8b5723da47ac8f48dfe9f630f540448fb09e7b3dcc45f8f3d21d7204486a4f3d8352231484c8f73117e1eec79e887f21d64cd486688a927124c8c86393391da63f7c8db86631dd6208c3f78f9f22563cb40448db9227638a47a0922527324d047208e39272a49c2863d389264623140d48f3d10fe433445488bf1ee643ac8578e870f764cd47b7935b20e649c47a08e392732441a9c4c1a91e7a21fc7b99389087a431a866c083025e43328ded1b9237a30448938f1c9e7b06a484c8f73117e231486a93311e7a0224760917722de468c7425177917e1f6457e8f7321aa368c3348a1b1ec24ac48bb81211592440c99b87cd235639ac7bc91f71d8a48048dc887b1aae479c99f8c110cb24cdc57e91d716be44dc4628d930cd2286c7b092b1220647147358f79237e47cc6678b6923b6495c9a14f73917e23146c98669143647cc6678f731aae417479492f92262204440b8da3266244cc87a91371152386471790550f9a2bf46bf88bd189246ac5648f931bd62d7c9b590991ec24bfc9588f651576440c7bf8ad1238a2d5c57891af16b64da47bc91bf0cb22da48f79201212e4cfc79590ed21fa48fc82892f71eaa4dc47f69343117630747848e8122fa450c7ed81311166439c93e50eda13242e4876900f1d0e38d29b5c65911613dce45f92191ee619644584f739ee622fc3dd88c51b2642649b58e2920a2369c7db8f411d2622cc91a9265208a22a49d593811c1e3f94883876b10f242da707c8bb213223146c988bf1c52411445493ab1d263d0490687bb1c1e367c3b8933921ba47f471c848f1d6a494482f918f0dce49ba8fec8a91c1e47f49cc8f27091245ea6cfc8a9117642649d58d9f231a463c9018811110d463e45e88bf118a383c90687bb2732463c9384d9f918a364c45f87bb1b3e21ec81d5381915222cc90688bf0f7623146c9873723f64e048e984c926b222347078eb30bb2398483150458f7619a4041812f208a433477c81db20764dbc45d91fb1b3e474a932d36b1b4e22cc7db923522aa41444098d93118a22fc3dd8e0d2076480c44392651b3e37029b5d36b118a364c84c8fed1d361dfc3968733230244fc45951819b261cb4399936b117e4dc445d90ed20e646049ad4e9b9ee64dac4628d93117e42647f6935f241a3a6c85f8e390f761d643a88767218a441c4498e0f1b963c9c8fe903b1f3e4e6424486391b76))) (q (q (ReplayFast.packedGroup 5 0x41cc8cc908501a6403483751999d1e44dc9b98e0120a23b2c45681a9219a22a483991990822490c80c88bf243248fc87287bb1c1a462c86987792076081445e8fcf02f2451a8cccecb115a44dc0d490cd11523a3c20893732486414440b8639233242f483981771e3547ee32c88b09d9722fc3ec8ecb117a22fc8fd88bb1e9a432c8b088a9048a44dc33480350106423c3dd916320623a3c9b9865911623d447fd9289262e412c8118137207e1cfc05e90110646481a81fc8bf1e9a432c8b088a90f76380489b8083251240fc7149023026e43c47478f850cb222c47fd935521423b2c45e91fb1176423c9b986630efe3aec44d921b24b54a2689b88bf207e38a47a690cb22c222a404191fb117600d476588bd048a4a243dd9163102e111422188870cfa45627a6cf4d11763c0c84c865911613c0e74788b31e063b2c45e88bf0f7644dc84793390cc619649bf93ad21854dfe747913711664dfc76588bd0cb222c40d48f5f02fa3c0c2089085258622fc3dd937324220c8c6f887d921e24a3c6fb8fd324c637e47e792cca67344dc76588bd211e22fc99c8ee522e2415490c83af0cb237de45f87bb21e23a3c89b88b308223c0c9b988b1242206a46fb92c3210a4a3c6f8904f07da3f4a8b8d3391dca44dc76588bd211e3a3c4598f0322e20c8c32c9210a2e322fc3dd9171230a3d12949ce8f0cb222c48508935226e4a4c9d6d3ad1f3d4a4e89b83d51d1e4dcc70086591162428482889350efe3e7c90d8fcf112e4a4a89dce8f226e4dcc334865911624284828913b126a0f549d084331bde3f3c44b8fae9b9f373c84f88b0a047198c8114e01a26e3a3c9b98e00a26f44dc4238f28a26f19644588e8f226e38a483f90a1229941fe83f9133115941fe7478d2120fe333c89b8e29117e19645b492f9169e45444588e2b25d619a450d8f6123ee3c1c7c7936115e24c4c5ad91b321423ca440888171aae432c97f8d99226243d48ca934515fa2b24227844b089211343e687d722a6406497b8f7d222a345465e91ab117a31247bc92af20ea46fc8e6912f1f222d5c6198c31245642548f7828505224764900911d267e305481690871e563d0c0fc8f67270610ac7788eaf258e40248e5814ea26f22fc32c8b6925f22d3c8a888b11c564bac3348a1b1ec247dc7838f8f26c22bc49898b5b23663a3c8508f291026204440b91371aae44ac4568afd266237ac87a91951f3622a46908b5f0f9a1f5c66793710ef241cc8da91ab117a312445d8801206e45548ee8f791dba345c6c8931b1dd646fc88a92af239a3ef474a920d20324aa45648f91186630c49158285052236748c193529d2b) (ReplayFast.packedGroup 4 0x3cbc7ff91bf26e2307445d8d21199e200468b8eeb0e663dec956877f275a497c6f3921b1d8646f483a92b5239a47d48f592ef1df630f48d491df19aa4d44768921307de38dc77b9393269a4bc47d053518e6622f476588ad226e22fc747937324324144191887b26a24812775d1fb219a22cc8568e8f226e4dcc700905121323ba47fa918d117a22fc9b888bb1d9622b490c93910efe4eb47758dc7081e0c8c929915921923a5c9ad4eeba3f63a3c89b937320a2433445990991dd23fd49c893ad1dd63b429d6c8bf0f7644dc9d691949dd744dc747937320a247ec84c90cd11663ba47fa8eeb275644fa872d031117a22fc7009371117644dc8728f551d9622b4747937307a604c49728243232a3f2405780b120264d7c79190e324fa49fc7688d8f1b7e43da856ce8f226e4dcc700905121323ba47fa93910ef1463670088bf231a250c8568efe9feb22fc7008e8f226e4dcc828937111763b2c45687bb11523fd40418e991ff622f48c6894321a6448c3e98f0b0efa1ccc7fb91b124b53ba645f8e0126e222ec76588ad226e3ba46e18dc507aa423c45e918d128642b477f905b1f8622a2866d1fb1c023b2c4569137117e3a3c9b9905103524334454865926e241cc45d8fb1211e4e32839cecb115a44dc0d490cd11523a3c208937320a2)) (q (ReplayFast.packedGroup 3 0x22c2828c6630cb23a3c89b937320a247ec84c90cd11663ba476588ad117e48647fa918d117a3d846e38dc9081e4e44929913b25253d8645f87bb226e3a3c9b98f6121e248fc8288ecb115a4864921901923f6426486688b31dd23fd48c690ad21ca3bac7fa8e8f226e4dcc7009051117e1ccc956877f275a3fdc90d889b20de06ac92d4f619d1e44dc9b98e010cd2414492191fb213243344598ee91fea46346248b8f1d962bf45648a1b1ec24ac483b8deb1c5647dc7c78dcf15e246bc5b08b69236a39bc5a78b5b23664c748dc88ad247e22fc90c9019215a43948028f7f16ae47bc8f4933f1e5631048dd9031117a) (ReplayFast.packedGroup 0 0xee31d1e44dc9b98ecb115a414490691e0a0a33a3c82890a10cb2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x12200000210000000120102000000000000010000000000001100000002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x12200000210000000120102000000000000010000000000001100000002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x12200000210000000120102000000000000010000000000001100000002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 56, 60, 112, 169, 176, 185, 188, 220, 225, 249, 253, 256] 0x12200000210000000120102000000000000010000000000001100000002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 88 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 23) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 23 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 92 ≠ false
    have hv : Q7.OrbitH7.ext p d 92 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 124 ≠ false
    have hv : Q7.OrbitH7.ext p d 124 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
