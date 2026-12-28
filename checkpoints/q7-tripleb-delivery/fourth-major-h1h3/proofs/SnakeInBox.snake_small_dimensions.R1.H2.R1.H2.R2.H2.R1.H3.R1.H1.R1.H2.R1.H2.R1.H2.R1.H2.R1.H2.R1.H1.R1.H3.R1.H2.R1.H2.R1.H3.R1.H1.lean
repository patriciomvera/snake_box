import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x79072)) (.fork (leaf 0x102a03) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xfb5ef3dc)) (leaf 0x1121bf))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x11f80e)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0xd619431843) (leaf 0x12d653278)) (leaf 0x3e86f0dc1b63486509a)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ba36c4e89b)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x11161b268)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xe05b9370)) (leaf 0x1ee2fc5b837)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x145683504)) (leaf 0x1ee3cc71873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x15a29416825)) (.fork (leaf 0x15a2744680d) (leaf 0x1538f6))) (.fork (.fork (leaf 0xb212423809) (leaf 0x106605262)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xd45a1246)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x13a66d280)) (leaf 0x1da3a4728c5)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0xb4d62234)) (leaf 0x1ba2844e81d)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x11de34270)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x12a824)) (leaf 0x1762cc4d83b)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x153ea028e)) (leaf 0x112a23))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(filled h 56 (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 21 4 (by decide))⟩,(bitC h 30 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 35 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 27 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(prev h 13 6 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 42 5 (by decide))⟩,(up h 121 [123, 113, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 24 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(inc h 10 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 39 4 (by decide))⟩,(up h 114 [116, 118, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(inc h 1 3 (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 31 3 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 46 6 (by decide))⟩,(conC h 8 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0xba1340e80d)) (.fork (leaf 0x15224444809) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x130830)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x121892)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x1346614c0)) (leaf 0x1fe37c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ba36c668cb)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1368bc)) (leaf 0x1aa34c62895))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xe5dc4250)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0x1021c436831) (leaf 0x14be9028a)) (leaf 0x1ea3cc728b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1a233c2884f)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x15787e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x10c611266)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0xdbdb024a)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0xf61b43584b) (leaf 0x142854)) (leaf 0x1fa3b4728ad)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xbdd742e6)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x125643484)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x12c8a8)) (leaf 0x17a2ec5a83d)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x15d6b3294)) (leaf 0x2023fc60881))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(prev h 37 6 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 15 3 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 56 [54, 64, 24] (by decide)),(inc h 44 4 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 26 3 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(inc h 12 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 53 [54, 61, 37] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(prev h 3 7 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 33 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 49 4 (by decide))⟩,(up h 128 [127, 96, 64] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x12620c09803)) (.fork (leaf 0x20220430841) (leaf 0x168eca592))) (.fork (.fork (leaf 0x9611421803) (leaf 0xfe5f525e)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x120810)) (leaf 0x34c398570a814e28843026)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x13165b27a)) (leaf 0x1fa3746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1722dc5a8b3)) (leaf 0x1722844c889)) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x113e2043e)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xe35bf24e)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x148689510)) (leaf 0x3d87a0f31c434859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x20230440841)) (.fork (leaf 0x12223c46889) (leaf 0x1558fa))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x109e0c264)) (leaf 0x1ba3346284d))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0xd7da8248)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x141852)) (leaf 0x3d0760e81ca38862064)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xb8d6a236)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x121e3c272)) (leaf 0x3d86f0d81ae3184b056))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x12b826)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x149862)) (leaf 0x1f63cc6d8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 22 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 83 [84, 81, 87, 67, 115, 19] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 36 7 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(prev h 28 4 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 14 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(prev h 43 4 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 25 5 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(inc h 11 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 40 0 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(inc h 2 4 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 32 4 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 125 [121, 109, 93] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x13e25c0f817)) (.fork (leaf 0x15623c45883) (leaf 0x1518f2))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1035ff3fc)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0xd0d9a244)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x1376674cc)) (leaf 0x3846f0dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xb0d5a2b2)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0xba1642a815) (leaf 0x1378be)) (leaf 0x1b23544a855))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0xe7dc838e)) (leaf 0x17a2ec5589b)) (.fork (.fork (leaf 0xf61dc39833) (leaf 0x14f69728c)) (leaf 0x1ea3545a875))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x2023f44087d)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x2b9))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x10e615428)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x12681c)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x14267d4f8)) (leaf 0x2023c4778b1)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x11e80c)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x1021842f859) (leaf 0x12964b276)) (leaf 0x1b23544c859))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0xf7de825a)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0xfa1ec3986b) (leaf 0x14b8e6)) (leaf 0x5702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 23 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(inc h 9 3 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(prev h 38 5 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(prev h 0 2 (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(prev h 15 7 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩,⟨⟨(up h 57 [59, 61, 25] (by decide)),(inc h 45 4 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(prev h 26 7 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 41 6 (by decide))⟩,(up h 120 [119, 128, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 34 5 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 20 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 50 1 (by decide))⟩,(filled h 22 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x640a813024043084)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1021041e831) (leaf 0xfcdf225c)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xc758723e)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x12f65727a)) (leaf 0x1ba36c6a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x17a2d4568a5)) (leaf 0x1722644b889)) (.fork (.fork (leaf 0xbe14427847) (leaf 0x13583a)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x12789e)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x146685508)) (leaf 0x1e638c59873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1622b41882d)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1548f8))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1328b4)) (leaf 0x1da3346584d))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0xd5da4346)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x13b66f280)) (leaf 0x3d0760e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xb6d66234)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x11fe38270)) (leaf 0x1ee35c698c7))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xeddd4254)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1566a5290)) (leaf 0x3e47b0f41d03605c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(inc h 21 7 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(inc h 6 5 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 36 3 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 76 [75, 68, 92] (by decide))⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(prev h 42 7 (by decide))⟩,(up h 121 [113, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(prev h 10 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 39 6 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 1 7 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 31 7 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(inc h 17 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 47 4 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0xde13c1780f)) (.fork (leaf 0x1922a444809) (leaf 0x1508f0))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1025fd3f8)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xced96242)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x13666527e)) (leaf 0x1be35c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1be36c6b8d3)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0x1a214426811) (leaf 0x117e2826c)) (leaf 0x1ba3646a855))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xe6dc638a)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0xf61d439833) (leaf 0x14d69328a)) (leaf 0x1fa3d4728b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0xde1ac33863)) (.fork (leaf 0x1aa2d44c895) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x10d613424)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xdcdb224a)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x14167b4f4)) (leaf 0x3dc3f8780ef1d43985706e)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xbfd782ee)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x10815f) (leaf 0x13b846)) (leaf 0x1b235c64859))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xf55e3258)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x15e6b5568)) (leaf 0x87))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 23 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 8 6 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 38 3 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 29 5 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 15 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 57 [58, 61, 25] (by decide)),(inc h 44 7 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(prev h 26 5 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(inc h 12 6 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 41 4 (by decide))⟩,(low h 119 [120, 117, 115, 127, 87, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(prev h 4 4 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(bitC h 46 0 3 (by decide)),(pinD h 34 0 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(inc h 19 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(prev h 49 6 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1322240c809)) (.fork (leaf 0x14624c41803) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xff5f73ec)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0xcad8e240)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xda1a432825) (leaf 0x13365f4bc)) (leaf 0x1c237c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1f63cc5d8b3)) (leaf 0x1b627c4e89b)) (.fork (.fork (leaf 0xa213c26811) (leaf 0x114e22442)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xe45c124e)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x14968b514)) (leaf 0x3e87b0f41e6388690b2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0xde19c27847)) (.fork (leaf 0x16224446889) (leaf 0x15687c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x10ae0e264)) (leaf 0x1ba3344684d))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xd9dac248)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x13de744e6)) (leaf 0x1d239464869)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xbbd702de)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x13a844)) (leaf 0x3d86f0d81ae34863056))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xf15db256)) (leaf 0x1822f45d8ad)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x15aeae292)) (leaf 0x3f47d0f41d83705e07c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(prev h 22 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(inc h 7 5 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(prev h 37 4 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 28 6 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(inc h 14 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(prev h 43 6 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 25 7 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 11 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(prev h 40 4 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(prev h 3 3 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 33 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 18 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 48 6 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x19a2b44688b) (leaf 0x1528f4))) (.fork (.fork (leaf 0x101147) (leaf 0x1318b2)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xd259d338)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1386694d0)) (leaf 0x1111e3)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0xb2d5e2ba)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x11be3026e)) (leaf 0x1ba3544a855))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0xe9dcc252)) (leaf 0x1f62fc5d83b)) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0x14785e)) (leaf 0x1ee3cc6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ba3544e895)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x63e))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x110619268)) (leaf 0x1e234467851))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xdf5b736c)) (leaf 0x17e2e45b837)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x144681286)) (leaf 0x1ea3cc71873)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0xc357f2fc)) (leaf 0x1662ac51883)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x13c8c8)) (leaf 0x3e86f0dc1b63284d05a))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x12e82c)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0xf61cc3583b) (leaf 0x161ebc576)) (leaf 0x6a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(pinD h 24 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(prev h 9 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 38 7 (by decide))⟩,(bitC h 48 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(prev h 0 6 (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 30 6 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(inc h 16 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(finish h)⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 27 4 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(prev h 13 4 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 42 3 (by decide))⟩,(up h 121 [122, 113, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(prev h 5 4 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 35 1 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(up h 61 [57, 53, 29] (by decide)),(prev h 50 6 (by decide))⟩,(filled h 41 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x610a212422843084)) (.fork (leaf 0x104a07) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xfbdf03de)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xc658523e)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xe619431823) (leaf 0x13d84a)) (leaf 0x1c23746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1be36c4f89b)) (leaf 0x1ae2dc4b817)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x111e1c268)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0xe0dba372)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x145e84506)) (leaf 0x1f63cc718b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0xde19c17827)) (.fork (leaf 0x19e27c4788b) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xa212422809) (leaf 0x107607262)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0xd55a3246)) (leaf 0x3603c0600b115c2a048030)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x13ae6e280)) (leaf 0x1d239462865)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xb5d64234)) (leaf 0x1ba2744a81d)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x11ee36270)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xecdd2254)) (leaf 0x1762ac4d83b)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x148860)) (leaf 0x2023e47b8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(prev h 21 5 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(inc h 6 3 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 75 [91, 107, 11] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 27 7 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(prev h 13 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(prev h 42 6 (by decide))⟩,(up h 121 [125, 113, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 24 7 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(inc h 10 5 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 39 5 (by decide))⟩,(up h 114 [116, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 1 5 (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 31 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(inc h 17 3 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 124 [123, 128, 92] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x15226444809) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x101dfc260)) (leaf 0x1ae31c61847))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xcdd94242)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x134e624c2)) (leaf 0x1be36c6b85f)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b235c6a8d3)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x11762726c)) (leaf 0x1ea3746c8d5))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xe65c5388)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x14ce9228a)) (leaf 0x1ea3cc6a875))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x20238440861)) (.fork (leaf 0x16a2744a893) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xa213425845) (leaf 0x10ce12422)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xdc5b124a)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x140e7a284)) (leaf 0x1da3945686d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x11d88a)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x126645274)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xf45e1258)) (leaf 0x1fa2f45d8ad)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x15deb4566)) (leaf 0x85))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 23 3 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 8 4 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(prev h 37 7 (by decide))⟩,(up h 111 [109, 107, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 29 4 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 15 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 44 6 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(prev h 26 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(inc h 12 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(inc h 41 3 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 33 6 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 19 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(prev h 49 5 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x18620c21803)) (.fork (leaf 0x14622c41803) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xfedf63ea)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0xc9d8c240)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x132e5e27c)) (leaf 0x1fa3746d89d)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ea3cc5a8b3)) (leaf 0x13e2744d893)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x114621440)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xe3dc024e)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x148e8a512)) (leaf 0x3e87b0f41e638859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0xda19426845)) (.fork (leaf 0x16224447889) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x10a60d264)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xd8daa248)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x13d673282)) (leaf 0x1e23a4728a9)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0xb9d6c236)) (leaf 0x1be2fc4f81f)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x122e3e272)) (leaf 0x3d86f0d81ae3484b056))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xf05d9256)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x159eac292)) (leaf 0x1f636c5d87b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 22 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(inc h 7 3 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 37 3 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 28 5 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 14 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(prev h 43 5 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 25 6 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 11 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 40 3 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(inc h 2 6 (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 32 6 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 18 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 48 4 (by decide))⟩,(up h 125 [109, 93, 61] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x103e003fe)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xd1d9c244)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xee19c31847) (leaf 0x137e684ce)) (leaf 0x1e6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0xb1d5c2b6)) (leaf 0x1b627c4d81b)) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x11ae2e26e)) (leaf 0x1ba35462855))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1298a2)) (leaf 0x17e2ec5983b)) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x15069928c)) (leaf 0x1f23dc6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1da3345688d)) (.fork (leaf 0x13e2644b893) (leaf 0x2bd))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1348b8)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xdedb624c)) (leaf 0x17e2e45b897)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x142e7e4fa)) (leaf 0x2023c4748b1)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xc2d7e23c)) (leaf 0x15629c51883)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x12a64d276)) (leaf 0x3e86f0db1a43284d05a))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xf8dea25a)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0xfe1ec3986b) (leaf 0x1616bb574)) (leaf 0x5b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 23 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 9 5 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(prev h 38 6 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(prev h 0 4 (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 30 4 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(inc h 45 6 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 13 3 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 41 7 (by decide))⟩,(up h 120 [116, 128, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 5 3 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 34 7 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 20 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 61 [63, 57, 53] (by decide)),(prev h 50 5 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x2022043c841) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x12f82e)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0xc7d8830e)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x13065927a)) (leaf 0x1ba36c6a89d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ea3945a8a5)) (leaf 0x1422644a889)) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x11361f26a)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xe2dbe24e)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x1448d8)) (leaf 0x3e87b0f31c434859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0xee1cc1b833)) (.fork (leaf 0x11218f) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xd214424809) (leaf 0x10960b264)) (leaf 0x1ba3446684d))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x124818)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x13be70280)) (leaf 0x3b0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xb7d68236)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1398c2)) (leaf 0x1ee37c6b8c7))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xee5d53a8)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1576a7290)) (leaf 0x1fa3ec6d8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(prev h 6 6 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 36 5 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 76 [74, 80, 68] (by decide))⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 28 3 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 14 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 43 1 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 25 4 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 39 7 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 2 2 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(prev h 17 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 47 6 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x13a2540e815)) (.fork (leaf 0x13623445883) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x102dfe3fa)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x122814)) (leaf 0x1622b45588d)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x136e664ca)) (leaf 0x1fe37c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1f63cc6d8d3)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0xe615429813) (leaf 0x118e2a26c)) (leaf 0x1b235462855))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xe75c738c)) (leaf 0x1111b9)) (.fork (.fork (leaf 0x1e61d439853) (leaf 0x14685c)) (leaf 0x1ea3946a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x2023c440871)) (.fork (leaf 0x16a2744a815) (leaf 0x2b5))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x10de14426)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xdd5b324a)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x141e7c4f6)) (leaf 0x1181ef)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xc0d7a2f2)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0x10aa13) (leaf 0x128649276)) (leaf 0x1b235c4c859))) (.fork (.fork (.fork (leaf 0x10813d) (leaf 0x12d82a)) (leaf 0x17a2d45683d)) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0x15eeb656a)) (leaf 0x4f01e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(prev h 23 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 38 4 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 29 7 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 15 6 (by decide))⟩,(bitC h 27 1 2 (by decide))⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(prev h 26 6 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 12 7 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 41 5 (by decide))⟩,(bitC h 54 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(prev h 4 6 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 34 3 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 3 (by decide)),(pinD h 20 0 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(prev h 49 7 (by decide))⟩,(filled h 14 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x19222424809)) (.fork (leaf 0x18628c41803) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xca13422843) (leaf 0xffdf83ee)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0xcbd9031e)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0xd219422825) (leaf 0x133e604be)) (leaf 0x1c237c6d89f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ea3946a8c5)) (leaf 0x1b62744d893)) (.fork (.fork (leaf 0xc214427811) (leaf 0x115623444)) (leaf 0x1e636c698c3))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x128820)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x149e8c516)) (leaf 0x1fa3d4798b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0xda1ac2684b)) (.fork (leaf 0x1a22c448889) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x133836)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x12589a)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0xf61bc3686b) (leaf 0x13ee76282)) (leaf 0x1e23b4728ad)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0xbcd722e2)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x124e42274)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xf25dd256)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x14a864)) (leaf 0x2023fc778bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 22 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(prev h 7 7 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(prev h 37 5 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 77 [78, 73, 109] (by decide))⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 28 7 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(prev h 43 7 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 53 [54, 55, 61] (by decide)),(inc h 40 6 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(prev h 3 5 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 33 3 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 18 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 127 [128, 119, 95] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x14227c1081f)) (.fork (leaf 0x19a2b44888d) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x105e04262)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x123816)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x1408d0)) (leaf 0x1d2394718a5)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x11a804)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x138840)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xeadce252)) (leaf 0x1f62ec598ab)) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x152e9e28e)) (leaf 0x1fe3dc6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1be35c4f897)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x110e1a268)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xdfdb836e)) (leaf 0x17e2dc53837)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x144e82502)) (leaf 0x1ea3cc59873)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xc4581300)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xce19431823) (leaf 0x12c651278)) (leaf 0x3786e0db1a43284d05a))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xfadee25c)) (leaf 0x17e2dc4f83f)) (.fork (.fork (leaf 0x1f61ec3583b) (leaf 0x1626bd578)) (leaf 0x73066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 24 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 31 0 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(inc h 16 6 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(inc h 46 4 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 27 5 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(prev h 13 5 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(prev h 42 4 (by decide))⟩,(up h 121 [122, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(prev h 5 6 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 35 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 21 3 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨⟨(up h 61 [53, 29, 125] (by decide)),(prev h 50 7 (by decide))⟩,(filled h 50 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2102202402803004)) (.fork (leaf 0x10317b) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xfbdf025c)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x11f88e)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xd619431823) (leaf 0x12de54278)) (leaf 0x1c23746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x17e2ec4f89b)) (leaf 0x1ae27c4b817)) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x11161b434)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0x2602c0380400620b014010) (leaf 0xe0dba24c)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x145e84286)) (leaf 0x1ee3cc59873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x7e0dc17827)) (.fork (leaf 0x19e27c4888f) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xd212423809) (leaf 0x106e06262)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xd4da2246)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x13a66d4d8)) (leaf 0x1d2394628a5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xb5563234)) (leaf 0x1ba2744a88d)) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x11e635270)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x12a8a4)) (leaf 0x1f62ec5983b)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x1546a128e)) (leaf 0x2023e47b8e9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 21 5 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 35 7 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 75 [79, 107, 11] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 27 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(low h 24 [22, 20, 32, 8, 56, 88] (by decide)),(inc h 13 7 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 42 6 (by decide))⟩,(up h 121 [123, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 24 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(inc h 10 4 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 39 4 (by decide))⟩,(up h 114 [116, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 1 4 (by decide))⟩,(up h 78 [74, 70, 110] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 31 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 46 7 (by decide))⟩,(up h 124 [123, 128, 116] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x13a2340e80d)) (.fork (leaf 0x19224444809) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1308b0)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xcd593242)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xda19422825) (leaf 0x134e6227c)) (leaf 0x1be36c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1be36c678cb)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0xc214426811) (leaf 0x116e2626c)) (leaf 0x1aa34c4a855))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xe65c5250)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0x1021c434831) (leaf 0x14c69128a)) (leaf 0x1ea3cc6a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0xea1cc2a853)) (.fork (leaf 0x16a2644a893) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x10ce12266)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xdbdb035e)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0xf61bc3584b) (leaf 0x1428d4)) (leaf 0x1da394668ad)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x11d80a)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0x125e44274)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xf3de0258)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x15deb4294)) (leaf 0x5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 8 3 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 37 7 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 29 3 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 15 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 56 [52, 64, 24] (by decide)),(inc h 44 5 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 26 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(prev h 12 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(inc h 33 5 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(inc h 19 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 49 5 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x14620c11803)) (.fork (leaf 0x12622c41803) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xfedf625e)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x120890)) (leaf 0x1111a7)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x13e8cc)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x17a2ec5a8b3)) (leaf 0x1b22e44c889)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x11462126a)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xe35bf37c)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x148e8a288)) (leaf 0x3e87b0f41e634859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0xba15426845)) (.fork (leaf 0x14224447889) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x109e0c416)) (leaf 0x1da3346284d))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0xd85a9248)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x1418d2)) (leaf 0x1e23a4728c9)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0xb956b236)) (leaf 0x17e27c4781f)) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x12263d272)) (leaf 0x3d86c0d71a43184b056))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x12b8a6)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x1498e2)) (leaf 0x1f63cc6d87b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(inc h 22 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(pinD h 7 1 (by decide))⟩,(bitC h 18 1 2 (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 28 5 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(prev h 14 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 43 5 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 25 5 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(inc h 11 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(inc h 2 5 (by decide))⟩,(up h 79 [71, 95, 15] (by decide))⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 32 5 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 125 [121, 109, 61] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x4207c0e81b)) (.fork (leaf 0x15626c45883) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x103e00260)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xd159b244)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xde1a433827) (leaf 0x137e6827e)) (leaf 0x1e6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xb155b2b4)) (leaf 0x17627c4d81b)) (.fork (.fork (leaf 0xb215422815) (leaf 0x11a62d26e)) (leaf 0x1ba35462895))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x129822)) (leaf 0x17e2ec5989b)) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0x14fe9828c)) (leaf 0x1f23dc798d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x2023fc4087f)) (.fork (leaf 0x10e195) (leaf 0x2bb))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x134838)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x12689c)) (leaf 0x17e2e45b8a7)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x142e7e284)) (leaf 0x2023c4768e9)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x11e88c)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0x1021842e859) (leaf 0x129e4c276)) (leaf 0x1ba36c6589b))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xf85e925a)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x1616bb296)) (leaf 0x5a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 23 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 9 4 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 38 6 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(prev h 0 3 (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 30 3 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(inc h 45 5 (by decide))⟩,(up h 123 [124, 121, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 41 7 (by decide))⟩,(up h 120 [118, 116, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 34 6 (by decide))⟩,(up h 109 [110, 101, 77] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 20 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(inc h 50 5 (by decide))⟩,(filled h 25 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1021fc3d85f) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xfcdf23e2)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0xc758730c)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x12fe5827a)) (leaf 0x1fa3746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1da394568a5)) (leaf 0x1b22644b889)) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x1358ba)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xe25bd24e)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x144858)) (leaf 0x1e634c59873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x7e0ec1b833)) (.fork (leaf 0x10d18f) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xb214424809) (leaf 0x108e0a264)) (leaf 0x1ba3446688d))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0xd65a5348)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x13b66f4dc)) (leaf 0x3d0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x11b806)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x139842)) (leaf 0x1ae34c63897))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xee5d5254)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x156ea6290)) (leaf 0x1fa3ec798db))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(prev h 21 7 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(prev h 6 5 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 36 4 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 76 [75, 68, 108] (by decide))⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 14 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 121 [105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 25 3 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(prev h 10 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 39 6 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 17 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 47 5 (by decide))⟩,(up h 125 [126, 121, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0xba1540e815)) (.fork (leaf 0x11e23445883) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x102dfe260)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xcf597242)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x136e6627e)) (leaf 0x1be35c6785f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ee3cc6b8d3)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0xe615429843) (leaf 0x11862926c)) (leaf 0x1b235462895))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xe75c7250)) (leaf 0x3703e0600b916c2a04c038)) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x14d693524)) (leaf 0x1fa3d46a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0xf61cc35863)) (.fork (leaf 0x1aa2d44e895) (leaf 0x2b3))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x10de14266)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xdcdb2362)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x141e7c284)) (leaf 0x10d1ef)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xc05792f0)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x10915f) (leaf 0x13b8c6)) (leaf 0x1f23646b859))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0e81a02c) (leaf 0xf5de4258)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x15eeb6294)) (leaf 0x4e01c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 23 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(inc h 8 7 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 38 4 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 29 6 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 15 6 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(prev h 44 7 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(inc h 26 6 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(prev h 12 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 41 5 (by decide))⟩,(bitC h 54 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(prev h 4 5 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(bitC h 46 0 4 (by decide)),(pinD h 34 1 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩,⟨⟨⟨(low h 30 [29, 32, 26, 22, 62, 94] (by decide)),(inc h 19 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 49 7 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x15222414809)) (.fork (leaf 0x18624c41803) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xffdf825e)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0xcb58f240)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x133e6027c)) (leaf 0x1c237c6d8cf)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1da394668c5)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x11562326a)) (leaf 0x1e635c69853))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xe45c1380)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x149e8c288)) (leaf 0x1f23d4798b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0xa213c2684b)) (.fork (leaf 0x16228448889) (leaf 0x1568fc))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x10ae0e41a)) (leaf 0x1de33c6388f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x12581a)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x13e675282)) (leaf 0x1d239454869)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0xbc5712e0)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x13a8c4)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xf1ddc256)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x15b6af292)) (leaf 0x2023fc7b8bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 22 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(inc h 7 6 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 37 5 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 28 7 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(prev h 14 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 43 7 (by decide))⟩,(up h 122 [121, 124, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 25 7 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 40 5 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(prev h 3 4 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 33 1 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 18 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 48 7 (by decide))⟩,(up h 127 [128, 123, 95] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1422741081d)) (.fork (leaf 0x15a2744888d) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x104147) (leaf 0x105603262)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xd2d9e33a)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x140850)) (leaf 0x1da3a4728e3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xb355f2bc)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x11c63126e)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xea5cd252)) (leaf 0x1762cc5589b)) (.fork (.fork (leaf 0xf61cc29833) (leaf 0x1478de)) (leaf 0x1ee3cc6b877))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ea3545a895)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x110619430)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xdfdb824c)) (leaf 0x1ee2fc5b8a7)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x144e82286)) (leaf 0x1ea3cc69873)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0xc3d802fe)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0xce19431843) (leaf 0x12be50278)) (leaf 0x3e86f0dc1b63484d05a))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x12e8ac)) (leaf 0x17e2ec4f83f)) (.fork (.fork (leaf 0x1f61ec3983b) (leaf 0x1626bd296)) (leaf 0x72064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(inc h 24 3 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(prev h 9 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(prev h 0 7 (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 30 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 16 5 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 123 [121, 107, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 27 4 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 13 5 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 42 4 (by decide))⟩,(up h 121 [122, 105, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(prev h 5 5 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 35 3 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨⟨(up h 61 [57, 29, 125] (by decide)),(inc h 50 7 (by decide))⟩,(filled h 49 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2402803004003004)) (.fork (leaf 0x1021f43d83d) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xfc5f13e0)) (leaf 0x2023045c8b1))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0xc6d8623e)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x13d8ca)) (leaf 0x1c23746d89d)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1f636c5d89b)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x111e1c436)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x12781e)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x146685286)) (leaf 0x1e638c69873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0xee19c1b827)) (.fork (leaf 0x19e27c4780f) (leaf 0x154878))) (.fork (.fork (leaf 0xb212422809) (leaf 0x132834)) (leaf 0x1b633c6584b))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0xd5da4246)) (leaf 0x10e1b1)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x13ae6e4da)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xb6565234)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x11f637270)) (leaf 0x1ee3646b8d3))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xed5d3254)) (leaf 0x1f62ec4d83b)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1488e0)) (leaf 0x2023e4748b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(prev h 21 6 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(inc h 6 4 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 27 7 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 42 7 (by decide))⟩,(up h 121 [113, 105, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(inc h 10 6 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 39 5 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 1 6 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 31 6 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 17 4 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 124 [128, 116, 92] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0xbe13c0f80f)) (.fork (leaf 0x19226444809) (leaf 0x150870))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1025fd260)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xce595242)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x13f84e)) (leaf 0x1be36c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ba36c6a8d3)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x11762744c)) (leaf 0x1ba3646a895))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xe6dc6250)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0xf61dc3a873) (leaf 0x14ce92522)) (leaf 0x1ea3cc5a875))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0xda1ac32863)) (.fork (leaf 0x1aa2d44a893) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xba1442684b) (leaf 0x10d613266)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xdc5b1360)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x14167b284)) (leaf 0x1fa3b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xbf57723a)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0x126e46274)) (leaf 0x1c23646b859))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xf4de2258)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x15e6b5294)) (leaf 0x7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 23 4 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 8 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 29 4 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 15 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 57 [58, 59, 61] (by decide)),(prev h 44 6 (by decide))⟩,(up h 122 [121, 90, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(inc h 26 5 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(prev h 12 5 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 41 4 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(inc h 4 3 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(inc h 33 7 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 19 5 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(inc h 49 6 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x12222408809)) (.fork (leaf 0x18622c41803) (leaf 0x14e86c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xff5f725e)) (leaf 0x1ca31461845))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0xca58d240)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x13365f27c)) (leaf 0x1ba3544e85d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x17e2ec5b8b3)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0xe21442784d) (leaf 0x114e2226a)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0xe3dc037e)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x14968b288)) (leaf 0x3e87b0f41e638869072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0xea1942a845)) (.fork (leaf 0x14224446889) (leaf 0x185703604))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x10a60d418)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xd95ab248)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x13de74282)) (leaf 0x1f23a4728a9)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0xba56d236)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x12363f272)) (leaf 0x3786c0d71a43184b056))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xf0dda256)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x15a6ad292)) (leaf 0x10ea1b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 22 5 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(inc h 7 4 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 37 4 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 28 6 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(prev h 14 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 43 6 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 25 6 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 11 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 40 4 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(inc h 2 7 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 32 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 18 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 48 5 (by decide))⟩,(conC h 6 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x15a2744688b) (leaf 0x152874))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x131832)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xd1d9c336)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x13866927e)) (leaf 0x3c43c8750e61c838c51062)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0xb255d2b8)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x11b62f26e)) (leaf 0x1ea3746a855))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xe95cb252)) (leaf 0x17e2ec5589b)) (.fork (.fork (leaf 0xf61cc31853) (leaf 0x150e9a28c)) (leaf 0x1fe3dc798d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x17a2d44e895)) (.fork (leaf 0x1ae27c4c897) (leaf 0x2bf))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x10fe18268)) (leaf 0x1c234467851))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xdf5b724c)) (leaf 0x1ee2fc5c8b7)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x143856)) (leaf 0x1ee3d479873)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0xc357f23c)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x13c848)) (leaf 0x3e86e0db1a43284d05a))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xf95eb25a)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x161ebc296)) (leaf 0x5d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(prev h 9 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 38 7 (by decide))⟩,(low h 113 [114, 115, 117, 121, 81, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(prev h 0 5 (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 30 5 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 16 3 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨⟨(up h 57 [61, 49, 41] (by decide)),(inc h 45 7 (by decide))⟩,(up h 123 [121, 127, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(inc h 27 3 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 13 4 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 121 [122, 123, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(inc h 5 4 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 35 0 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 20 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(inc h 50 6 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x11620c05803)) (.fork (leaf 0x20220438841) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x12f8ae)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xc8589310)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x130e5a27a)) (leaf 0x1ba36c6a85d)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x17a2ec568ab)) (leaf 0x1722644a889)) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x113e2026a)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xe2dbe37a)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x148689288)) (leaf 0x3e87a0f31c434859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x1722dc1c837)) (.fork (leaf 0x11718f) (leaf 0x15587a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x10960b414)) (leaf 0x1a23344684d))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x124898)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x13be704de)) (leaf 0x3d0760e81ca38852064)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xb8569236)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x12163b272)) (leaf 0x3d86f0d71a43184b056))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xeedd63aa)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x157ea8290)) (leaf 0x1fe3ec798db))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(prev h 6 7 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 36 6 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 76 [74, 68, 92] (by decide))⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 28 4 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(prev h 14 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 43 4 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 25 4 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(prev h 39 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 2 3 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 32 3 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(prev h 17 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 47 7 (by decide))⟩,(up h 125 [127, 121, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x19623445883) (leaf 0x151872))) (.fork (.fork (leaf 0x103145) (leaf 0x1035ff260)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x122894)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x13766727e)) (leaf 0x2023846e8d1)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ea3cc728e3)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x13783e)) (leaf 0x1ea3646a895))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0xe7dc8250)) (leaf 0x17e2f45d8ab)) (.fork (.fork (leaf 0xf61dc39853) (leaf 0x1468dc)) (leaf 0x1ea3945a875))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x2023e440879)) (.fork (leaf 0x1aa2d44a815) (leaf 0x2b7))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x10e615266)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xdd5b3364)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x14267d284)) (leaf 0x2023c4778d1)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0xc157b2f4)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x128e4a276)) (leaf 0x1b235464859))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xf75e725a)) (leaf 0x17a2d44e83d)) (.fork (.fork (leaf 0x1021e434859) (leaf 0x14b866)) (leaf 0x5602c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(inc h 23 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 38 5 (by decide))⟩,(up h 112 [110, 104, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(inc h 15 7 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩,⟨⟨(up h 57 [59, 61, 41] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 122 [114, 90, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(inc h 26 7 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(prev h 12 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 41 6 (by decide))⟩,(up h 120 [119, 128, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(prev h 4 7 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 34 4 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 20 3 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 50 0 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x7a0b40e80d)) (.fork (leaf 0x13224444809) (leaf 0x14f86e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1005f93f0)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x121812)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x13466127c)) (leaf 0x1be36c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1be35c678c7)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0xe214427811) (leaf 0x13683c)) (leaf 0x1e636c69893))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1288a0)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0x108a0f) (leaf 0x14585a)) (leaf 0x1ea3cc728d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0xde1ac2784b)) (.fork (leaf 0x16626c49883) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1338b6)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xdb5af24a)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x13f677282)) (leaf 0x1fa3b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xbd5732e4)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x125643274)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x12c828)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x14a8e4)) (leaf 0x2023fc78881))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 22 7 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 37 6 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(pinD h 44 0 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 12 3 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(inc h 40 7 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(prev h 3 6 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 33 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 128 [127, 120, 64] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xda19416825)) (.fork (leaf 0x19a2b44e88d) (leaf 0x153876))) (.fork (.fork (leaf 0xa212423809) (leaf 0x105e04406)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x123896)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x139e6c280)) (leaf 0x1da39471865)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0xb4561234)) (leaf 0x1ba2844e88d)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1388c0)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0xf60f41d833) (leaf 0xeb5cf252)) (leaf 0x1762cc5583b)) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0x15369f28e)) (leaf 0x1ee35c5b877))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ee35c5b897)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x110e1a432)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xe05b924c)) (leaf 0x17e2dc4b837)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x145683286)) (leaf 0x1f63dc798b3)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xc4d82302)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x12ce52278)) (leaf 0x3e86f0dc1b63486505a))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xfb5ef25c)) (leaf 0x37c3f8600bf1742d85703e)) (.fork (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x14c868)) (leaf 0x7506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 24 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 39 3 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(inc h 1 2 (by decide))⟩,(up h 78 [80, 70, 110] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 31 1 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 61] (by decide)),(inc h 16 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(inc h 46 5 (by decide))⟩,(up h 123 [107, 91, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 27 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(inc h 13 6 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 42 5 (by decide))⟩,(up h 121 [123, 125, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(prev h 5 7 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 35 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 21 4 (by decide))⟩,(low h 95 [96, 93, 91, 87, 127, 31] (by decide))⟩,⟨⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(pinD h 51 0 (by decide))⟩,(filled h 52 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x276a71ccde313b138de6f189d69c6b378c4ea4dd59baa26fa719cdd5137938c66ea89ba9c5f37544dc4e2d9baa26da715cdf7135d38a66f089569c4f37844aa4e259bc2254a711cde112a138866f689349bcf379c4924e1f9bce248a6f4cde9122d37766f489149be3241c6f88ddd11f138766f888f49c371fa42884e198fca11c270bc7e9089138563f382369c271f8c1164e118fc60452707c7e302253836115861f0ff5382e37b88a30df538263488e078e3e1bd2702c4b10fa21752701cdb908ce1a242304e0181ba1fb26ffcacb1b7a2b326fec9c10a16270a6fdc1630fe137e6040807c994b09f465282849bb324b44978dd388da1fca6eac9b31b7626d26f1c9d113a6377e3f881310ff9376e4e088411385375e4ef8dc313c1379625280b90fed37d64cf899d12e220ec4b94d37930e034c4c44df79bee26644c389891bd637dc6f78de1133234dc4a3895712d237dc6f08ded133234dc4cd897f130225c44b9896512aa37d44a24deb92b620e44ae4d379312261c49e8831127d37de6fb8d371bc225646f7894b1bd624ec6f3892b1bca375c6ed8ddf1bc637546e98c7718ea22ea6e9cdd3119137566ea88d69bc7378c4704ddf9bbe23ba6edcddb11fd375e6eb890e9bcb379448e4d379bc237bc6f68de71bd225b44b7895b12ba255c4a38949127a24fc49b8925122e34dc6ee8dd911ee23e447988e71a72239269bc9071202240c06c8d369bef37846f78ded130626144b889731be625a44ab89491beb24d4496882d125d37ce4b9897112b620dc4ae4df19be2238c6db88e49be337644734d3789a21fb26f0c94d1b82253a6f7cded1bd624e26f6cded1bde37846ee8dd91212242c48188f711f223cc4738d3711c937be6f489189bdb379c4934deb9bd637a46f2891a9bd7379c4944de9922236fc4894de7923e36e44904de59bae37844864dd79bb6375c47e4ddb9bbe376c4764ddf9bc6377c46f4de39bc6379463a8c73117137966e988c69bc7375446a4de19bae377447d4dd79bb6375c4754ddb9bbe376c46e4ddf9bbe37846398c71116d37866e988c49bbf37544694ddd9bae37644744dd79bb6375c46d4ddb9bb637746388c6f116937766e988c29bb737544684dd99bae23646ec8ddb18da31ac4584ddb9ba622fa6eccdd51199375e6eb8dd918de31b44594dd99ba623026ebc8cf1bab1f9c4654dd38fc622f26e8c00910e6002a6e7c00910e2002a6e6c00910de002a6e5c00910da002a6e4c00910ca002a6e3c00910a2002a6e2c005103a001a6e1c0051036001a6e0c0051032001a6dfc005102e001a6dec001102a000a6ddc0011026000a6dcc0011022000a6dbc001101e000a6dac7e90fca20226d9c7e70fc6201a6d8c7e50fd220126d7c7e30fce200a6d6c00b0fc200226d5c00b0fbe00226d4c7dd0015369e3ed800a9b4b1f1c0054da38f8a002a6d0c7c30015367e3ba800a9b3b1dcc0054d9b8ee2002a6ccc76f0015365e397800a9b2b18dc0034d938c6a001a6c8c633000d363e31880069b1b18bc0034d8b8c5a001a6c4c62b000d361e31480069b0b183c0014d838c1a000a6c0c60b000535fe30480029afb181c0054d7b8c0a002a6bcc525000d35de29180069aeb14840034d738a3e001a6b8c51d000d35be28d80069adb14640034d6b8a2e001a6b4c515000d359e27d80029acb13e40014d6389ee000a6b0c4f50005357e27980029abb124c0034d5b8922001a6acc48f000d355e24680069aab122c0034d538912001a6a8c487000d353e22f80029a9b11740034d4b88b6001a6a4c459000d351e22b80069a8b11540034d4388a6001a6a0c451000d34fe21980029a7b10c40014d3b885e000a69cc42d000534de21580029a6b001c21480049a67001c21380049a63001c21280049a5f001c21180049a5b001c21080049a57001c20f80049a53000c20e80009a4f000c20d80009a4b000c20c80009a47000c20b80009a43000c20a80009a3f000c20980009a3b0024208800a9a370024207800a9a330024206800a9a2f102c0044d15880e0022689c3ef001134461d180089a1f0e840044d0d85e60022685c2f10011342617780089a0f093c0024d05849a0012681c24b00093406124800499ff091c0024cfd848a001267dc243000933e6120800499ef08fc0024cf5847a0012679c215000133c6109800099df08440004ced841e0002675c20b001133a6104800899cf081c0044ce5840a0022671c143000933860a0800499bf04fc0024cdd827a001266dc13b0009336609c800499af04dc0024cd5826a0012669c133000933460808000999f028c0024ccd81420012665c09f0009332604e8004998f026c0024cc581320012661c0970009330604a8004997f024c0024cbd8122001265dc07b000132e603c8000996f01dc0004cb580ea0002659c073000132c60388000995f01bc0004cad80da0002655c069000932a60338004994f01940024ca580c60012651c0610009328602f8004993f01740024c9d80b6001264dc02d000132660158000992f00a40004c95804e0002649c025000132460028023000d323e0028021000d3236002801f000d322e002801d000d3226002801b000d321e0028019000d321600080170005320e0008015000532060008013000531fe0008011000531f6000800f000531ee000800d0005) (q (ReplayFast.packedGroup 6 0x1e9c3fc8227064d37c61b7885d06cd38ae37086dd101934de3f580cd104203226f9c7fb044e0f6c1934e838fea12047414de187360dc26f7cdef1bc2080c3f84de18bf61fb26f7c7f703ee07ec3fa85fd0fd937b624084d69bef0b3437287f89c4f1fec17f8379064d38a619d87fc9bab36dc21a4de38fe615c4446856c9c2b1ff419f833719f6189c70a4dd78d121a146d84ddb8df2229c37a4f9d9f3a376c6eb8de31c66273c6ea8e291c4e37dc6f68def1bc226bc4ce89b112b637cc69b895d12b6267c4ce892d125e02ec25e87ea9a6f24d44a48d3712ba256c4cf899d127a24fc06884cf0fd934de4ab894512aa25ac4bf8d371329389e71389651c5637d44bd4e299c5637d4714897f132e37dc4d84ddb93da27da7ceca0b14123e744fc8ddb13f53e7671989cb1c76390c6f4c9ed13e938ce7198de91bce265c7ce8e29130137a64d68de71322261c4c489ab133e20f44ce4de79f3a25f44bd8df31f3f38944b04f9d9c4a389c4b34e259c4a3e747cf8de71bd23e6c6f84f9f9bb224ca7cecf8112853e6e7cd87ed1202111c4814f9b92023cfc4814f99957a371c55f4f9795ee371457c4f95960a191c5834f5b97761c945dc4e219c423d6c3fd8c170eca3062710c7ef182e0e3c60c4f5b982e3cbc60c4ec59d8a30e47aa8c369d8b1fec7628c391eb630da762cec510013e4e62c8dcf18b537466308dd118c538a6713896b1c523e046f789469c4f389c7c98dd91c413e4e7c089449bb324b43f9892f1bb23a2c3f54f9195d2189c5754f8f83421fd27c6ce9b1b62190c37a4f8b8ff60bdc7444f898fe61e847c3c5090ad13e16092817102d53e0e3f88175009239f27c0c93d1d3224fa7bfcb3516922d2c59d8b3d165e21845934f7d8fe2058c66a81669ef71fe413b827505813de66da8dc11b65361e3fd8d8b1b0e1d1a7bbc5950b2639c27b7c6711edd3dd63f985090fe61e842f6856e9ee715bc3f94f718a1215ba7b7c6751b693db66ef8e990b0606827b5cbff06a230027b4c7fb0e9a22743a74f679ec216847564f658d761fe27b1c5670fe53d862d185a71ce13d7e15482a11b653d760d587f49eb70f747aa87fa9eb30f2c4004f578a661fba7aac7af0fe53d4e3f684db1aa23d462728db49e9f0a1465287fb065e0c9c6828cdd1b653d363cf87fa9e9733dc6d94f4986ea0dfc4054f478bba176c2f087eb0fde3d1601f80c69e8700fc3f74f419cba36cc01d80ce9e7f01643f84f3d868e0d246d94f3b815e02c46d74f39862a0c4c6d74d518fda136c6a884d69e6f393c13f4f358d7a1fe2799c7490ff53cc637e88870dfd3cbe1be87fe9e5b043c7554f2b84c60db2794c7ff06de217c1b44f278ff60d24087832c9e4b0d04422833a9e47038c6da8dc51cb93c863e8869f096e1bd278fcb610d522d8a78ec53f0a86203274dc69f1d353c6e3fb85290ac6172a78cc7b90ffa3a1c3fa4f178d3a190437b4ec5986e30e476287a50ff13c563fb85f50aba173a789c5e30b953c4637686e91b693c3e42181689e1b289c51e4f0b8e4e1c02784c6d910fa1b4a783c0e10fd93c161ca8eec9e071b0c3fc4f018ffe0c1c77fc3971dd93bf636c887f0dad3bee3f88eb3108a39f2768ced10fdd3be63f681f901c53bde3fa87ef1ad63b442c64ef58a523bce28084fc9de31ffc1b3886706d53bbe17b87fa9ddb0d9c3ff4eeb984e372c6144eb18e263ac2774c84b03a53b9e17f83ce9dcb038c3f64ee38fda20bc06e4e999d32120c3f64ee196be2dca76fcbc51b922f1a769cc431da53b7630e87fa9db7218c1e64ed98b1e1fd276bc2ff078d3ac624c863d0dfa22b47584ed58fee128c3e885ce9d873b0c6264ed39d86312a765cecb0ff135be3f785331ade14c2768cd751ae214ba6b5cd6b0fdd3b3e24a84609d9b188436b4ecb857a215c15f4ec98fe20e6c73e4ec797fe0d2c6004ec5986e0f8461c4ec3988e37346244d6b9ad235ac2974ec18e263ac275fc5650ac636c275ec5cd1132174a75dc5610abe36c275cc63d1d393ade38f86d69d6b1fdc0c58ea09d6705b43f84eb189323abe39386f89d5b19a4335880c9d570cac42b832c9d531b5c45586d09d4f04bc1cb816e9d231fac2f18e909d4b18743cf87489d4707543fb4ea183a21fda74fc69f0ac212742304e9d8d221c7c37f4e9b8d3a36c274cc08f090a1fd274bc7f703f2076274ac1d90fed3a4e1e488009d231fac38984a3098d3a3e17b836c9d1b36d473886210cc53a2e043846f0ff13a263fd8327065e33741a38db29d0f1fc409783971bf5399612d8e649d0b020473187a30ff136263678d890da93a0e3fa87b90b093a0609783369cff1e8c3c74e7d82ce1fc273dc7cb0f3a1d9c3ec4e798b3e39c273bc5e70bd6203273ac7a30f4e0ae2739c8010f2a22b43c84e718cda199c6da4e6f89961faa736c7190e422032734c6df1cd139ae3858703101939a63718db49ccf13343f54e6584b236ba731c0830ad139863fa83e91cbf02340d04e5d81ca039c6d94e5b8cfe1a0c6d84e598fea06ac42381a69caf023472ac7b90fe9394e15682ab1b5d381e33e8e069ca319f437d4e4f85260a646d94e4d98d231e26ffcdff15ad392e6ff8ad49c9337fc5694e479bfe2b42722cdff159d375e6eb89ea9c87375c4f44e419bae279a71fcdd713c938f66eb89e29bc7378c4ee4e3b9bc6) (ReplayFast.packedGroup 6 0x287a71fce3f1405439e8738de91c8638ec7188e331399439e71f8a06a1cb38fc5024e4d98a63932761cc451d853b1661a8ec49fbf30cc7ef4eeb982a3baa871cc131dd538766088e1c9eb7303c70e4ddd976e377270fcbb51c3d3b7e5d98edf1eb62efa76fcedf179543865bc90df96ca43765aa90db967e3f365948f919f2a2c52717cae71c5d38de5728e369c732b8c71c4f9795be39027cace451f2a3e5c56e8f9115d93e5e7cb8afa9f2b3e545844dff955a37fa725caab1c9539265548e489f332a947234e45a1b239147cc8aa31f9a2aca7cccf991581436654690d794ee435653090d39496434651d90cf944a38b65088e359f3627f271ec9a31f013e6e7108f9b1c7a38d44e289a11c593e6e4f689ee9c43262c7c9c95f12e9388e4798e229ba323c47114e4d9c9a37447c98c5e9ba337446334e4d9c9a38847c98c5c9c4337446324eeb9dd630947108c1c9dd73bac6164e1d9c3a308c7108c1a9c3b3bac6154ddd9bba3d6c5e14ddd9dbe2f3a70fce1f1eb62f0270fcedf179937666ec8f5b1779376676f8bc89c5f38bc6ec8f9115e937667cb8b029c5f3e545884e379c6e38bc7c88af29c5f3e5c5804e379f2a2c3a71cce391c6e3e445784e379f2e2bfa71ccf95161939067208e391f222bba71ccf9715f939067ca8b0a9bff37fc7208fcd157539067cc8ac89c97392c7208fcd157139067cc8ac69c9339247208fcd156d39067cc8ac49c8f391c7208fcd156939067cc8ac29c7f38fc7208e31139238e271fc9ed13e53e067c08e3f1c6e38bc4e34f8193da27c2711ce231f02376470f8ddd1c3a3e6a866c50d0fe5432e22080410fd5432618687fca18f307c7df8c20a18b2ebc5d690c5175a0b745d750c58e1e1fe27a5cdbd050a32947a582169e4712043f68e9908f23c8a861c7ff0fa60daa860cdbb0252040a85fc2db0ff20b8c33e86c09f6b1e843fd87a70f463ed419750bd9b760bf40848102a17736e4053808d00f93e863d08fa09dcf20041ed8ee69de736ec7794f2d8ff60d2479650b99b7a087417d8216a16f36e476750b58ffa1ee43dd8e810fe93a7e6dc8e9ea167097470450b19bde17fa857c8010f421ccc3c74df19be21ffa856c4b70aa6380a733c7eb099221e473350ab8dee221437f50a98fe615c443d856e9dc73b8c7834eab9d561fea75ecebd0fed429e6e080a4a14b0f1440050a3879e2002850c3370ff9427e2c687f4a13b16243fa509b8ada1fca84cc56b0fe5425e2b887f2a12b162c3fa50938b0e1fd2848c5390fdd423e15c87f8a11b36f4308508b8e961fea844cdcd0f91421e6e28638a10b373c204508381921faa840c4c70fd541fe2e787f6a0fb172c3fb507b8d7e1fe270dcddf1c3541e66de82169b9337243985077864e1fea83acdbb020541ce15b87f8a0e30aec3fc506f857a1fe2836c2c10ff141ae6e482f4a0d30afc3fc50679b86149a832cdb900f9418e06187eaa0c303343f5505f818a1faa82ec0c70fd5416e06587eaa0b336dc017505782d21fc282acdc504a1414e19787faa0a30cac3fd504f86521fea826c32d0ff5412e19c87fca0930d043fe5047867e1ff2822c33d0ff9372e6e583a4a08705943f8504182ba1fba81fc1570fdd40f66df806aa07705643f7503982b61fba81bc36f0ffd40d61b487fea0670db43ff503186d61ffa817cdbb09f940b60d287f4a057069c3fa502983461fd26e3cdc70419409e0d487f4a04b1d3c3fd50238a6a1fba810c52f0fdd407e29b87eea03b14c43f7501b8ea21fea80ccdcf0fb1405e3c88800a02b1e5440050138f1a2002808c5d10fed403e2b487f2a01b1d1c3fd500b8f2e2002804c7931001401e3c78800a00b0f1c400500383ae1fda800c4dd0fd93ffe6dc84609ffb135c3f64ffb89be1fb27fcc4d90fd93fd62e987f69fef136c3f64f9f8b9a1fda6f5c5c90fed3f761a68353101538c67188fdd134e26a44cf899d1bea37ac7ee89a71bea26744cf89a909d61fb44c4898d12ee3e7c4ad8de512b937ae3f580ed0fda261c4c689771f3e379e4ad84b512b93f767ee8de71312261c6f58de7130e3fdc7ee8ff51f3e25e44af8e231f02376470f8ddd1f363874478882311e53fde6f389871fba1fac4b989771fea3e7a6f5c97112ee37ac7cf4ff592b602b44ae4ff397163c445c64ff18fee178c78d4fef8fe611ac3d1850b0ad13fb60aa87ee9fd71c342518e0a9fd3097c1308dae9fcf1fc40948dfa9fcb1bd445086fa9f831ffc1b7836d0faa3f02752cea50ff53f8e1818dae9d4f32ac6508ea69fc3037c3f64f9b9f3624126f3cde713213b167628c3c9fbf3b1461d4fdd9bce264a6eccdd912613e067c089409fb700f4655827e9fb31fcc23487f30b2a15b27ebcb3b05362cf27eaca730b3229d27e9c7f30b26140c2b84fd197161b945c64cfd84fa33f413f4fcf9b8a36ca7e6cab11bde2aba7e5ca81150629cc53a8a67109e297a7e4cb3b0cde2cf27e3c5850fe93f163f580c51066030a7e1c4b10b913f0632386f49f7f0e643fe4fbd825e0cfa7ddc28510420a027dcccd11bf53ede11382b89f6b089c3fc4fb38fea06a47c7833f19823cf279fcf3f088e1fb27d8c7ff06163ebe1cb8df09f5b198c313833c9f570b8474d8e0a9f5305ac3f84fa79bde17d43f887ed073a015c6fd4fa582561fc27d1c79d0f3620327d0c7fb0f46))) (q (q (ReplayFast.packedGroup 6 0x3cca874ce2321d248dc5068dfd24623e7291bcde91f3937f68f389f89ba31ffc5e890c917a5388e4e08e231382270c6e88dfd0fe5374608887ee9c471fec86689c2a18f431c3ff5235a46a388c8658dd0a46b1fbc6e880431c4548ce62b8e4ca46338fc873522f895611ec7ff51d18fee02ac0fc91d0a45b0e54850522b83c6471480752298eb61d646da52278302013c77d515d82e24572912c99f01da2672911c6131e65488625584af1b6146668cc87f49ffb014c01990589ff335146a58ff89a8740046a18ffca43f11ac79a4dd39ba611ac765521da42e21dc8ba4f538fda36d42218f52a43700c40239058a4330e5c1b850b788f642da8bac7f30b2645d290bc7f30b26141c7b952159e5e1fea909c21f242135c68078d712135484611a9078a41f0b7438b87f8a41b341c1698db2a4171fdc0ef8ea2a4130fa41e8520786e6202a902c7f703e63a82901ce991f1d480668591a6a3ff1ee424086cea3fb30146038ec717de2fca8fdcbf3180547e65108181144547de539859b14e947d650790e0a3e704948234f818fe616542348df58fe64264444909a9c6738cc6fa8f80a3e30c8482351ef8f421fca8e2c1df238a1fca8f6cb1b165d47ae510853d144547a65ff875b1801479e5108179144541063f78db3229a00e48204d5d9aba1fd28f2cdb71b5d478e3fe8e2910b2411a8f0cbe317e5477e5248a50a3bb039c3f651db94e6167453a51d9a12a35b47e351d7830e06246d751d58116429a8e9c65f113e19828e8c7f703be3a8a8e7cb6316d5410e0249042a39b0fb43fe4d5d88f21b546ae9094a34f0d148d34d558db2355436751cb94e6169453a51c983c2077440551c79cba41728ddc5912375471628487eea387267c4ce80f501f636ca8e0d02f1b6135ce6b98f72a37f466c40551bd8c421b6a8ddc597101946e65c18b96a36f01fc83251b5972e2e928d9c47f1b6146c656c918915b546be6a38d411ff1364631086d91b22199275ac1f51d6946b67388db50c4219926a4d01d1a92407a8d5cbe717ee30126fbcdf71b6546a68718f5b1d863f7c7218ed31c61469e1a1880aa34b16546da519ba3361ff28d1ca5114cd46862a09020a33f1ffc1cb8eeca33b11a43624d699ad242a28cdc3430726411a8ccc59508f242528cbc4651ffd3ca63ff837b1e5146563f684e308ee40026f0c37b1bc136366c687fea32711f47ff4d8d87363bb26c9cdb51b2636348064f558f623d543fc4d59a01e35647b951918cf219dc406518f8ff60e0c3f785090eca40928c6c199033637ea8c5c5db22fa17528c4ce0d04521fe28c3cfbf073619728c2cccb198e416a8c1c383007e09f2815d02d108640aa820c7ef207e20fc820518181fe03f4405517f9bd6223c83f4f019e021fc28bec52b0a5236c28bdc4391ba945e60959074a2ef354c6ad90009de714a47794d8fa04a363c79951758a0e426270cc7f922ce38628b9c613211945c67aa83db201145be6518ca720b545b60c390c0a2d7432417b83070ff645a63d09006a2cf021c8b2cdd30fd5458e6f781f320fd3c3e3f88f0f1cf93f8e1808fe2a2c333046d9515f843641e28aec10f2071456e0c8818f1b5d456601b914aa2af087c83c51558be6175c83f515383be07a483f5151825241d28a7c311061e36ba8a6c17102ea36ca8a5c227071a09f28a4c6510cae3cca8a3c1f303be076a792cf250ff93d567aa83e10ff5451601a9058a28712a47ff51418e661cd46d8513f8a9a1fca89ec7332277188c8464e7b8e1e0b743fc4dcf8e22373c2f58e7aa0c31fac830882b20b944e61bc8255206544de3f580f5226b0214841513397c22fd26eccbd517623762898cb8f174144be5b38b80a25b2d9c5bd512b96822d5a7cacf95165544a658b8b2a9f2f2c5c5984f999f323e5a868ca79151d436653c8a949c8f433c5314e45949a298a720ca4d14d138b67168a3c9f373e6c50c50d793fe286286ecf9b142543864ff8a12a1bf437c8708b90a1bf436c86f8b7ca1b7436c86e8b68a1b73f3486d8b589f9b3e447e68b429f233e547c88b2c9f2b3e5486b8e411c8a2b827cacf951631435e86b8e4721b22a9a86bd0d521ae2a4286ad0d321aa29ea869d0cf21a62992867d0cf21a2293a867ce2d219e28fa716ce351c5a28a2893cc89191636fc3f68e5d00963c1c144806a9c6b3e6c71a8a149bf336e46408e531bf13e6e71e8f9b1401449639582e69ef30aa4339867b05423de2767c69908ca36e42ad847d1d9d3bd66dd87350ac63bd2891c603089d44863e08738a23f1f042d6511d8f82144a88dc7d70a8d44663eb8472a22f0bb41754ec5873e046a7c9c4050475388620281849c4b100408b4e339c6638927c0ce33131a3e0471089a49c7b38cc71e8f93131d3bae7758ec4a1c7438c762511597fa302a889cbfb181544465fe8c08a21f2fec604510d97b62fb2885cbdb17d544265d48ddca20f2e245ce5105970e2e72881cb89173544065c38b9aa1ff2d7c5ba50fd966e2d3287dcb39169943e659b8b4ea1ef2ce45a750f59c5e2c8a6ffca9b1bfd43ce54e8dfea1e329c454250ef94de2a12876ca71150d43ae5228a589f3b3e7451a50e99f3a28ca712c98d1c7938ce7198e2512c538ce4af89789c9b31447264e31989e393271dcc5118a9390e6278c54a1cf439c50e4de9a1ce286a7ced0e71f3a) (ReplayFast.packedGroup 6 0x36cc72e803b20b61fcc73d84b9096e36c43fc86870f463c0c6bf8e9ca5e31fe434386151e061bcc89e52ef99fe340c7dd52d7a5ae1fc41cb87fca5db1fec1138f4ea5d7335c82652e98fe201240f88eb2a5cf1e843cc51679c121c7c960c6451f194b5e96b92c107f21fdc3ea83b907660efc8b352e58bb61fca968c4a30976477496f5167a066459c66886471c121fdc96884a3097612c43f587ed25ca36cc72e92dea2cf459c83a51738e6645ca816c7f5204e20bc81652e599f2428296ac7f120ae20947d452d1a5a24b5483a52e39bde3e0a970c4a30e261bda8b9c64122e54b7e3f5803b05b6416a96ec62521414b6e67f8d0720a54b6616d92a6a5af4b041fc87f70faa0eac1dc83b3077e0ef41ae916707061fbc96b8dbb20ea1fcc3fb84b7097236c425187eb0a160de43fd876522821e849328f330c2e4b6296bd2d70fdd4b6616d908ea5af1fdc96b917f20ea4b5495e52d78aaa1fca96accdd208d49ae3fb8def03fa49ac8bf52d38fee1e2c74d852b20f9488e3fd8db12282488a8b7c4a3097645ba968c11f0fe14b3e09587fca2cf1ff409587f0a5834b041c192c122ce0fe43fb87ef1f3a0de495d87fa99ab1d4c84352bd8fe237bc3fe8fa524e23ea48508c9f19f236ca95dd2bb0fe54ae602492cd83fa37ea714c4b10fd94b06159916707f21fdc1d583b907660efc9608e2907724b341fc87f70faa4ae496083ab06c609bc32382b31b761fdc95e8cd502ea1fc266ac7ef1f3a1fc40c08e9d0e3e42cc34886570ca2196479084b9204236c489e8cd50fe54af68b387f7257a459c3fb8f9d0fee1fcc7c48e2719a2142c807877b25221fb43f8804920ad4af63f7903b207e4b1408487f30bc24af2966d2cd206538a671487ef1f3a3e243fd907720a6041c94e4e918fd610fc7484e299c5241d43fe812b0fe14b2e3dc92ca9c5304146688db319f2341c71451dd894612c48ee87eaa59b1fc41cb87fca5971ff494287f49e1f1fac2ed85e10fde00e482e4ca1993e3ea2963c7ef20fe1fc46f78175207633447d452c18aaa1fca95ed00f25931e843fd52b985620acc8b383f90fee1f541d583b907660efc95c836325920fe43fb87d5094642ca964c7eb25921de43c487f3257a4b046d9803b04f632ac961900f258e4b12964d2b905620acc8b38dbb0fee1fac3f992bd259200ec13d8cab19423c3c7d08cd120ad3c3e3fb87f30aaa42cc95987990f723c3a964cdb319f2341c82452c79f123352962c7ef256e40ea961c5db0bc240fa960ccf91a0e412295fced51bde39f266ac50b1c4d3c3e78787f4a57b1fcc2aa92bd19aa176c2f092bf0fdd33563f987a11f12403c3f792b7007e41d466a903aa57f00fc95252bd8ff6041c71352b985620acc8b387f71e9e0a14652827d1a0636cc95c87eb007e02fc05e87ef0fe63d1c95dc5551f114ae63fb92b90aaa1fca95cc7f725721fbc2f18f88a573041483a811f0fe14ade08890cd0ff54ad63518e8b20dd4ace25c8e9aa56302b425a87eca55f2c9c5a28b471f922c4c89452ad8956464a955c801239a1a4480452a99cba0d4c94f523ba47606343fa4cc5a0be331482e4f5189c63d4273ac7a11cea089c3fd52a7844e0de413e52a59fda336481f52a38c7a1c4c37c52a184420a1294fc0e901d6202a94ecd071b654a6e3f783790ff614243b2901ca5331d9412a90309daf20041ed8ed6a52f0ff41fc9006a52b38cc71e9225130d45ee256852b088a45ea949c27b10ba0a0a948c72709621bd2672cce919ca39f26ecc7f1024a05c482b51099b8636d28d4d011110e3fd2863d0c717f2445493091a89c7f388c50787f10fde27ec8f38e3f142e28aa862d0c5221137466e890c51bb13b7e8628edea1cb388c8724f99a3623e6271cd1b11c714356711923521aa2a5271bd1b11c6d43d68d890f49bd3388c6f4528f9c4638fa7cdd2351c463e6a873ce2321cd436e91a91b11c46436c5bd4f919c4646c491a8f909f2b48d471191b11f29391e71192351c8d434e711923521a53f3691a8e2323623f345ab50dda46a388c86e528da46a388c86a8a8e9c5b388c91a8e2c9c6b388c91a8e349c7b388c91a8e3c9c67388c91a8e32a19f388c91a90cf14d143ae87490eaa1c7431c8714eeba18e3baa70ed0c71c393d6e8638f5aa21b3744886510b9ba2442a70fd0c51c3d37768628bab1bb94a2e6e88bd6a51337445ec52878936127c6d85285825a41d2941c4ab0d3e1bd2940c7fb1b663cf4112904ea4ff1ff493ec12f204d49ee7e58a4714a149e62d485a51b6949de835880aa4eb416c40f9082a4e71a2c3468db0a4e30e5c0958dfa9eaf1fbc848888b1ead3de659d8f791679487e386921ea4df0a6401d82829d173a2c3f9526d900215743dc9012a4d715743fa5269933e13ac4ce52678fee15743fb8f150bea223c2e45265a28248c46d852638fee07cc8015261980e2fc45f9525f8fde10dc2f4901ca4bb2ffc9148c00a4b748d47118a0f1c5949661c19257a06a21a481852558fee077c74a525384fe494614a82971015493e38f8700a49b1ffc1c19032a4971fc40f99249825e3ea2923c03f071a057a922c54d0aaa1fd40c6924383e63a52920d0c717f247f488a8eeb1eb648fe761923d9fbe3b4c9195093a12622447e3523b8a9e1fca91cc35b0ff93e762ed87f2a4631fec3cf92378c2a)) (q (ReplayFast.packedGroup 6 0x374e98683f90fee1f5438f8fe4a2df4c341fc87f70faa1e1c7f288a3261a0fe43fb87d51c113c5e98683bd07560fe43fb87d525de4c1496e869d1e2e1c2496492fd1d16462478787790e661fec7dc916ea61b4bbc6dd83f90fee1f541d583bd256612e425b8d7f1b623c3c1de83ab25de4c349648e8b07f21fdc25b8dbb097236c496e87790e66374c7dc87faa61b0fe43fb84b71b7612e46d886410faa3a726e9c3b9077e374a96ec5550fe54c261dc83bf26124b743fe530b86ea3d2494f82d905ca41aa984c3f90fee1f54251930507720ecc96383f90fee15543f94ca18f3e47ba982c3bf07660ee41fc87f70fd61f549819305094636ec2b29166a5b7214c83752ff873644e2982d3050fe245e43fe5305a60a4bfc3fb87eb09464b6c83f8def19a232843fe52ffa5fe36ca650c7f1072e328493853078ffa0e5c85053058fe2334498092c58ffa0e5c823530186b21ff2981c3f90fee1f541dc83b3077e4c0c3c493010fd6128c9628cd125b641fc3f88def0ffa0e5c938904721423ea466e8cfb25e3327c6d952c5a58a1ff2709c4b9096e36c2962cfa520e938363fc822525f9374e3fe91790fe145be1dc83bf0ffa45e43f84fef9d321b3a964ce7b0e1241ba96bc7f709723f627dcc7f3021204343f785db201d3b768c492fd22ca3b72980d3030f121de41fc87f70faa0fc41fa83b90766466c98052a9a16640ca8cdccd10fee1fc496384a3097612c425c84b70fda45043fe87fb072e041c084810d2336411c96a87f30fde4aa41a28f3d02fe328c2ed880b201e0b64745905aa58f1fc466887f70ffa0e5c82390a119ba33ec6d9803b258e45fc6f78ca11f714b1e3fb87ef229a0e0c3f992c3258d4c061dc83bf25ba1ff2981c3bd25de0fe43fb8dbb26064acc25c84b71b620eac3ea8d7f1e1d4bd62ae92fb8f721e62787c6430c4642326bfc4b91b7612dc6d884a30fd646246bf92fd0c2a1fec78792fb0d663a72981d2ef1b760fe43fb87d507560ef49818e9b25ea1fac980918925ad4c0697a87eb1b764c0c74d92ef07f21fdc3ea83ab077a4b5c97a92ef07f20ee41df83bd26024b247f7916f0ff61e843f94fef8fee1fac96d901b021a1fcc2aa8fef201e1fe44298dd2a5931fbc08492c91c194c0696e87fca5af382c7f58e7b20d945be18e83231f6a1fca97ad2f50e3e45ba706c1090216422a95ec64325214bd61dc83bf25ea0ef41d592ef25fa4af46dd93031d360fe43fb87d51c1a4af498192ef07f21fdc3ea83ab077a4b5c3f993010a161fdc2ed85551b763a6c96286f49c1b1fbc084810b0ff6422c30e8e0b1cf642cc8c152fd8ff241b44159070a6031fdc2aa850b0bb636ec74d8d0d201e119c6d886430dee1acc366908ca58b403c23386431b614bd697a9074a2df0ee41d983bf22de0fe43fb87d51b764c0c74d8fe523121bec73d86f50c8e4af496293010aca3e32980c3f90fee1f546dd93031d364af48c486f52036089c3fc864322ca0ee41df92f520e94b163f7803f070633f46d98fdb20764b14084908aa2df1ff4090916f024241d295ec3ab077a4bbc8f787a30fe53cde3fd87ef06f60424755907519ae36cc01c903b229a1fc28f7c7f925ae089c8f787faa5934b243f94f138fee45f4789530387f21fdc3ea8dbb259d4b5e3fc82db20d93f666918d1f1fb21fda693c5f51f8d406e80d87faa59f347c8b352ef9b760fe43fb87d525de4b3c2b29166a59f0efc1dc92cf1a4e4bbc96b87f907f21fdc3ea83b9076645949818e7b0e1a1c243f58f370fee1f548bf92ff25793cde3f7803f1e6e33fc9804f378fd604146d98383007e3cdc3fc8cd1190a4bf47068e13045e1ff47c992f11c294c0e3fc86871c154c066819292a5ff33448b752fda166329296dc5dd0fe54af695e87fca2cb1fdc97d81090fe6119c7ec87ee9d173a2c8b252cfa0ea4b3c3f852f3a45236fc6d952f1872e1fc297ad2cf0fe13f662ed917d20f934362aa87a30f314ae695c87f0a2df1ff466e9047072e1fc280dd08b1116406a965c5550fe54b767d290749a4f4bbc1fc87f70faa349c6dd9166a57b1fc41cb92bc9e6f095479b4f0f9c1a389a977d2ef07f21fdc25c84b725ae1f541f883f507560ee41d983bf0ffa3c3c96e812b0fe14b766dd8db1208e41d418c87fb22824b72787c7fd0fee12e46dd84b71b621fe43438f0f22821e7c96e8cd1025a1fd42ae92cb0f313c3e3fe87f709461fac7878e8b22de04ac3f8516f8fee12c43fd87fd0fda411c6898f3d06861fc496a916f02fe3432787c7fb0ffa1fdc3fc92fb209a41dc79e8e0d1b7e341c3fb84b10fda128c3f587f90d0e41d494281210fea157472e87f30f463c3c83d8fd91ae24bd296ec7f90c2a1a1c37292dd25e21bcc8464d0d9a1a202a97ac6ef1b693c3e25d84a30ff21a1c3d18f0f1cf63cd2977c3f90fee128c3f592d70ff21f541d583b9077e0d8c1ae92ef1d164bd425c8dbb096e36c43fc86870c2a1e7c372907aa5eb1fec3fe92fb25e94bbe3fb84b91b7612dc6d887f90d0e4bbc38486e525e64bc496d52ef8fee128c3f592ef25e54bee08681090fde1fcc2ed855525f31e8c80752f7809236ca97ad07506664132975cdbf1b694bc63fc86150f3e3c0a979c4b91b7612dc25887ed09461fac25d87f90dca4bcc6dd8db10ff21fcc3d192f10ff6041c9759074a5e7) (ReplayFast.packedGroup 6 0x402499ec3fd0ffd4cee3f6808b1fc14ce630a86c4a62b152c98a5093a1261fd299bc38b070e202a99ac7a320114cce3dc9008a6630c241858daea65f15548034d0d8fa23432996c4ff201d4cae18487fca6531fcc23585e91f114c9e37e8f311d46129c05987eaa64b1ffc732932386f240d2990cba51c3d4c7e02a9058a63b1fac01a905aa6371fec1c4834320a540663d590189e5f413c82992b71e5e407298cc54d25f54c5e82d883520c532763f98c9d201d3be677c87eca62b119c7d34ef980a23be2728c70d1ca1379605a80b71b5d4ac69588de50fd53c1e3f68fe1104a3c1a989d0c522154c465898b1a9cab48f472a880a9dbb3b747e887f89ef71fb47f088271dc9448e891876c9dbf2e4c945d28b17463b7a95ac5e31ba53c765108f1d144540ae81587f4a5a70e5c3fe51658d6a1adc7994d779aee36d276ecb8b05a62e32930cc8f191a267c4ce91c301de1fac93487eca4672f745f18bf9222a438c76192331da63f7c9308f5a9ba73e7c44b907ca36b2e0c8da8e1ea5530a445934e5596760a9c59e523d967a0a9459d51339676218459e5131a2623742920cbe517f2490488a8bdd21c644cc7618c072479466e34a86f4a47b3d6c91e52e5a5ca1fc2658c3fb0faa1fda741c0ed09e21faa7aacf550fe54b7624e84650a963e9a93ad2750fd532764488f62a19b469c07980f91e793e166818db2a4632e2c9068b8c99371fd452e8fd51acf299c53e515d8d22457294ac7eb12e64a528d5cf5b251246aa8aed15d1ace1fdc3ff87fd0fe20e5c86491410ff60dec81b83fd07f240cc3238c9b246207140df8f850ffe1ff43f883970fee43248a087fb06f640cc323903707fa42b27c2cf850e3e1bfc73d90cd193a4b743f94c9d8fd61fc46d9914d0072327477d50cd9cf61fac01f8cc4993b327482e4f859f0a1fc296ec7fb0ffa0d1c96e90cca4631ff48a087fb0ffe43243f887f722ba358c6b3839706f640dc1fe903324621ff48a087fb0ffe43243fb8c9b03be495474b8def03e63a0c3f652318fd6191c8564c9b8ffe0e5c1bd903304b2326a923c7270fd942b670488811d3945763ff87f70ffa1fc41cb90c922821fec1bd903707fa40cc3238db11d3636f46c1915d193642b492387eb246245043fd87ff21921ff43f8839706f640cc323903707fa491c3f590ab1cf6326c0e281bf1962466c3918e54a46349540f987f50e4647fa856d1410ffa1ffc86487f1072e1fdc3fd837b206640dc1fe8e9b1b6236f48ae8c9b0fda07e47c190ad0fd6495438f8e54a33700e40ba815ea48f126439386f49cab1fac0ef86470fe21fec37f8e7b1caa3cf46589051248e088c8a64cb18212054c0a4905f1df632c464c8daea15b1ffc3fe87f1072e1fdc86491410ff60dec74d903707fa40cc323871f259f1bfc44086f499371ffc1cb837b206e0ff481986471936072496787eb094e1bd439387ed016a42b28aec7ff0fee1ff43f883970ff60dec81b83fd07f240cc323871f0ff60dec3f887fd072e1bfc37a88810fd64ac40ef915d1caa41041a392dd233542b68568daea19b40243d18f550ff20894829521fa43e1fe2967cf3b039242b60849178a3371fcc7da9245201139563f581df1cf600fc66252dd8ffa4b748e68e54a5bb3c0c0978e54a3ab39748ea530ba4a24c2a781d0a119f6411a79bc68f0d2636c27d3c69308fe3ffa7d2cfa51f4d4846155821b04a64842650c03504f93f7607480eb1fba3972787c4b11afd481e1bb92069f972a0c7e58a5d14cd400e80188351d4135fe34887231fc9476e21b8dd4a3ef47dc8ed8db4a58f0d5c40552b394e649e453a530d8fde077c81f52c1a5821bd2984c28110a609fa982c35d1cf93ede73d870d1f6e1fe295bd2b70a161fba981c0a7015236ba977c3f90fee1f541d583b907660efc1de8dbb25de4c0c9829309261a1fec1bc92b3258e12ec25884b9096e35fc3f68db11e1e32840838109021a1fcc3f791ef0bb63ee46ac8f731d1635e479b9053044e088c6d98e5d1b7e00ec6da905b1b2a39ec7814ca187720eac981930d0ff60de4826834b0ff93cde1a587fc9e1f1e2478752c78fee4b1c2aa87f2a58f1fec1bc92c7209a0d2c3fe51ef8f4647ba959cdbb0fee4acc79b530d8d220ef41d983b907560fe41fa83f10fee1f549779305261a328496e878923354b761de83bf07660ee41d583f90fee1f549779303260a4b7498690ad077a0eac1fc87f70faa4bbc9828ca10aba1ee43cc50ad8fea42b46dd84b9096e35fc7878db0a15b42b43fb87d51c1639ec6dd92cf219a33443a0874523124bf491886b324ca3afc7ff8e991f1e37bc8bf87ef0706460c1b192a8a15b42b43fb8dbb259e374c0fe87f09ba71fb43938f8d0aca4b1a856ce0b1cf61fdc6dd92cf19a23e3c74c8f0f1d7e36c47ff8e8b20de42b43f94fdb99fa3f6c6d9516f9cf61bea78bd28917cd4c361df83b90fe245e43fe52dda60a4bbc6dd83f90fee1f541d583bd25ba4c3478b916f1ba632843fb8edd219a45948a492d31e661fcc3f78649071e041401f86f70d0e1fe497e82db04424ad46d9900f258605d43f84dd39ba63a6c34387f925fa3dec11082730fe63f643f7903b229a1fc2969d0cd0ec63ccc3d087f2a2cb0c948b292fca5cb0e6c6fd4f378ff636ec3fb86870ff2383479b92e525a54c3e2ef875f2031)))) (q (q (ReplayFast.packedGroup 6 0x185489e4dd1a39a0fa4805536d9b8236d27cacf95225542de2a590b6a43f185490f4ed38ce636d27efcfdf1da5379e386867d1bcd4f9e1e983d71015379e24c87230df94d0633e87232681490690c87fca7d74fac9204d739ae6379c9f3936d1ba246c491a8e2321be2e82919d3eb2465431e9f590c6a4b74f9c6f3925aa25735cc89550d59bce4f9c86a50ff9ae643fa770cd731dc13e6e6f38f9aa1b735cc6f393e726da436a7cacde727ce3e52723cde727ce391a869cde727ce434a86ecde721b94a366f393e7251938b66f393e71c5938d66f38e349c67379c7194f0da7ce3c32867d3e71bce433a875d3e721d543a69f390e9148a296a761d3eb1d853b4e9f58ed2a80f35cc5ad5405a7ce290a802d3e714813ab66b98b5c9cf3022c81450b9a17236ba7b3cf671cf23ab2851c8012146213480251a58b264692a01c10920e93f3695b900e9f234f9c6b98de71f2244ac9f68fcca47f4fac775923ea8034e4c6e09228a7ff4e4c82553fda7ce379c86e8f0d1bfa38b286cd0d91c914fe63f7803f27f14fee40087a1265d4fe63f78109071a3fb29fbcd0727eb338c6d94ca9999a32a47c253f3a7de1fca9f8c38d04f54fbe400868726694fb68998b26a7d71ff461f934d188135ce5a8869516a53f2e5368fca9af335e46b953e98b3206ec3fa5151821245429f3ca37247628e26eac7ff070640d293dc7f514be29ac93d4ff79fee12fc6ea4ca7994e36ca9f2cb9723554f8e78b8bf6a7c3190c3228db099430b6c65053d385b64f4a9efc7fb044e389a9eed12927b743447cc53d78ff6089c9eb53d98dfa34ec84053d787b6414a9eac22705094f4e01d8286a7a329cc0db8a74a79f1fac04282db24e94f360fa81df01560fe40ed53cba47622643fb83fd271d4d6e6f387ed1312489471a52b1870a40c294acdb11e6e423271ecde71c7a4a526f3c95b12ba379c95887eca713294c5339388a47748ec9ad87f6a7934d3c59953c787b60bfc76b884d214546ae99091aaa78b15442a98db09ecb1fe47b288a720f538f671e8e3324d226229e1c38320614f063fd8db3044a3a229d2c7eb01ce4e929dfcb3b1ebe2cf29dece4914fa2a4a884cb3b22122cf29ddccdf1b654ec69d89012a76b1c349da53b9821241da9dbd08f199241b29dac46b0d8942f609690bc9c934db47244f99a6da3e62725d36d1c9543ce9b690f29bff4db46ff4f91a6da3e427cad36d1f293f369b68fcca7671ee42a69012a38f1fac95291c6a763225480553af86f21ffa9d6c2db0ff14cb63f9846b26594eae3fb81f31d414ea61ea83d926ad4e9e1ec9084a74b1fac01c9060a7471ffc1839032a5f71a4497d53a18d221e629cfc7ff05ee0dec8194cb7996632dc7c7539d9bbe4c1c3f84eb18e4e3ac29cdc8010f461a0480b539987363bc273fc8010d0e39fa9cbc4970bba17528efca811f963f548ef53959b7e3cf29c9d301247236ca864d0c90ffd4e4693c87f2a71f1fdc931883524094e36510854114454e2e59d867b16794e2653f8a471c894bce91c92f29aef35246bb901ea70f1c2431e8f30a70b424443a901ea56f4adc3f953838fe6119c2ad900ea68734e49a153818bb2179440651839cf61c248c14d218fa2348468f84b922cd361e3fd8e691b6a48a430d8d87210d4bce98092f2a6ff1fec713837926fb3374829522da45a1ff29bac7b90e3e382c8b3847f26ea3e9a9bdc7fd025e4c1a787c7d11e1d4de66ef9306a6ef022c7bd53758d4e1b52701c55b1c054dce2ac855b1b614dc63fe839d1d014dbe3f881f31d0d4db65509349153d439e8738a0f142d4dae3f987a1201d47068a091c09acb13b42778db49a9f353c6b28db0a6d333d467c9068a6cf341c6809068a6cb1c2473d92c919fe423a9b1c23120f13a063fe83e91d014d863f582db007e3f129afd30318f54d763fd908b113640929adc5570fe54d6625484ad1b614d5e0bb817310154d5636788a50da14cb63f987a30bd215649964ee98fee3ba47514eb59d6a1fda777c7fd0f3e3bba9a9c6a11e6543b634887230de943c687890ed14e629d45358a5f109e2972886c7fb0f423cca71cc7f30f42356275ecebd1f3e32c44005243a4861fda944cd9320f9494e7a492529e5f3cbc3fd4fb39f661ff2862d0c5251137766ee9288a21737748854e499c9238e26f4cde9145d439e8738a30a5134a248864e2fa5122fa271bce37236238bc59253519c6e2c829a7ce37163d387e5d38e1ea69b1efc1f687f4a6974ac425a87eca6934d243f985ef03d21faa9a4c7ef0bda1fca6c9d2b109661fb26a6c7f30ff61fbc28487651ab2407c7b98d4d1aea364a8eacc8f23a94d1e3f580e72606416a932d2650ff54ab633e8467255934363438d0ca5ff4bfc3ff51a9a3521fda8f7cf5523dd4aae1f492aaa5370e0c94d526b83f249aa9a2c8010aaa42ba93fc7b90fea473493f4ffd81523ff292cd2590ffd4d0e0ef81e3238a407290ed21d0fe537e677f87fea31f0de48c75155a2aa1fda89ec6972279450e2a98467228544e689c87fea28b096c8a24fbd8ffa0fa47de4c7b98f637e2908c30f242144263398f5f0cf644228b9c69d22e54b1e5ff8c011ed64b1a801d0030fed45e61859178a2ff45fc3fb4cf78ffa33dc6828338a1af439486b4e9f88fe3a7a9a0c70d09321bea89ad1350fd54a5e94b87fea67f) (q (ReplayFast.packedGroup 6 0x1ee42ae94950fe5369612a8da4a4a306bc9284d318e4e4f846ed4da58fe646241cd8da521920bfc43587fb0f5a142494c8f329b4b1fcc8c4839b1b4a1f54698852b0a5240cc1c288550ff61c7c3d685091e661ff464e87f51b064ed43f64d31a5fe34c29dac057219707f47434d838962396c6c28dda993b19f43f985db193a4c548be8d851b063cc43538efca62b12dc98a4e31a152407c6a48e309a631fec8c48da51a620e6c3b290329a631fcc3fd85090f5a19f41f883f50bb60e6c80687fd249a407c6988d49203a39a486593b51b3e1fac2a487f51f7a0d5c914940108d246740268299030240f485f870901ee03e4929540b8e4612c47f251fb8ffa2fc476391fa9cb7396ca054da59e021ff26cfc67d203e367c6a487f30f5a35647b98d77245236946be8d8b1f7a1fd477e87211cda39ac3e69018a98f335c67092d4a98b377c6fd54c38bb61fcaa60c5db235152fe1a78355281d52f63fa81fd295552ee8fa94b99bfa50daa5bc5f1202152d66068f5aa967049496254b1824a05f475954af87ce0f8c7a454ada5323ccaa55c7f507d252a60978f8ea4fb1fd41f4927ca94f176c9e2907c9acf359ca0e51f5a1ae47d48024ded8bea37b2a31c7ed1efa518aa52c6270d9d4dde3f680e526ed528e9a48d36a94315748a0947aa93f0e6c7764d318ff634c469a85051aee4032a4ec5550bb6526a8baca4714a245d43f9533b8fda039499d549ba0fa220c8085289839e4a228fbc5dd2717128c83e50f9964e43f487c8b3b167a4e2c5998673269e47dca4cca7d1c95525e7198e3d131251444b9549590021f449f74fbf9f7e1ffa9adc7eb12e64d6a820cc89190e322c820549396923ab2a48d3db1faa1fcaa46c7f31c8e5232a47cfc9162552367ea93daa9170fe434388009e530bfc794543597ba50145c19105262650d264dca511935393624086d4a73720042a6939aa48f02ac9234ec39d863932a44c6d5113e1b4a8c3cf3f230d521e3868e22a90b392c8794f0b89623c2aa25c0ab2895520e9a88b32a177064485d53a783ce4e9a8cec6e32339520643f8ed8a48f4d2c9234e238932388a923d2470df951fe2a491a5215145d67209446a42f485c8ba93491d163f12a3ec71f1a423c848a0913b1b614a969528db29c6335d47344e439c8638c2a3dc7d10f3e4beaa3ccc9b283935964cf8d651339512e0ef944aa8ef38cc870547596925012a39cb77225946064cf918113394e5e2a49396a8e350cca03938b22524acc9ed546fa2624faaa36c71f270d51ae5c28b96a1ff064487f4e79a7d239e43fa53e781ca03a407393e6a8d31b8c36b50ff8fea07f473052f397fe4bcc600543596d650d2a0bce2f24662fdc7638c05222a505a71bcde51e761fb49a087eaa6bf3204641935ea1e743cc71b4dff9bfe38da87ad0f321e938ee6ff90f49d873b0c71d4e439d86390a756cead21fd519e7568b70a80b3ab45b74de99bd25012873d0e72809392e54c8e4aa00b28b4802530b86fe4c2a797d04f1e5d514ea298800a87750ec3fb4fc39f861fda733ce670fd544ee33f913a9d6b4d2c75a53cd83164f329e3d3c71001519686483fd206d475664691d49a9f4d240f55451a8a21fda917c689245d3d9e1828f66a16f119485b517b8c7e45ea938d2710fe1383e95b8e0e9c234adc70853f7999e4fda69fcd3f1a9d35a601c80e702ea012481e4f99963a515ea2b8f98a7cb2e0c9f2540f8fda4a7ca07880aa88b267c4ce9445238546d65bb91b49adb35b46b44d278fea120469354639cba3802946d28d1f3150d65cb8b7f286951862a485d4a8bf3e3c6609026a88f511c9c4545d972639265bb8b7ea1ab4354724545b9a7a36c2a2ccf0d1c814ed63d693b4a8af291c94654558212394aa29d373273540e681c881f207538fe71f9004a80f2d1ca035451892e17d4a1d53e781d61fec17c93e71d11511ea238a7ca89f1fc450791e71f21413e3fd9053107e413aa26c7030e361bfaa25c1f903b551260428db2a88f3f5452f50d1a1a23e62a22cdc51ac9510e5398a751ea706dc7a94fc38bea3f0aa08c17328214abe7178bf69c2f3cfc70b5081967619dc59e50d1a2564342769cb3b167a4e2c7695235a46a4202a18c9fb0fde1fc450791e7286144cea039133255d51065979432a5d34ba4405543f81ee4332a1eca971c954e4e5ff9393180150ee2a485dd20fd50e67179232a86f28ac80252a185264a82a1ad32117263c5c9459232a45f119c9175433968a501aa15ca7d285550c68708f0ca85f1cac79850ab8e1242aa917c54b245d50b69378db2a0ab0a4c82a542b965e2a4c7248b1aa853164c83354279e1a294a895cf0d1c894f769ee912aa84b2c745975423a5162c6c5c98b2f16fe50865a2940716d5506678b8c312831507e5bf8edea83b2a4c724541b9e1a294c533541997ee3014a0bcf5b247d505640093731cfd504e5ff9401180150460f2903ea28b01440549144a81f07c47004f67831e45427b0cf611ecd50362ed87f2a81736c48a1c47d22855026894912a9a0b1fac7dd8d371a0a3972997c8010f464cba7c3c7f30f5a3e1a7e6ca7327d229d2733c43b09ca399a828d05320a23d547e64c9d8fe61eb42848c9ca1bf48ec0c5907c9d6b128c24c8eb50fd9388e39386fca46b351c737513b8c2a44ea7a9d3e91b6534be6978f52a363) (ReplayFast.packedGroup 6 0xb5c8d354cb81163e3a7f4cfe92995398e1cd8255249946de04491b6a7cf1fec1bd93b9a7721fea98dc7a122821e62730c5550bb63e2272bce5726bd51f63f58555256e337472e8f4724ea3a2c9b550779cae419291bc3bd07560fe43fb946d05b6423c9db92369e431fec1bd8e88a9bb53743f8886b24de1ff2a6eccb107f21fdca6e86871fd61e8c3f8855507560efc1fa886b0c8e0d8494887ed0e3e34847048e9d1e424d2c38787fd20ee5284a3e87f51b7607f40978e611cc941de3f587fb20ee4c6c9f39447256e49d47a38e631cc9537665894dd0c8e42b43f583ab077a53743fc82db211e4edc04092ef1cc953763fe87f110d649baa6dd3b71e9d48de04092ef1b5d458643587fd04b21fc41cb924c9ed347540d881b910153bbe3fb85d70be241faa6cc5650ac6459a937c397249935666ac8d791b6937e66fc8800a3071bec35486d8a5331f444008cb10fa2428a7f3c7f10736015c7f35361a692176c2ee93610fdd41c69f491d4a5b71fe496d90709a9b1fe466792db1a9952ee87287f1141e285ca5d4d8794a249ec53691de9cdf1fac235870d1cdd35366678cc720e14d160be87f0a4e74d2491d81c120f9367e11382c29b2b0fe499f54478256500a867ce3d21ca285ca1b8a53219e511c3f95411a8221fba6bbcc05247f3d6c91f500d8fe23ea4781914c993b0e44818528d94be4a3281cd0390fdd52b6112914ca3e71fb44c4922521b94a6e3ff82f7072e40da91fceeb247e3f7c3ea8e429c9b1c8c72651f99442288c3f891f9253534ee6718cd7205144fe91d93ab227e1fd26bace0b0dfe36963218e12a82f2fc4a0b87fca8c312c4a30519d84aa46726fcc3e91d2546768ce8df910021fcc6d290c90d024cba6d2cda5073644e2982c2332091396e8be949c9bf3369417f839b22713dee3f68e5d1b6602247bd537da6fa41daa36c67d28d94d4e6708cd702dd450e84e8d8923494e2e2f1938aa98b37bca625059815241626d2c7fb0fe6176c28487ad1b4a20049c18e7f21921ccc8be839b22860e1481951438ff61fcc6d288010aaa4ca43f585db257611a43d685092706450c3f68057233a0e6c9a991410ffa37e49448e5b1bde4c146a4901d1aea36d469d8d391b8a47cca314e5b897217529a9d353200d36968a187ed00ae1fcc6d285490fea07f474387fc9b4b36943fd87f30f5a14242ed839b1f0e119c8be86151cb6432443594ac9cb7450c3f680570ffa396c3f985db0ff63e1c1cd8da508ce1eb48be86150a1240cc1c28f330e3e32726d2cda5060e1ff26d2cda522861fb43fd87f30a12176c806923b0a9235dc1cd924c9aef407c3fa81fd00ae0e6c3fe8fbd1d0249f409794ab046633046718db3030205ba806c7fb0fe61eb428485db07363564806839b249940366a48d751b6a186c80687f30f5a35646bb8d951b3d4c166f7903302a24c129acc12f0fe936961cd83852065450e3fd87f30f5a14242ed919d22864e0c6d293590a5614a48be927326894d666d287f322864674340932f21921fcc8ce8da522861fec2ed92bb0d021ff49a2932f0e6a4d64a3087f5025e4cd49a687ad0a121554234839b20660e149268d491aea35346c390469b4b1fcc2ed87fb0f5a14248a19383073636942958529253249926d2c7f322864674a4e83f91b1a0c1c3fe5299870a4a644359032a8c317d4a30514390021fcc2ed919d096219f439191430df63694864886b2306154469851838ff61fcc3d6850907363e1c35994ac9b4b4674a6493411b4a1fac258867d0e461bec8c18e7b24de376c3f98801073653643fa87f30cfa450c25885db233a0e6c3fe8e811f7a08cc7778d8522fa437c7b48f9f1bde49f4a558ce322c13bbe3f9867d22861fec3d6850907363bbc819917d070a48da777c39b0fea3ef43f987fb0a12176c777838520653da61fc8d8c9ddf1fec7778f68a9b312c42fa854922fe0fe46f854d79002401c805923b24fd328e651816e9de3300439d8ef0a9ab395c7c754d39dc24402a68c67d1fd547ce3958ddaa97f1ff4a5f91f2a99f1adc35a901aa99b45340b754cb9ffa36baa64c67d281546763e88801233a0c1c3fe501988ce3e1a6c5d1eb271a36d27a6c5db0a12407a7f3c1fd1fcd467612a87d507363bb2778cc0128261cf46a44d758fe6140c80f8d75215135f6281947e9ddf3524a005495a4be36c2673c12b24e2339c82b4da584aa369273fc8010aaa1f4473f4ea58ff61d8c28087351d4936966d2880107361a04a4a8eef0fda015c9298d7d21923bc48ce87fb05ee1ff2778c8010faa16f47788f4d202d35f66d288010d020e6c77687d51dde1fb402b9253266a1fca929c7b91e3242fe0fe87f4a33b20043cf86810ffa4ccc72dd0cb0fe94cce400855d26653bbe6d288011dde2264a4a85650b7614a48b34eefa92a14a42958da510021a047778da50fa22002777ceef25fe396c3fd4eefa1923bba914c7fd025e4b1272dc8010d021e7c80387331cb61fca9dacdaf00aa3a1a94dc17d1b65397e0fe8e5ea92b525494d87ed03fa015c74387fca5371ff41cd929b05ee2154819529b8e46369440087d10962376c3fe868107361fec3f985db0aaa450c997916b228240cc69d929aa66b20042aa93349b0705ec4054cf58c4e42d2680cd0119ea360a777ceef200d360e3fe812f208952566d288010fea))) (q (q (ReplayFast.packedGroup 6 0x45f467c8ed520f93d263f582db260636bc7a48ca926393c9e3f5821b04424c0c6d98e5d25bd3d2673287eb05b64c0c6d7931d006a03ac72e8f4904420a1a973c3ab1a1e4f7c34883f90fee32c43f9855525cd33ae3f582db211e086c6754ed5a5a236ca7f8c3f90fee128c65894dd0fde3fc476a856522cd3b561fc94dd0fde1fdc2f18ed5196221ac6868d0f0d220ef41d58f2727be1c543838e7b0fe644347c48fa11d161e647b98fb7211e369c6d18d7b231220343ae8f329a1f32c41fc87f70d22343c3f594dd0fde1fcc2ed85551e4e39ec2519155205e0ef41d5886b221a42cc8194f278946382a687cd0f25de4554658886b07f20ecc1d583bd29ba1fbc3488f27205e3c547108cd30fee1fcc2ed855526063e8c6d98ce509463b543f88def0092382ca318e7b0e5644347e04ce59a1e334c43583b307560ef4a6e87ef205e1fcc1fc87f70aaa3c548aa8fa31b66397479392ef2606384476281ed0bb60fc496f8e8519c9346e3fa87f11a36347468c81f1281e3acc3958ddf228533963f88daf00a200c48308ce51a9d3e8e11092fd19f2341c8244cdd8e3e1b52675d0bb20de423c6d78cff1b6600c49a34d0f87560ef4793902f1e2a334c6878ccf198e4b6a687d4dd0fde0fe43fb87f30d220ef41d583bf1962343c65883f9077e0ecca6e87ef0fe61fc43fb85550d220ef41d5808505b641bc661935f205633ac3dc908c9a1f1fac2518d0f1d1639843fd822719ba4eda687c7f10fee128c935855524fe1e643d087fb1f6e382a66ece7b1c1533ae3f58085191e0ef41d583b3077e0b6c8378cc3199e1fc481591b3205945563f883970ff9465e6f787f3232e119474c90970aea3e3a710c7f70fe6176c2aa84b122fe1fc426a86fb1cf644347e083970ff944363f9838506f244343fd91891f123a2c8474f1599a653743f783f90fee1fcc2ed8cb10fda12c478a87f10fea388409787fc9c4353743f783f90fee1fcc2ed87ed196212c478a855522fe37bc3f883b3077e3e3c8138cc125de384408c8e2122aa0e5c3fe5155a9ba1fbc1fc87f70fe6176c3f68cb109623c542aa917f1bde0efc1d98f8f204e330474c85f922aa37ec7d48f3f193e33ac6d98dc519ba343c0c185430a7a150493c8db51ee6425c7d18d570e3a3fea66ec3f90fee12c4348886b0e463f02669c3b310d6334c66e92c50fe13f163fd822726fd46ce3dc83f90fee348438f86911b764bbc1698efd0daa188c8d9502d8fd6397416d9303263a36ba846c2d30e3e36063fb84a3259e1b5436c8d8108fe3c4a817d02f07f21fdc8468d211d7d40be846902ea5f34be43f9508d8c461a446588643211a1ad474e4d0da2c21fda817d4dd0fde0fe4658902f22fe1a443fb8d0d20fa176c3f94d0d8b5e382c35c86b7201d40be79394dd0fde0ecc1df83f90fee0fc425184b1096e384c3f587ed22fa36ec8178ddf0fe6176c3d18d0d2352395c2bd8daf0fea40b466d85691ee6384474581b31d8a07b46a787eb05b600d47e24f27a9ba1fbc1fc87f7196236f47938c8307f21fdc2aa87f2990745fc25b917d2022176c3f94f279bde53743f78f27043632146de8c830d220ef41d983bf07f21fdc4358cb122c21fac92994cf196221ac1fc87f7077e0ecc1d583bd0d223c9c9298def04365364658886b07f21fdc1df83b307561a44793925322c21fac6f7821b190a36f464184b11c2616cc2db87ed205e1e646ef857b0fea3e3c045946d0fe24b1416d8e6506f20c847a754d98fe209647058e7b0e120de48b087eb29b21e64a23832127ed533e3fd94cf097212c425b8e130b6616dc3f691c11d4a1e646ef857b1f1e40b43fa82db1cca3a640458cdb20f23d2c31383851d6e1ab479954cf8fee1fbc70587030d724594a678d9d29b21e646d38da12702403a7d5ce610fe54fde97d92290fe9511e97680850586333c93f52538f461fca793cf2724a6087c3fd87a10fe5494e3f88f270efa36f434894dd0fde0ef41d583bf07f21fdc65892531e4e1df43bb8dbd0d2253743f783bd07560ecc1df83f90fee21ac25184b71c261fac8be902f1bbe0b6c8478e8b1f3a46a484b8def0ae63e3c74c871f0d9e189c9835253a2fe382c73d908f1d163e7483e917d1ffe3a647458def0efa425c2ba94ab0ff93c9ea6e87ef07f21fdc7ce87f129ba1fbc10d8dbd0d220ef41d583b3077e0fe43fb886b19623c9c97e92530f32511c25b8e1322fa40bc8d48ddf0af637bc8138f8f0fea3a649bd92c50c4e4fdc75b8dbf0dd24e447b954478fee3c6c83e852b288e3eac8474f2784361fdc3f584a31e4e511c8478e7b1c15511e745900e9e4f1fdc3f584a329b1494e2aa87f2a9bb53743f9547b8fe245346d9812525a9538609781fd0359539679f865ca9c7142488651618d0e3faaa6ed4dd07f21fdc8b083bd07560ecc1df886b196234843f894e30fda5394251934b096e5382a3ec7eb02e2453472e9319810a49d2a70c7eb0fe21a443fb8383007e45143fe839729c21ff43f5855505b6089c11087fb0f424c6c8a093191cae1fd46d78fbd28fa4a12a70c7f929c21fc43fe83970d22155498d914128f6494c3fa8825025e52ac045900ca9c31feca708f270446511c6d791b71b664534024903d04ca49baa72c71f0d221bd4323926f0ff9538e25890ed0c8e49bc3fe54e18ff63c9c1118e5ca9bf) (ReplayFast.packedGroup 6 0x29c83b4d0b87f21fdc2aa87f299eb0fe43fb8cf50aaa1fca67ac3bf077a1a4475f87f910d653743f783f90fee4d2c83b8cb122c21fac8a283b307e20fd467a87f709624d2c3f5914501ca46dc6678cc31a6e3c1c815872b1a1633ac7d38dae99eb4bbc3fe871f1b5e33d47d394bc99eb3a6437287fd0daa3adc1cb8cf499bb4e7483c5077a0ca41dc74c86e519b93e9e7d3939d9b7a08746768e130ff64e7439a8ef299d71ff41cb812b258a4b546898d1119d2202a7d3cdaf1cca41e431386e51df93afea6e87ef077a0eac1d983bf07f21fdc1fa886b1d7e1de43c48fa70972128c9a584b1096e1fac8a087fd05b633ac3fd93df1f8a4b4411383791b3e423c9e08ccf199a0b1c661919d20563c1c89291b31a993e9e75f87890ef253743f783bd07560fe43fb8fa7228a0b6c93592ef19d64b6c93592ef1f4e0b6c8a28ebf0f021a441de83ab10d632c47a48db91b5e399410d9079211e189c38f91829e9349ac9778f491f4e0b6c75f83ab076621ac9c58d851d7e1e24a6e87ef07f232c496b87f29b0b45043fe87fb1f8a089c1bc8d852782096401d9346a5b70b0c10d8daf1b724b6a6a6c2e91d8a3842675ce8b1f3a33ac95b92bb27bd49ae7d382db1d7e1e24a6e87ef077a0eac1fc8cb124d635349358fa7010a451475f87810f121a441de83b3077e21ac6588e0b0d524b6c6678cc320564d7c8cb91b321661c7c39a8daf0db2455c3fd4d4da76e089c3fd914125ae1fca8abc62722ad4b6e16d8ebf077a0eac1fc87f71b3e1fec6909140a4d73e9c04282db228a53743f78cb11d7e1e249358691077e349496d8e0b0d723ffc74c87fd26ea52aa96dcdb9077a0eac1d983bf276e4b6c6a6821b198640ac8d98daea32f333c9ba902a9f4f32c43488e0b0fd64e2c65883f929ba1fbc75f87890fee178c8bf869107660efc3fe8fa7025645e495b91969f4f3afc3f58e7b1f4e089c3fd87fd072e086c110938b19620fe41d583bd29ba1fbc34887891a1a31ec3fb85e322fe49ac3c08e651b5e4e8c028838521963df4a6287f51d3e42348378e8b25753a7e3f78d0d0fea1fdc2f18db31b7e3a7c23f871f1d16130c84e92db1da23c446c04fa7a71632c41fc83ab077a53743f786911d7e1e24686926b077e423c7458fff1d321ff47d394aa9b0b0de41428ca51a0652ca9c5ccb107f20eac1de94dd0fde1a4475f886b0f12343463d87f7271614ac8a08f130ffa1fec6c28397044e0de437b90331cf639949db92ee98f71fdc3c4938b0a56178c3bc8db922823c4c3fd93df1b0a4adc37b8fb71d16403a7a4c69119623d2438f8fe49e931fcc1fc87f71e920ef425187eb010242ec1df934b18f6395c8db8db90d220eac1d983f107ea21ac658931b19620fe43fb83bf1e92128c3f58e57077a020485d86911b724d2c63d8e99236e53743f783b310d64adc6878779256e1fd42ae85db25c23dca98dc4b90fea157498d87fb1d32425439586cf272a189c9bc909ca12b12e43fe83970fea157498d87fb1d32128c3f584b1269642543fe80eb01aa039ca5f9280a12b4b8484a909d1bde377c7008f03009252ca9c3c627260d4b8625c855d26361fec38f93958ffa1b3c6c48627234a4e547924f498d2232c47a492e107f21fdc25b84b919621a449c38c8518fa0ecc4359173256e343c6689141258a1fec18e9236a2e70efc8bc87fca5c31c7c7f253878fee1fac25187131c153a4674580851d213d2634883f90fee3d2438f93869e931a441fc87f719623d2497083970ff94b863488cb107f21fdc31e92e110d60ecc1d583bd29ba1fbc8b992e70f121de46758ff10ff6413475c8e0905b64d949a5908f19de36bc64a934720b60394a59504d996221ac1fa83f107f21fdc1d983ab077a53743f78691209a45cc973878929be1de46758ff10c7a4b843fd8eb91c120b6c9b2934b211e087c8199463064607c49644f498fd6128c3898e0a9fe31fdc39a87331c261c7c7f251738e3e4adc34883ab19623f948b993dea5931ff43fd92c926ca3fc4a598ccd19863c1aa59c7fd1b663cf4a59517387f21fdca6e87ef0a02384c3119172a09b1a441fc87f70e564e1c3fc8ebf07f21fdca6e87ef0d221cac9c3904d0ac632c47f284a30fd60ef41d587790e6a357c3fd8ceb1e9236bc02883f90fee1a44658872b1fca1ff463f94dd0fde41346af84a30fd61de42b193870ff233ac1cb852926960ef41d5863d05b650bc9b2902d1bde035c85f91a8a05b3df48164f498ff2087c16d908ea17f4d24841504d87f21fdc3488cb10e563f9425187eb1c2636f48a28dae9fdf3fbc7725463a60636bc0289462a21b2e549454ebfa9ba1fbc75f83ab256e4f7c28487f2a2cb4f849484ebf8fe23afc1cb87fc9d7f53743f783f90fee3afc2ed87f29d7f0fe43fb92e70fda53743f78cb109621a4495e92910c8a3afc7058e7b0c8e0ef41d5886b20660e141bc91652219537e3fb84b11fca13548bf4ff18ff61fac6d780311fe24d1ca6f904c9fe300c4022836120b14b9e34894dd0fde0efc1fc87f719624b9c3bb878319d63fc485f527f8fea07f493f50bf8fee1fc497a90bf24fd33ae7458f9d201d3fc61df8ff10fd64b9c72b87830eee0b6ca6e87ef077a0eac1fc87f707ea21ac65887f30bb63dcc9f4859925de1fd473281b7037a06cc67593831e4e0b0c7a48dbd20f2)) (q (ReplayFast.packedGroup 6 0x1fe29b5c7f30a124dcc2f4936aa94f529c3fb4d4f9b863fca8e6d1cd2556445e45790129a87350c6da53bb9f523c949dd4ec58c8e4ebc81a4cdb8c8e37527b6c7f722fa529a77ac7fd2092211c822545b809253326b0cd6128b532f66638cbd2051330e6678cc32051413e112904e9bef2e3476e8df6a68b25cc3f589870fda3c3492d8a21144647ac9a294449c231fb47a88db508ee3feaa61c5550f424052828c7fb1d16021479e9050a87f086c84750cda19a50fc0788f3c9c4f053c0a5905e9a0b039489a537fa6ce4da4822536384324d8a750c1f523ae3a8266eccdd0ff9528e6678cc303593c967d48c9f1bf5346e25890658e4e376a6f5cf9f112637aa936d26d100152863fd85090f42363a85cc7f70fa2155496b94a6a0f320043e8869124db4ccc457926ca02f1e8480b539d8ffe0c546f84d5f8ffe0de417f9034a177020485d51618fa2458295dce8b25754f561bc93d4a5eb1f543fb53558c8e388a66ec23326e14bbe5c291072626443c8718ec31fbe3d6c6028bf71e2e4c849bace491731406680c87f2a42b1d9490a4f1b8ffe0e1481a54cb872e0c1ca6e8df0a5e30c1c3fe4d738dce1bac4064ebf8592202a982ce5d1fba4c12a6ed4dd0fde0fe465887f71d7e1fb42589267077e1fcc2aa917f0fe237bc6b9927d0ff935cea6e87ef07f232c43fb8ebf0fda12c43f9855522fe37bc6b992670fea0ecc43587f10ffa0e5c0978e871f7a3c0c7d48ce325e135cea6e87ef07f232c43fb8ebf0fda12c493383bf0fe615548bf87f11bde35cc66094ab0ff935ce93e87fca1b7436c8988d731fa22d8a75fcebf0fe134863fd8db304463a2267ac7eb0076039c82e5077a19e507275fccb107f21fdc75f87f929ba1fbc8b087eb077a0eac8a290771d1633d469087f5299642ec78d8dae9c0f1c7c77e4d219d7e1fe43488cb129ba1fbc1fc87f719ea348470386430fee15749ba8529294e1fca67accb107f21fdc75f87f910d653743f791610fd645141de83b3077e4d2c67a855d25de46dc66e862726a933763fe9307025633729aad0771d1632c41fc87f71d7e1fe4a6e87ef22c24d2c3f592ef01ca34dc9a48cf50aba1a4438f87b91dfa4d5435786a725ea35d46af8529235215d47b952ef87f21fdc67a855d096e4d2c25c90771d1632c475f87f910d653743f791610fd6451434883bd07660efc1f883f525de4e7483c8def2172189c38f87b929423bf49aa87fb0d4e3a646ba90650ffa14a46d78231235252cc9a48d1aa17332c443583f907ea0fc41df83b3077a1a4475f87f920ee33d4977939d20f207c46f787f70aba12dc9a584b91d1645843f5914529421fec85c87eb29ba1fbc1d983f90fee0fc41fa886b0c461ff4792917d219a528c8d44d1b81ce34da83cc7f70aba12dc258934b09723a2c8b087eb20f2189c3dc94a10ffa4c1c79287fb068e049479e8e5d1b7e00ec024905b1dca0b6474c91a702fe346c3f95079896e4d2c25c91610fd6451485c84b709624d2c25c8e8b228a1c7c3dc94a10d9e1fec74c90650ffa36bc11894b301ce012477250b9a9421fec3dc871f1d161b6436786a71d323a7483287fd0c8e42e266ecdaf1cca33729cec3f90fee33d42ae84b720ee3a2c6588ebf0ff221aca6e87ef22c21fac8a283bd076642ec6d78e651b7a4e748be90790c4e0fe43fb8cf50aba12dc9a584b920ee3a2c6588ebf0ff221ac8b083ab28da1c7c3dc94a126aa1fec9bf857f06f246a482993491a0933d61fc87f7096e12e483b8e8b19ea32c475f87f910d653743f791610fd6451434883bd07560ecc1df83f107ea1fd485d81fd299636bc6de8e271c26530c3fa81fd0fee1fbc8b087eb096e4d2c25c8e131b7638443cf91411dea1e646ef8f6d24fe3e3c962930719b61ff4045862719f63f746d98eb71a6e36fc36f8f7524f21fca708c7eb0fea42ec73291451b5e4adc3fb84b126961fbc8ce87fb06f20874829907926fe33ec72e8d3726921fcc70890a9023a3b14838911703da36cc6a780491a3a449477154c3a98633ac3cf91411dea1e646ef8f6d24fe3e3c962930719c6022c3138cfb1b663adc6df8d6d1cd1532e3fa81fd07660efc9778129299541de65883f91d7e1fe4a6e87ef075641dc6854e278aca158c70991669a1753743f783f90fee3eac1fc87f71d7e1fe4a6e87ef1a160eac7138cb107f21fdc75f87f929ba1fbc8b087eb228a342c1de83bf1eca1ff43f985db0f46403c95b91791b5e4c0c8db4e279c4e4adc3f985db25f13d9665883f91d7e21ac6858cf50d220ef41d992ef0fee1fe48b087eb23123d943fb87f922c21fac3fd8223296600ec8c48f3523de1fca79ac7eb01ce36fc98187f91e6a39ec82e93491ae239a27b2cf6523de1fca67accb107f21fdc75f87f910d653743f791610fd6451434883ab076633d47458cc925de398467a8e8b19620fe475f87f929ba1fbc1d590769cc3342c6d787f31cc2176c74287a30ff635c495b8e27231233fc83d86f10dde4baca5950779b7a1fdc3f98f1b0aaa176c70984ff25f133d665883f90fee3afc3fc94dd0fde45843f58691077a0eac1df8cf520ee3c6c1fc8cb119ea1fdc75f87f922c21fac8a28d0b0d220ecc1df8daf1b764bbc6678cc326ea40aa78dcdbd0fee1fcc2aa85db25ae1e8c78d8db108ce4e0c7c392b719d71fec10e8e26a0ef) (ReplayFast.packedGroup 6 0x499c2ed8def14be30348b787a127f63eac2849009200e43248a087fd1d163dcc9a6837906ba119409792491d0e4dec3f589731e064b147928ce1255238f49188db329763be48708fcd27d2330c528943d23aa299c9a7934514fa2ccc5bb8e45283a43dc9ed8b1b1dc23e5c8948f7f280e2e7ca1a516f8fe64cbc3fc87f10ff645bc9538f4506f236e476787eb006a3f8c81983970ff93d163fb84b10fa2459a684d16b0ff945be3fb87d109621c8c8b751bfa93a1fc43f987f70fa249043fd939f0ff949069fd90c924de1ff278dc7f11e361fcc91d87f70fa21ff4348916aa4cb2cbca38d43328e22cf29ccc25527313c6e6f883970ff9375652387f314ce390452f8d5fa92e50c290ccfcd2431396e72d87f6a93b063c0c88e65077e3c043fe532f8fe61fdc3e886871fc24cbc1df83c10fe252743fb87d109621a1c7f0923b077e0f043f987f71abe375478d87fb0fde3eac2848fd90a52119c932549da93a1fbc1c19240a65f1a1c3fb87d10e4e12c491d87f30fee1ff499790c90fe20e5c7e0924d06f21fbc3fd8fab293a42bc8df4fe18c8e4a428dfc46722f9401e80390c90ffa0e5c8194d7797ee44446bb540384420a0a747c3791d1d3be65078de92976295c7e5927b14a6499ca185307911e40826ccc65d1b32198a680ce7b1ae9522e3f88051219533fe1fc8cb10fee12c48bf4f2d9e5a413c6479318a5d7364c37a4d518fda12c43938d50a4333f5495987f51b7e4f446d954298a0650a2653cce1194d4c7e0588035263d332e3f88fa910523acaa60c549298150363fb923b281a526a800c7ed09021c8c2fa84b1200132fe65f8ccb20514db68f5936d23f14e960c58c9b8fe6291c64d508583c2421294acdb10c464a529e7c7eb01ca4f3a9f9cff31b7e37da936d3bb024a36ca75ac80122821e8480a4f5d8ffa3d741bd8eb52535413e796904ea6673d541ed93329d6b3ad43fa85c10b8e0fe4400926d0f724fca936c3f910021fe434887fd1eba0bdc936837b1e5a070c6c984a309621fb49d283f91d6a1fd42e3939f0c8e4ccc7aa904f191e1c7c8bc544ba69a45c2936c4b9096e0fe440085c722821fcc93693fa9ebb3d7493687fd096212e425186910fda3cdc3f58801289636ec18381952431532e3b194e2a4db0fe434888009ebb1fec75a87f50b8e3d741fc926c9ebb1ff47ae8801060e128c3f584b10fda512c0c9819524330e0c73292189ebb3d74a6587fc9ebb1fec75a87f50b8e49b275ac5c10b8e3ad40e6818b097212dc3f988011eba1ff41bd929a9ebb1fec8a087a1202940ae1bd929a9d6b1ff40f985c11b26171c75a88010962128c3f687eb20f640ac3fd837b05ee3d742e385c125d6128c3f5902b0ff61fcc3fe82f703e612c43f6907b19fe3ad409783971b26522c99a8d01269a52cc983939f01ca46dc0458cf11df2500a7aec7f91e5a1a443f587ed0ffa0e5c68082db263140ae75a85c10b8e1fcc25b8801097245043d09014a5d73ad440085c11b26171c8a387f30fd6127c24d92eb0ffa0dec94d52eb8ff61e848a0901499ff1ff467f87fb06f64a6c3fe8cff0ff60bdc75a88010d3607cc1cb85c10b8e12c425187ed0fd641ec68084a30fd6070c67f87fb06f64bac25187eb09621fb46c98c8d2056128c2588d930fda022c2e38eb510021a6c67f87fb03861fcc1fb83f30ffa0bdc09781f3266a3d748df87ed0fd603ac7f08d091e8946fe9a681b9036246fa7aec3f910020ff47ae81ad0aba4d349f787f2a0571fe416d9318a5d745346d9810f007e057a83dc1750092039c01c8ea7207933fe75a88010d36171c25b84b922824fec3f94eb59b260fe48a38eb50fd5500e6d78fe3280533f6323863d070600fc67e4e8590020f6c17c8df89cc30c1c400937322d533268508f789e6b48ec79a54e3a9c61feaa38d43328e219cc59d4cbb810232ec16d8e74a123140c29e90909ae34a2ca39d473172947be3fb91d7271d3cd61e090129d2b4d2c2e08e94a5f31fec17c904ea2f31bd496786ff269639ec98c504f8ff636cc79e904ea01f39946af4f658fde45f480e4d0b8ffe0e5c18390369adb46743f7509f8ffe0c2c7764dd99e7e37628e6c3e923993c863fd837b1e594c663f58e5d263236ca680cc8f0ffa04bc6808f0307d24aac8e68f551e4149263f883972491456612d9158a5771fbc08781712071433e23184751ffd435683f87f11bde015c6fd534da69a1ff290bc3070ff937a66f48a2121ce4a3c4fd89f91092288a8bbc8010fee1f441ff4f618fda3d84738872d22ed47368e68800a76b4ed43f8521da43a485a716ce2d21a93a8675087f69c5b38b486750779c5a41da673cce70fe1527ea4f87fea8ff51fc3f94f9d9f3a4aea937d26f0ffd432e86587f0a73f0e5c9cf549da93a1fda6f6cded0fd947de8fb87f6a7874f0c3ff53a785be4e9a9cbc5f5272d42967df8768a50b0c440c792849db7200476d90a4a02b200480a88ab200d37ae6f587f6a1770ab485d51b7814e46da731ce630ffd52063fa9481213d374e6e987f6a5131f54944549ba9361fda7fec2611ff937de6fb8b8a99d7322c64391f8a143324464691f899e733c467990a0a40b1fdc8eb92049c5307f47149162a24b1fac072807f24e932961bc8ca49a3b0de48194f058ffe401c3fe90c91e093bfe3ff90070ffa432477f543fa87e))))) (q (q (q (ReplayFast.packedGroup 6 0x38fc6c353cda5b227ec94790e721d243c45238a54a5b34b645078de8a5b343a45238a5521e238ec87a8d8715122a2c3f9926b25b220040c593cd15162a243f992d9272e4bc43f853cd92e638f48fa87f113f207cc0ef8c9303b60fe43ff52f195161f543ff880125e237c41cb87fca72f49ac400818b141e52ec7198989130e4e5c294852b0ffe0fe49e689f9251e285ca1b8fcf150229ac52f922f0ff23b6c3fe53979c66261c935939714be29ac5408fcf286e285c94789f9279a1ffa96cd2d915161fcc3e8926b151226244c384b10e4e02ac9598a0f297638f4702916f12e6297c8b08a6b0ff22a049e88fcd1f9e50dc50b928f13f2077c3ff8cfd151612c493652d99c6652ea67ec03f0c8e33f496c8f411f3a1fea85bce3321c94e5e7198e3d13124e5c4b94e9b94ae294c7e54e058a92176c7198e3d1f5626244b985f51c0a1c9c294852b1d3642dc7c6522fa45e1c346eb93e11c454b6e4c48e33297549ae3fa8a5d1faa3efa7e7cfcd19d64e347e74d4da1d243c45238a54a36743a452b90f0a3bf295c53591de999b29743fa90e921de43c47ea8a4914a94c1e98387eea923434ca485039964e2cbc899528d8e26128c6574fef8fe24c64a3e81fd00923bea9c2d3850fdd3806700872b1fdd5246a48928c9cdb39ac7368f30a95b1fbc3fd8109277252b481c52bba576397282fc7eb007e4acc82f517f9bde07cc8bf4d918fa236427b2c7f103e6062c6cf50438fe207f482153c38ffe0e5c9e152a58fde08841c192a49feb010401f901c9db73b6c4005011a022221c7fa547396c644bca3950c7a19237c2980cbff18021d64980936d0fde50fe8f387f0a26744cca1951299eb2537418383d0a80f50cca0393ed22514eb69d6943e9d571fc402b839d25994dc63fe823526e1336666c8eaaa0473c446df920ca60f4c1c811523397ba2f8c91987d5218d461e16582c526ad3ace3f88eb3230e3ea2a3dcc91191a32241cb947aa56b1fdc25192b4a17b475c85e8dae9a3f1ee475d90129a471fbc6918d1f0ec610e47b24d9f8fe21fd43fe839719f53a0e72183fd1d8549864cf899d24c23a0c88453d38ff6089c1bc82f726fa3a2472793d2a72334d49c8508ba1920bdc84552e58fe2015c9724f718fe617a47b84ef3872e1ffa99ac8010d024cd276dc3071db535de78b8d76999f333c6639068a9ab4d343dc94d49f4f361ca1e4e938fea1ff41838cfa9eb33d644358e92a54f1ffc953886b1cc53ade74c8eb69e8b1c9c94150cf8d3e433a71bce370fdd4ac695887fe9a9f353c6fb4cfb8fe21ff47de8e8119f633026b9cd73171550d63fe8233068e3bd287dca5f14cd43de87b90fb27da2cca7bfce3d21c13c6e0978f1aa68b1ffc1c18d0aa7d3128ca1d52318ffe0e0c81952a989461c7c95152cd8fe204bc9665007942e50da9d2d43d1c964e945444fab9c6638f44c4849912e5328612d8ca09ea317dc8dd4da5896e12e46d29294a3b31e8495587fc9abb323c6488c8b0ff60f6c97c516f9c6638f44c48eb112e536467098e089daf1c7c31186ce9f7f29ac54053fb8eaa1d5c4065441964e3f24a2053239002062c76d536da71a4db2697cd2b1a5d4ace16d87f91cf61a1c37d4d2f9a5a34ba953c7ff073609549e14feda56e3fb2649c1cf19261fc43ff8df1072e1ff2936c7d121d933063fa812f1e4a49f4a558cc124d938de01e8175207d350e79f8e870ffd3c6e78d87f09c5b38b43f74d5b8fda12042fa8d5a9b1312043918d889ab740043918d5b1a853c6e1ce8dfaa39f3f448e74edb90020fa476d52cb8fe615547b94c9399261fcaa2ecdf728b93ede8a687eea8070a4ca014ff798624bba649cc930ffd32be37c88a90ded324e64985551002154c2a885bf0b6a170c6c983150626379479d87ed0fd61c8c65793e10dea3cdc2228ff6995f4f8437c4c938ffe342418387fc9a1320043e886911a11499e9338c9310020bfc3ff4d739ae62e32649d2672192364c64980af197232bc05a87eb0fda1f44348872326821bec3fc8fb725963c6a649d26719261a443e892671b261c8c876940b0df6191c73d8e370ffd324e3f680b71fc61ffa71bc30106063f8c71b8c93254e1fe27e7d3d11f9e4aca933c1cf24ce1fb405a87fd264a3ec43f85267a4ce4c8c3238d930fa243b2933d323039e072c6c992670fd602bc99287f11f621ff2933d26704aa1ffa933c6470e4e1ffc6f892670b8616e49fd8fbf0e4e3b5c76d8695269a36448b787f51aba12048ec8f50a7f7379c3fc4f519b6a3d4422184e0a2df20041f487fca4cf466c6ed8ed70ff146fe0bf880a9e373d541ed9014999703d40429062a2970b6c01f914a99af338466b8ccaa647073c9914eaf8c7a3aba716c43f2039436692d8a471c8a38f48fa91750fe643647168fcd256637148fc5323a6461ffa8b2c2550fe20e6c776524196ee3f445bf8b971726396e990928b1bba505a7eecfdd069e0d5494f530d9b66453401c930c9a5314247b250b98d3a1a7c3fb917d21713496a6e8d0a9e871fac9a485db1e86417a997c127208d52763fb87d1096242cc348949d0fe61fdc3e887f1265e34946948e5b0fde49043fd939f0ff94cbe3fb87d1265e347c8b2532f96262a2452390eb265e1fe4a4e8a0f1bd229548788e3b0fe648ec3fb87d109621fc478d8c2f16c646fc3f789f922fe) (q (ReplayFast.packedGroup 6 0x423a711c7ed011603947724f8d8fe615242cc90a8a13339ec37f4ddba696376a7f6c7f30f5a378c6fa8fed21313d0631d92d8a49f1a44927526d9c8a4f6c589940919923e4299cc68b0f3e4ce2a54c7f503fa52a287dc7f3148e153452890fa99fb50249e88fcd277d4f7690c93dca2eb45d45f14e059fae51d2a6fca67283935de5c19103172e4c4c9908d76a1731a5474251cb87ce0f8c40552efa7264bba86dc2f70ff9375654487f10fde479c71f94271baa507272fce5f0fe944c617f8d08a8df49ac5248d8699d732c437a53eba81251cc9458e2f16c644b49f58ceb1bee51ba9f5cb63281251cc896928b1c5e4fac89890db23964fcaa18c5bd0b761bd27cec7f10fea522ca5e505f870a4a6a694cf7f22564f6c593940924c23e4263ecc7d22b64302927c713249d3d169ed8fcf28ad43d658e8f969df32dac5b6940916c61c2458952b38faa1bd2818c7ff206621ac81852d3a19237c496987fea2d345a4400516f8ff2020483952d98c2644f290bd49327da3ab2977cbf125dd3c2e9b6912aa80b51d4a0293eda7da2cba786cb610d6e2d8a76dcdaf1fc64f9a68ec2f7072a095468e4c9fa496327c9b75005a56e14243fd83db27bd38b63f787631c5938f671e9005141e3dfaa0bcbdd1706441c98987fb17e22dfc9ba92ef26422ffc60091e9282e412e91c9174a6d32d843fc8b6b170a441c920541d948e1fcc9de941d1faa297c8955367a6ce4da48254dd7a30e45327f6d3491fd945d694593f317253a6e3f6898724d24372870d4371bfa38ca8d9d12b1bfa3912916c309046a48b2a42d349238a3d8aa34c47728d152f63fa915b2979326e3ff839727394b963f881f925c935b63ff8e631ad93d367a687eea3bf4cbc93d543997ba2d8ca3a9409220651cc9898b8526ea4a2c9909438a64720041fc9322a97732c46ed4ccd8e3e1a4c37a52a3872e533294ed3d726fa4a727d3ca672931359e5899475280a3de459790a127a22c6ca138d669c6738cc8028a0f28ed50fe86b9427287e27e2875d0eb1f4d4bc6720932f21e249ec9785305a60a1ff27cdd0b71f3550165a59404a8cf2d2ca334ead96963ab287bcb4928cd4d469a890f6a28f4d4459a534fa69e43da725ca7f1c95507653f941c9bd337a452a51f59bd2295a874cde921d1439e8738a54a65f439c52b4e41a1ce43a292dd25b1c81391692d8e44a1af496c5294e3d9c7a435a872ce3d21c938ce71990d6a7a709549e94cfb99f61fd2660ccc10fe1347e68f88009a771fd43fe8d3b265d5306a6087f6a01f403c3ff4d018faa340294ad3e125293f667ec87f69ecb3d943fa4f299e521ffa76bc68f1dad4fa69f487f6a19f12ac8674d259a4a1ffa7a1c5dd1e85530ea618800a7334e643ff4d059a0a1faa987c7a9261d532ea6587fa9d2b48ec74a540d8316503298fc257263d4c5e98b87eaa7634ec4400547ba8f61fc27accf5910013cd68648f34a73f4e7c3ff53919a5a4e426ffc7f11bfe1ffc3ea949710021ff418383971be137fe3f88dff23ea525c4009147254625cc71e90e521ce1fd452e8ccd2976477c64d9484a28f062c3ff83f91926451a8fad2a312e638f487290e713f247d48d990e10fda2624912925b1d3645d4a4253898cb2195c80e50e1a54625cc71e90e521ce27e48fa8a5723661fbc50790e127124a8c4b98e3d21ca439c4fc91f523661fbc2ed8dff292e20049e68b131bae38f487290e713f247d452b8a471b0d375e8799485274a1ffc64d94610a5214ac40083f91bae1fe476d87fca7131fd452f927b290a4e247868fcf14fa299c5238a509baf18f43848dd71e1537fe95189731c7a52ec95189731c7a43948738a57151246cc6ff943d148e361a9feca891c7a439487394bb236637fca1e93fd1d354a8e25193cd16261c7c9514d4d9e6e502a927c63d249d3f6624f8fd89f5743248cf87fca92f1ffca4b8fab05ee1ff27d5cfab1516283c6f493cd162635343fd87ff292e43243d092170a9a1ee47394d4d9a9a37fca1e92d922de52ea7d5d4970ffe3eac18387fc9f57525c2aa8d090ffd525e9e694970fa23eaca5d92b31df2283c6f491b3279a2c4c389897327fa43d277ccb130fa23ae2959ca0f1bd24f34a4b87d11f5652ec52b91b325661fec58984b11df218f475887271d5e3d149488c930cb2195c34e8d29148e361ca42917503be417c7ce94309a531fbc2ed8d289df3283c6f494bb23662a2477c92f09f572c4c7198fab1afe2622a4bd3cd1626525c8b794baa92f2a2c5078de92366295c6ff943d148e361a959c7f10ffe4acc1cb87fca5674f3458992b30fee15543e88d5f292e52ec7198fab1312261c85c94dea92f4acc3fb87d115121ffc5078de9236637fca1e92d91d36525c70287f70fa20de425190b3206538164b993fd09623be29feca0f0fe21fb44c4922527f94e5e5448a0f1bd21fd452e8ccd292e37fca5d9396a5671ffc1bc8a0f1bd24f3458990331be245bca5d91b32566283c6f4916f2976295c5238d86a56743cca42943d151645bca5d83fd141e1fc478786470fda2624912917527fa4a344b9522f942e3f3ca1b4d5f941e37a471f91b3151237fca1e92d91abe3a6a8eaccc323a93e9e8788fa6a5e350f46ff4fa79f4e37fa9cbd1df28794b6652b927aa1eb45d474d9484a79b4f3487a92d913f64a3c8738a4714aa) (ReplayFast.packedGroup 6 0x2c4c1fc8a8913f6342c84a91e7131238cca13947916362cbc5b1928f265e3f2ca1e8e9f14ba51ec50793cd269e3b849e48fd5060e37341f883f50ff20b6c01f94110e3e30c45cf919b195e3bbc5b58f4302564b5452381751bae4ea48958df728713d0e38f8801233609642a483f907e20fd43fc82db1cca4c0c0408f4310023e145ee8a0f16c630c45cf8caf20fe3bbc6f78b6b1f062e149ba8df7220e4c848858f1724664a2c5c98b7716fd3736323926e9ddf15247778a89207250cca1d871516762cf472a85f71b9a4642869c4b11f814d9e5938a47274149b678c84b125221a3c7b64d299a5247ac9364ded8fda12c46f64fa78fea29747ea8fa6995b1fd41f4812f22b652ac67d8cc1229e32b49b3544f941e513ca2b8a7314ea4e44a0485a91da551c659389890fda50cca38926121a54a061138ca0a8870dcc1c89036a2a3061c8a8508586ee0f7c16f9084a5470124951545b9312283ca3b52cba0e24b2a69ac98915124ff486e8d351aed46068e1835523013f360fe8fcd28b6510a63ec31518f93abe73d8eaea97f176c6588d1b0c8e190c32284b1278a3db4819846706f23e1c3fd5019a15240642bc917d20214de63f69225131247cc8d94d359a6a4ef29cac54927293c2e78593daa72b17d467f4d0b8faa342a84ac989141e51da970cf3f1d0d343e337866d1ad25002987c7cd261d4e9e1c093a6a1c315242fa91529e27283c83b54b9a1ca285ca5c90dd1e2643826bec4a31eda45f432291da9e7336bc79c8105218149469288e4ea7db1c7438286f8a1ef43dc9f694669aef4d4498d8ee11aed34d6a0e8dfd24b534b62ed8d2d1a6a35f298dcb2729063eda8f8c31723e140e64b98e3d1efe509ca3c87eb0fea3f5452e87ed1312489463d948d2071511653390d7288a509a899cb1d165e44ca72bd48f1f2952de2eb94b6a72329d49c88a729923324464793be9a5734ac6968ed29b0334cc69a8ed29da3321c64493bea11b1ff4400900922d64d347814fb7a8ea523c74f54959cfa20043d085550fa21a4480a8eff215e1cd43238d90a43b02047324c7b98f62c72a5cd4b91c794c3e388930e9997332c3f5520f8f5a2cec90782672439483e7bc8c8d1fdb2cec884826908d216547f64f7da84e283c86e5445a14251129f8c03f05b6089c8a5885b27e139f67d787fc9a7b3c4c53352fb94ba44ac50790dca5b318f496c92fb0e6a364278cc4b71999367e8729437141e285a97dc5490f421f4497d50d992e61fac9128a5d21b14d769ae8d8f1ab15336a2f94cc9ec716942818f62a83b5164a0e5407a80e2daaa6fca5f29bd3c4e86b8dfd284d526685b91df1c96479c3f789f921ae526280dc7fb0f5a185480d4c7b98f64f6aa18c5510aa64f84a184e4ba84e392aa0dd1eb283543865338fcea58f370c0be8544a47b1fd46bd8f530b5541f6a199466a12342443f7524f89461f449274c939b26324c83e523f948e361aa1cd3db28714ee63fd83db076e4ee4729511596ee2e0c8838bdd22162fc49908f1717ee44543fe8b77282e48fc5b58c05286648f49634efb96364e829eecf7927b93fce7e790d714cd392e52f8a6718f6392a6b9cd731fe5530e11383db276d3e163fc82db01023d22702d4831c0948c65c582d117193f3e9de8fcf2839343652f8d0d0fe94e8658993a09d3f2c6c74f540594be1fd458993c91ace50148f5941d16354e86664926523d644aa664cb13165e4994a198cc922554a6e6f78f3f0ffe4a6c9d087d5246243244358f85298548c69d087d525361ffc6f78f3f24621ffc9d083f90faa128c38f8efb0776466c323864321c237bc78992dd1b3d43863f7926f0ff93bee3ff93a10faa128c38f8e5116c62c4c50790e91df642dc50b90e123ea43c41fc8a891c7653746188b9f07ea0fc46068b771bde3cfc78c87ff27421f54251871f07f247dc69e8def1e7e14a479b8ceb27c24b743fa8e870ff93c663f789fb23ce4a9ca3b9427164e3f2ca1e934f27923b8478c864706c61be473e8f7d241e05d46fb91011bae2f7498993a928ea2e0c5cb93211e2e48cc9458b9316fe2daca198b2f1baa2c6a78cd26f0ff948c640087a1202a1cd439987fd250e0e5c859923120663c643f792152012142434c94949f0b3c6440051bf97162e346a782d1059246fa9d4c7f9167648f49df826527524eda6ebc7f9044e0f6c83693b71bad4f563fc822720da4f5465293b71f09537ea1394dea263330c6d94d419f2e501aa4ac7ef22fa52529d0d29b0ffe37bc79f93a11f5e1ff29d0c8010fa21e849698f19274135ce29d8d729a8b35146a09020a5374a6c6f78f3f22621ff277dc98909a6261a898c7fb0faa128c3ff91310e3e39443fc822706f23bec74383970fea3f0481992dd0d2a1a44347864710021be41fc83db27ae483c7898347276e3eda94dc7fb0ffe0de494d87fc9d3f451ca024d0d948e468c68654c58ffe4cc4937549994be299c3fa94991c963f3c63dca4722553436a0e8fcf2779455e0c0903c9c5b38b43f74e47962626243f689f90fde50cca388b3b167a498472382a10ce64db28cbcb13131238cc3f6940528ea2c6c93090d728f13ebe3ff83071f5d4d7e12c915a9c5b14247164d85872e4e8a76dd2711cc945663fd822722b23b6a9c5c5f528bd41b63fc822707b641b28c1d18929c53d263fc822707b6))) (q (q (ReplayFast.packedGroup 6 0x4b14a3d83831a16340c1fc854923ee0c1c6e6871f228a0e5c2ed8509298237bc7c18f270cfa3cc47c390a90d4e15d42bb86d49a071ff49a28e0e9e4f00fc3fc82db279e394c04093191e4e09ec68190689c1f1ff418392c5228a489458993cd173e1fbc4fc928f1c1e1fd452e8fd50a923d347eb919d16c63ebc65894dd07f24e546188a8925ae4b6c4c4932f24d650f49a78ee11fea14a479b8c0d25fe36e47d28b7727d225cc86b947916363a7ca0b8b6b28663e5c9ed8a471c8936e63fc87fd242236bc6dc8b6316264f341fc8a89251e1fd496d932f24d650f49a78ee1131253746188cb11fae3f5452e9225173e1c7c9f092cf12e6435ca3c8b1b1d3e455ca198f9727b6291c7224ff5872e0c1c3f78255242a4e541fc919d0ff248442a485db228a53049448fa51fea36ba7a6ce0f0fea1fbc3fe83971e9a0fe495a8dbd28b64c548be8e312981516e12c8b13279a0fe454489f9251e1fd43f79395131238cc997926b287a4d3ca6e8c311962516c5938a5d173e2d8c7708a4716ee2944a3c8b1b26364e845b59031181a0de4a0b52b5964e2c4c7a683f91512383c4fc928f0fea1fbc9ca89891c664cbc935943d27924f349a78a0f29ba30c4658871f14ba4b149128b9f256a19f498a8feb12e6435ca3c8b1b242e2cbc7239467256614a48be8d75181a188ca019368a5671fbc1fc8e3129814ad65938b131e9a0fe45448e0f13f24a3c3fa87ef272a2624719932f24d650f49e493cd269e283c65894dd1862516c7ea8a5d258a48945cf8b631dc24ad46dd8c0d2566128c4b990d7232e51e458d936716d62e149ba91071cb651cc5238d28a56730347a68cb11c1e1fd42a487ef07f24b5c79b8b13279a2a244fc928f272a2624719932f24d650f49a78b631dc22c9c9e494dd1862516c38f8a5d0ffa0c1c9629225072e2e7c9598fc127c20de496e897321ae465ca3c8b1b26ce2dac5bb9416a56b2c4c9e68f4d07f22a2470789f9251e1fd43f79395131238cc997926b287a4d3c5b18ee1164e4f24658854925ae516c38f8a5d258a45149128b9f1b5e36e495a852927c23cdc60692cf12e6435c8cb947928fe2c6c9b352b5a58a45146d78b13279a3d341fc8a891c1e27e494787f50fde4e544c48e33265e49aca1e934f16c63b8459393c91962516c52e9225173e4ad44b990d7232e51e458d9367181a51fa8abcb6b16ee505a90ad21520653fd62a487ef0bb640446f78ff4a8071aa47034d29964e2c4c6944f4d9f5e1ff27fac7ef233a1fe416d805704aa14242ed8ff51e9a500ca588f7b1cba0a648ab4e318cfa1eb438f85f70be215243f785090bb638c47c090a91a5a1d843ae85970aea15dc7a88e2b1cd63dbc8de8dc9234a352c6a38f56a8ff53746188cb1228a1fe45b182db1ca602045b58f4916ee505a718cd490e3e19f48548e3128fe15d42bb91bc9c1f1ff49628eab0ffa0e5c18383e9025e3c0c7de92c503fa3a043f785090bb645147d783f507e253741fc8e0f0a924924a638f051a22331c1dd83a922b636f4676901925fa4edc3fc82b12759331e04585491f7a07f43fe83e9025e1fbc28485db294653842cc8cc71f1a3dcc7b487f91eaa0b646fc90730556394c18f8e15250a389411c4e0f8ffa0c1c1cb8fbd07d204bc7818faf03fa1fbc28485db228a383c91d83bb0752456c7828cbd198641c485493ac9e0b4ae4a638db29c1f1ff41cb830703fa33ea712ce251c1d4b163fe83970fda12c496282551e0a4b1495387fd060e4b143f684b10e460e5c3f785db233a52343fc87f52422337475e91650a5214ac6588f371e3650c48b14ebd8fea1fbc2ed87fd060e12c41cb8faf19620fe475e940d1bde33ea782c80120f215543d087d10d221fd46848f05239a04bc73191e3211a1fbc8bf8f2519ae527278dc7f51e36330402a915aa58b1fb425887fd072e4b143f684b10e461ff41cb8307207200fc1c18dcd1a16466c6578d1b0dea39ec3fc90010fda12c439187fd060e40e46e683831a161bd43478d1b16c61fe46578e7b21da30c4666919b007e479c5938987216e0e5c58993cd173e04bc1f49323148e2a24873927322fa283c606934524de27eca088e3f07ea0fc4679825b28ee29446c3915b283a50f48948e8516364c6c9a793c907aa485c5978e5528662dac5c29375222940063fa8ded200252348708dd9088a130471b903f19963cdca4a914d1fb64a946dd83f507e2461c90e9068a58b200483c85550f421f4434890ed21661fd46848eff239a373409792c50fde42348bf92491e4a3384a4ecdb328be0734a4e52739e0612c43fe8deb1bde17d4660900d247649cc0428cbf23ee418a81cc7ef291a1fd43f787fd060e1fb41cb90390ff23ebc1fc94bea0731ff41cb8307025e0fa47818fbd0fde52343f684b10e460b6c81c85290a563d9479b8faf256650c465894bf27c245fc8c98cc124923c9474583a907763384898906ea0731fbc2ed87ed09621ff41cb8faf19620fe475e940d207152363f693951cf940e66f78e929ddf2d8c40083f9151227ec94789891c664cbc3f783831a1642548f394271f9650f458994791d3e2974a3d8a0f279a4d3c7708fd5244a1fe45938c31173e30347778d9309464f3c4b99039148e4efca468f9516d651cc5c293751c3e441c8628b7727d53bbe3f78397070620049d18c0d164e) (ReplayFast.packedGroup 6 0x416c7bd80eb01d24c141498221295e0a1aa4fc7ff060e0954a4f4d49a6e24b143f785db0a12348c31e8f191a92350e40085551d693526962946d0ff218f49b887ff0fde176c2848d230ffa0c1c6a48d431e1e4c8c9364d43a58a1fbc2ed85090ec61c7c31e87ff0ffa0c1c1cb8d491d02189c6a2812f07d23c0c7de93711e32348c3f681fd1a8614a4966917d24923c1495c8f371e7e36f46e0808b280235d43318e8d1f3a192c29e8d6b2851350e6a487fd0ffe1fb496281fd0fde176c28487630e3e18f418383971d02189c80e864f1a86198a6a4d371258a18f478c87ef0fea15246a484b123164a426a4c7ef258a4dc438f85db0a12348c3b18d490a523cdc6ba8d9b258a1fbc2ed85090ec61c7c31e93711e3235248be86231a8a1ffca3687f5291a348c2948f371fca16dc6ba85490ffa0e5c3fc852d2596448c6d68dab0f7a466477b8e8d1b6a385c6e2844b089a397488d911d0a8a386c0c094811f8e36cc2cc8e991d22429c1698efca24718f438f864d2245366e32c9306a31717d4347918aa247198c3328e172246366a6a2c66d1a8a198a6a4d2c50fde18f438f85db0a12348c9c48f311e6e36ec3f787ff0fea52349628c0d26e251b49548973141e4b6461889f9251e38f4997926b1c8243c4912898921ae3e9c87985db0ec614246a490d9299a0fe4a6085f7270a4c3c2a494b71ae645143fc82db1bde374c80e804119261ff4183839717e2394c9658d771cca36bc8e99363244e39746d98e9120b5366e6cd90a49aef1fe45b18b9f01023e149688bdd28262ddc6bb51d380821fbc2ed93850fea15243ff87fd072e51b43fc863d0e3e0b6c9c4864f1e62198c8e986cb0d92189c3108d9b214a457c8d2876b1b5e427488d80811bbe4b1c82d937f1cb953367d787fc9c1f1ff4a458e0ea3431fbc21e91a09c1f3f9c85d914ea6e31ff43e888010faa3eba699d1eb26da34cc74652c5a58a1ffa87fc7f5025e43fa8a7c7fd229e4dc46d752cb824a05f496a52c58ffa0e5c96292cb1c1e4a9ca6652cb900241e42aa87a10fa21a443fa8d09202a42bc09792ab03fa48a439a8e13211a42cc93787ef0bb6142478287f5197a330c96554cd8ffa383c18392c5228a0e5ca668f4d1a06383c3fe83071b9a1c7c96293cd0bba16c4a5d8f26a79b152468183f929ba1ff470783831a160c1c6e68f190e3e4b149e684a3287651449678e51195e4a6c34784c51afa3bbc2bc8de2a79b1ff470792c5141e0e5c183924d04b230347a685491faa340c1fc8a8929ba30c46e6871f164e0e0c685803f23ce45149128b13279a2e7c4b990e51b3e4cbc793867d1fa2346c9758f31131247cc73d8f7d1f9650f49a793c9241e2c9c5898d0307f22a244b990e51c1e479c6cf932f258a48943fe83831a160c1c6e68d1b13123df47e5943d27924f349a7871f0cfa3cc473d8a0f23e64bac7e8947b1e9a3f54a6e8c311e322e7c89293bf148e524ca2c93bd16362cbca19946722063be433e854922fa3e1c31186a71c0d3be64fd94911df22e14920520f9b5e04ac96a8a47241e5164a4993bd16362cbca19946722063ce47c38e8b1c4d3ce64fd94911df22e1492054cd8fea04bc1f48f03299a096493754cd8fea07f41f4812f072e52f48ad808b011a533479c92f69e4f1ff4a3d8397060e493460694dd07e20fd41c18d0b007e45143fc82db1e4e2d8c58993cd07f22a244b990e523ce367c99787f9148e361ca1e934f1dc2294416d87fd28f6283c2a48fd529ba30c41838dcd0e3e2c9c1c18d0b244a0e5c5cf92d70a524e5479b898923e64baca2c93cf277a4efc58d931b165e50cc5b58b8526ea441c72d947328124f6c97d812f07d23c0c7f74f279e4e04ac96a8175230e36cc72e947d010a4d2c83190e1028a4a1477751878ff23c0c1109187074e0ebc97e4f278ff20b6c12c8383007e39949818f2701024d1a7a6c7fd1c1e3d34523812b1b760e5c183924d181a2c9c5898d0307f22a241c18d0b0a923f0c4c490b723ce47dc4b98d9f265e4b149128f7d1f9650f49e493cd269e3f54a6e8c311b9a1c7c01f8b9f141e4b5486e817528b24ef458d9217165e41d44fd949128e2519c640934927f22f749b0867d1bb6483c7988d01198a3be49775361a9ba1ff418383970ff23bbc9b083e903fa02148064c818ffa0e5c1838e0f007e0e0c6858d0307f23d34962812b25aa41d46408dbb249a1524a5b8dcd0e3e374c80884b91c2637bc2fb8f370c463b6c7988f3f1b32198c6cb8fed0f5a44ec3858e6d1c563d443da90890e7a42a27f6c54907f240446f787fd0706342c64991f71f86537418383970ff23bbc9e783e9201941d63fe812b1b7615248fb871f0bb64b5ca6081490296324c79b8def20ea34041d88cc520193d3670787fd072e0c1c9268259258a4c0c8a28daf0706342c68183f90a9247dc7e194dd07e2373438f803f1e9a50447f68def03fa40447779349258619f40bb81611e8d3fb65938b13141e1ff470783831a16340c1fc854923ee25cc7e18989258a489454491e7228a0e5c183924d04b236bc9818f4d13f641dc58d8b2f279a42dc6cf932f1efa3f2ca1e934f2792485ca3d8c0d29ba30c46e6871f007e2e7c7c18df71e4e19f47988e7b224a3fb452394332922519c77c9103170a49027a3cf311cf63d1c8e380eb23963c0a7a6c7fd1c1e)) (q (ReplayFast.packedGroup 6 0x3a249eb8f770b2a36fc1a591ad1d1a36d432d90870caa194c80e8df329894be61cb87fb05fe0f6c8158f2125f20fe497190109e931fe416d8f489e23176c2bf85790b023b5c84b84ff1c253e6e7198dfd1f3538363fd82b31c1a3c426f9c7fb0ff20f6c16d822720da530c136826b04de37cc94e92b701ce01246b4903d0302407a6aac7f90db2355470091d51d0e370a70ece1d29c93a1e3fc808505a63b2a706cdbf087a3cf47974dc39e7e198c7388dc31b660b347065375a2264dd26f5d0e31bd5506678b94189aa346e46a853e5a7ca3f7a88acb2721fa523c9a74d8397162e346fb82d10592360a8ffc62323fd43be8828b7f262643bc6a8d10f2642438c9f18ec3180a44426ecd3132642443c9f19375a1c630146f5ce4322233d6c7ef4e2f9c5e4442757ce2f17f13c5e78b9110a94f2e145cc510597064412877cb831731390672090eea1d343a487750f19c8243c2a05d0e921e1438e61790e29dd730bc7754fdf985e3f7aa64cc3121c54fb66188eeaa9cb30c47ef4fff9d163ffa9bbd37729c948f691e87f2a7ff4d349ff530da61a1fba78ccf190fe1530ea6187f89ec73d8c3f94d0d9a1a1fca6c2cd850ffd42161f99084a74f0fc49d35011a0221fda916d22d0ff9495e92b87fe9a3b34743ff525ba1ae496a867c55b219d3816702931aa1af38f486b54a5a94a411aa72d33b1c461caca725337a66e3ed27f9c98913f238cc3f7897326b63fca7cccf99288147563f680e7009238028c2c21f22b550de024933b1e793e6e7cd9436a71737bc9c54cbd997a46148ea51c39dc2440a9eec3590eb248e49ee4f0f9a5650ca78cc12b25a94b163948662a94b4d34a528ef4a0f707f483d519d90021ee499a4d499a9246749628f190fda3c3c9538800a30346041a791c2a33b1ffc78c919d258a4fb46a492a912e61fb4a6487f909623f245938987216e479c5078a17286e4cbc5b1940b0d261a543478f0f186220043918b9f0ffa04bc1cb83e9060e4dec7819323148e189c54494a71b0e2944875941d287a43f498d8ee11d5e37bc0f781ff1bd645f460689fb26ea18f46e18dd90cc635447385375a386524458e9441165e2dac5c293751f5e493412d83f119e6456c74291149d5f1fb478788010ffa0c1c1f48397025e53243fc84b11d5e4aa439192e11d0e40346f68085197e3f9464b92749e331ffc9628f1928da1fe26c9c4b11b264ddaa53cf7f23e627ec8be917b294d3c666a491e7141e4b148ce93ed0ffa3aac954897321ca285ca1b946d16c618f478c871f28f60e5c09792b91bee432c79f948b17e207f49128b9f181a3d749628d4927da1ff4755863d0e3e467495490cb1e7e07f49248179072e04bc95c947b291641e42a490bb07d20c1c74092291e0640343138e5d22f2370404286630d1e3ddc7388d0f0a0e419c2be850f1c2632bc8a98e7b20c605340a393a3250a33cc6d74f5d9fca12c47ae84b9131247cc6a19499284e0fa41838e8119f63c0c313915b148e3f348bc866319e21a443368b77273e30c4a098bdd1a693f9631e871f0ffa0e5c0978e091fca32bc40086951cf60fa41838e81195a40346768085198641a29f6cd490fea41e495387f50a9241e48ce92c50e3e18f478c93ed268a1ffa9f6c7ed1bda12c4a0593ed1e7e39f434787fd261e377c6b08ef31f86071c6fd530f8fea1fb42fa8481096215249878d271db21ef436486c70b26356c7b091bb0c3233529a2d2c528da2d8c5938fc9233a1fd483c934507f24e5c87e8ee1255225cc8728d4923ce283c50b9437265e49ac544943d0ffa51ec43592d918623f5452e8b9f181a348c60692c528da2d8c5938fc9233a1fd483c934507f24e5c87e8ee1255225cc8728d4923ce283c50b9437265e49ac544943d0ffa489496c8c311faa29745cf9395131247cc7be9479263631eca208b6b170a4dd48838e5b28f60e5c435924d04d635a4a2e4d2393f63dfca139479263631eca208b6b170a4dd48838e5b0ffa0e5c926826b1ad237dc5c98b7716fd4dc67298f84a68b1ff46a487f5268a41e28cecd490fa220043ea93450ff935266a492c5233a200483c8f0f0fea1ff475587eca33b1fbc3ff8d49233a1fe49b892c50bb6142469187fd060e416470787ed291a35347b28529293541663f79371258a176c2848d2320b214a479b87630e3e35d498392c50fde176c2848d2320b214a479b93710e3e35d438287ff22ca0fe43fa8549192641fc70986231b264fa46a4948d00ae1ff41cd8763261e4b2c76481f126160e6c3fe92cb07e20fd42948057060e46743fc854120ae451412a812b1b6209e4818530b87361ff4965919d0ff214a479b82db07e20fd402b8307228a0954818827304f236c4703812b20ae060429e8f1126160f541f190731e065122983c659260d526e2a8949a9d931fd43f78ec91bf646842a1853d1bbe3c8ca4090930f7a46ea649d371258a1fbc2ed85091a4641642948f370b6e1c7c7f251658ffe35243fe830722c941669b892c50ffe35243f787f5291a176c3b18509203a010482c8549192651849c28e2d00ae1ff48ce87f90736527c1fa83f107f253046e98def296249c4908549f9a92527c3fe4db19ca618f478c871f1e6e36c484c8d751b7a36bc040905b1cba4c141d39364a0b3015c1309058a4231ff418382db04aa48446d7808125a2) (ReplayFast.packedGroup 6 0x4bc1cb87ed0ff20b6c1d683b507863ef499b822718f94cde3fe8397025e3c0c78250bba1762a2466885550fa2176c8bd8e290fda48944c4924f12e63e6c3fc82db1a921fec3ff90db1b9e42dc5b187fd17e204bc5cf8eb90e0a303499b934d0f6e1ee43d992291e3a297c8ef943d16ee3e6466153378ff233443ff917b21761ff42aa87d10bb638a434882db20124b3499b80851ce94cde2aa87d10d2240246a487fb0ff245c43fe83970fda1c7c31e92eb05b6436c79e8ef52452189c1f283eb1aaa03ac074933699873cf40428cc31d953e666a487fb1d8e2c9c7e4897327fa43f47708a890fda48944c48bdf20f627e47f9931b21de2dac5078f98a59b0e5c3f68049259942ee668917b0fda1fe46a487fb0ffe436ca6e83db21761ff4904818f201d45ee3f68cd1249e1c7c34887d10c7a4bac3fc82db1a921fec3ff90db0fea4ccc8bd87fd1f8a070c6828379044e3a227e2c7fd072e37c28bdc7f519a21f448bd8d490ff63f544c490b70fda489492789731f364cbc9358a5d1f922c9c5b18bdf15124ff4a1e8a0f21fa30348f98ee1287e51e498d8b9f0ffa2fc47638b7721de2daca208b1d27b6291c8d94e8999ea3a229cad1111d8545ee66887ff0ffa0e5ca6e8d490ff6436c6f84cd19a921fec3fc87ff19a245ec1bc9281272a200417f83db1f8a089c16d84b10bb64f1c3ea83f919d61a54349868f27aa3e14a61906d22fa09641b18daf253a3e7c0948f2499d71f543fc87fb05fe0f6c7e283790e4612c47f08ceb257a4f549768645278a0eec1d78e5319fe04a49c553c790021fe43fd82ff06f21c8c25893c71d8a466c68587fc9e4b37bc792539590021fd49ca8faf0ff945ee6688d490ff61fe440083db0ffe0bfc8bd863d200e428c34a84b10e4633ac9ce50a39002428c94c83f924d9401e40087f5272a3ebc3fe4cd98fda07f40c7915b260601447114f1395123c4a759c1231d66338466c4f7da16e4cbc7be8fca9bfb37f48034ea780763a9c9494c7d8ff20214a519072a30b53947614cd18fda20046a487fb0ffe0bfc3fc83db0ffa0e5c66881fd025e0fa47de92b929163cf416d8085230a0aac729915b18fa528c18e907299a335243fd88010ffe0bfc97f8cd0a30b1fe440083db1d0a46149db51bfa37e36fc6c14d13a9ca390a909c25f242533463fa8fd514ba33445078c0d0a5614a479b87ff0ffa0e5c6a487fb1d8e2fc44c490b70fda489440082ff173e1fe41ed8b6317be2c9c38f82db1a260ab41558b7722b2344c38f8cd10a5614a479b87ff1a921fec3f688010bb61fe431e8f31273a33ac709900506f2089c8a2864d0ca2195c31193b90cc636946a28e17206244842265031a1921cda8accb1322b237fc1bc8df113f240c468583f91c66191c9678a4715124cbc4b98a5124b64de46c38d29287a51e487c93db225a4c6c7709133220a2dac9898b7f221e529c88694c926422f8c9578ec323f647f470e4d138ff20b6c3fe87ed100235243fd8d130e3e1fe4668852b0a523cdc16d87f50ffa35243fd87ed100218f49ce8ceb1c2636f431194c30ffe20041f883f50ff20b6c1cb8d490ff60bfc1ed83791f8a45148368f8527ae34846d78343068a01246738ebf1c0d344ea618d1299a31fb440087ff0ff233447078d490ff61ff43ff839710020bfc6688fbd025e0fa478187f926462a243f690bb1d8e2fc44c490b7244a2e7c1ed8b6317be1c7ca6d869505560b6c5bb923f0ffe20043f687f929b61a5438f8d490bb618f49ef8f30a47f45646ff837913f2342c5238e3321ce361ca1e91151dc230347e084a312e64d6c92d8fcf26364414989910f29923b0ca728f5b180a4f8c99091b91dba3c12a6dc8010fda1fe466890bb0ffa35243fd87ff05fe0f6c742818f29b620046a487fb131242dc66887fd148e439c3f692250ffe1fe417f93231d0a48ec1ed929923ee25cc7cd923f274a176c8519289072e3a041f4812f03fa2ddc86f84b723521c7c3138b9f16c618f46068ee51b82388c9bb8f3f00a236a46cc915b214a087c3b592fd2232330c70c8f109dcb4ff488a8ee113121fb49128f9b14a235243fd87fd072e200417f8fbd069204bc1f48f031cba2a240fe8ec717e22f7ca5991f920f601244fc8ee5212a06740cb941d14be29cc98d8e45220a4f6c9898b1d221e5104a648b6b1d862dfca7294a72355536e16d8379044e3994a6d4cd18ff233440428c8d190e1ffc400908f0d2a1fd43fe83970fda35243fd82ff07b61c7c16d8379044e45149eb8df120e6394c90683af02564e1c77e545586f6342c8bc53df8ff60f6c80293df228a51549c44cd18ffe20043fc908f0ffa0e5c3f68d490ff60bfc1ed82db19a2352440087ff0fda1ff431e908f0d2a1c7c79887f90fea15242ed92f9200a4e22668c379044e4f7c8a28e891ca600ec668929319564b529cec7fd1f5e2002847c8011a921fec3fc908f010a3d22847cd490ff61fe440087ff0fda1ff41ed8d1327a6423a689c7ff072e20046a487fb05fe1fe41ed82db06f2089c9ef906d1f0a536c74493d71cca00ec6898343273a334494983f507e20a8c65592e8a11f35243fc87fb044e1fe416d87ed0ffa1fd44008d490ff61fe41ed908f1d1602042ed87ff05fe4bf42a48fd31c1a176c2a48fd30c7a1c7c4008d490ff61ffc17f87f907b640141bc9145212e)))) (q (q (q (ReplayFast.packedGroup 6 0x342a8cec8010fa24672860ccbd1e7952f687f915b297a36bc75b90c10d4a1a9c7dc4cd190021ecc99a541997be1fec3fe8bf11d8e50628a5cd490ff61ff48a582f70ffd452e8a5872309621ff466887ef1a921fec82786910ffe0e5c1bd8fc0a09f20048a5872309621ff466887ef0ff235243fd904f007205d43ff839706f6410468592c321c21fd40978fc10d2a3a1491d91631f51413e66887ef1a921fe43fe88010ff60f6c8a5872309621ffc1cb837b209e02147e086951e91452e3fe8d490ff6452c17b87fea297452c2aa869119a21fb46a487fb0ffa1fbc3fc871f05b64e9c3ff839706f63c847fe8f2d190e322c01c817501ce0124986903b25864afc0849275206602047324f2d8fda1f44348871f072e33443f78d490ff60dec7fe87f905b6155479684a31f813cb679087fb06f60e5c79693191eaa4ccc9ac908c9ffb4d2c7e053a7a2961ff466887ef1a921fec3ff837b1a49452e3f687fd19a21fbc3fc8d490ff620041ed914b073a1ffc1bd93a71ffa4fc46438d69007205d4a56829d053e504472991cb24263b9c7ac93031fd20fd465a91a7224e41229f8c7f90ffa35243fd8cd10fde1fb4400914b0ffe0dec1ed904f010a4fc4685839d1e564a346ae92bb274e3c8438f91790d2a484c76587fd0fda0dec685839d1e561c7c8bc869524261a3c9d382d71cf632bc9a58e131b763fa47bd8089236e07c41008f07234e0a2c147904907623782765d3191d963ca498182cf058e0fd49ab8f18a29735243fd87f910020f6c66887ef0ffe0dec8a588010ffa33443f787ff1a921fec1bd8d0b0ff23c841cb871f164e35744fd89891c661fb49128ec717e2479c5b18bdf1f9218f4606903320562e7c95483f912e64d6c54490d727fa3df4a1e90fd1dc231ec09783e920f633cca59945519b242e28a5d14b2502089c12c93e726e236ba63dc7f514ba51e47ea8c7b263651045b58ff699a31ff46a487fb19a20bdc3ff4cd199a242ec3ff91f31a924ebc3fd51f38ffa0e5c39184b10d223f0285dd0bb0ff20b6c6a487fb044e1ff43f691f303f21ffc89a8ea7025e0e5c668855521b60de434887d120a23d5499992ab1f66073481b505199a247cc85d87fd0ffe0e5c6a487fb0aaa436c1bc871f0ff2089c2ed82db0fda07e489a8ea720a2499c348905326fa0d1c72e8fc1206e128c0e18d36a26b1fb46a487fb0ffa1fe41138cd10ffe436c1bc86910fa21fd49999053068e4df472e91f3072e499c16d871f1f8240dc25181c3226a33d47c551f38ffa35243fd87f92176089c16d87ed19a2155434887d10bb61ffc86d839723e638a409792b904aa50d486a8ca51b264f4ca2594b2a5731ff48f9812f19a215543e885db1c521ffc1cb8d490ff60de486d87ed0d221fe438f8fc1206e3494819934b04b24ae47aa83df2556423491483491cba38547c9840322ee345ca1b52b9a696128c0978cd10aaa1f442ed8e29072e35243fd837921b61fe411382db0fda1fec829834726fa39743fc92b924923c14828933b226a41cc68b8d1519d24802a1bd4371dc547ce6a487fb0ffa1ffc86d8379072e47cc12a9032a3e71fb46a487fb0ffa42ec66887ff21b60de434887d1141e29741cb8a891d8e2fc4a4b8b13131242dc9128b6317be1c7c6068fc11a4a128c5cf89731f3647cc997943f24d63e9ca3c934f1d3e2c6c770936716d62ddc87750bb9a921fec3ff90bb0736436c89c50bb8ffe42ec66885550fa2176c8bd8e290e3e1fb4348863d25d6493c3fc82db1a921fec3fe9443190e32346478dc1010a039489a8e2326324c5c0e18f3f1c12010482f85c5203a35bc27f8e711b22188c3315443a88645ec3fe812f0ffe0e5c6a487fb0ff242ec8428cd10aaa1f442ed8e290e3e1fb4348863d25d6493c16d90db0dea1714a5183f7038647743fe83970ff63cf477a92290c4e4d341f291711d660dcc94f905d210601041578f2ea9471ffc6a487fb21b61ff41cb8df0a88745ec3fe812f0ffe35243fd87f92176421466885550fa2176c714871f0fda1a4431e92eb249e0b6c86d9443010a039489a8ecb0382077416394a307d64aac8d38fb4a88718f466887d10d221c7c6a487fb0aaa1ffc86d87f905b6493c3f692eb22f6176c71490bb0dea1ff4097839728860fdc0e191dd0ffa0e5c3f687f90ff63cf477a92290c4e4d341f291711aaa03ac07492071d65510e3ff90bb0c7a33443e886910e3e35243fd855521b61fe416d87ed25d645ec2ed8e290ffa04bc1cb908525721ff41cb863d0fda1fe479e8ef52452189c9a683e507d645c4a21929f1aa947768ee804919464172759ceb3278142ee85d8b63164e3f24668924f12e61f449fe90fd1dc22a242aa85db22f638a44c490b70fda48947cd932f0e3e1a4431e92eb0ff20b6c6a487fb0ffe436c5ef87fd17e23b1c5bb9337173e30346e78c87191a323c76e8e232632440479f89f92626435c8878fcb21c650f47618fdf1eb630149f1932123724c6c9c68f129b9f33443f687ff22f635243fd85db0aaa436c3e88e2921764cdc3fe8c0d1d721c145cf8b7717e22a249128989249e25cc7cd8dcf216e2d8c966934d0f6e1ee43d992291e3a297c8ef8f3d287a3e62966ccd10ffe45ec6a487fb0bb6155486d87d11c5242ec99b87fd0d2240249668f3d1f694e369c68d329f6b0de47da53378ffa) (ReplayFast.packedGroup 6 0x43bc98091e929be359c58d91750fe6291c6644e618fde49bc73087f2999333245b552df8312490a9d7c8010ff61fac85686450c861fb49d787f29a3f347c40053af90024dcc7678eb49e1f3c3c3fe88010fd642b43ff8647275e0bdc81983970fe13c3e40087f50f721a443f587fb272a157c2b090a1a7c242b2877cb27279243bc85094de9f1317a44008eb508ca3e229fac8010f7215349ca53dd97fe30048f493dc9f373e6c3f84ebb97fe300498083591d75521e9f094869d771d6490c8e56a223444474f5217964e485aa19c7ff072e0bdc6f84dc18fd649643869354a0271f5495451af8e263ae29e8d3d12779344e40087a1228239ca734d2af222639a47add4c91eb6344c3ea9184a367283c3f887eb0fda49a48d94e69980a301c73491ae9e133a7c9018b6b1e114e5640093952025445e40086910f724cf488b90d09a9f353c8dc539396c62ddc87b8bff180247a49c992391b8250ca68fc7b91a3e3aec9cac8af201145d65bf92031c924c4c99093e3222645d49ca4eafa1ae299aa19ced327e650cc5b591b916fe4c846ee8eae990f479c3f7527d87d207f4097839728be49f47818c8727e94a8e72493209e1346e45bf93211bba3b7c957911329923b0ca728f5b180a45d4a53ce6917b935c68978d709c933924a53520396ee44128cac7ed0e464652754cea924063c228d9c971130e3a6c8d94e678fd6125c2f18e66990f321c95151ff8e521a5c8ff502ba0561ffa97fc7ff05ee4bfa726c6910f7239329ccd33d273143de87b8f0f25bd4cf699e92f4a7cb439c87850f7a1ee37668828dd927ca473c8dc4e9b92e23a6c3f554d18faa53427dbcb27287a4f247db9475277a4e447bc5133a2662daa708cdbf1c214986593913328664984a485375a7c246c2757cedf1d5e4abc5ee8e6926e93abe5f18eaf262245d46f551119d622c4a717d3211bba3b7c9578e2f22263b1c8718bdd1d0645d48884e57964e395c7c8531197e2444a734cec70ff94b7e8828b6327ca37645b591b928663b446a753e596ee44145bf94a71bb138be9908ddd1c5e4abc8718c0522223a0a857c8010d3a42ba9d9c8010d224eca868c8010d221ee499f4d5190021ee46a851f9a3ea49ea6a8c6812011485ea419216a3d73f7c74150a196ee42848f58f7927e63542877cb2716ee43ba785d2191e153b765c58b8d1dba0b3437491f921a14eae3fb818727553546a3a8d50a1df2c6c98d8b2f220a43bc9898b6b221e50cc8718ed11a563b0c6a793e4a19b433496f4fbfa44243b26a8d1011aa14e568719394a4074d3490150d1a432434264ec7ff06ea3272701c4ab1c0537f66fe8e3ca4a306d4928522f94be477c9178fbea043452c3fb902107f21ffa9fdd3fb1cd140867d787fca35f2f748f04d13a7da344a7fccff9235e4082666c4ab19993b3636f8ecca7eb1ff409783e91f7a3c0c9fa5217a926485c7e493109a93352482a4efb96263bea6a4c2c50596202a685cb8b171a0b2416891c8a047164c811517597e21ff46028c0717fe30048f48bf306b645d28a5d14b1a161ffc33e8d490ff6434c4008e7f0fa243243fe83791fc20e5c81950d39a921fec3ff837905fe452c68587230cfa1ff41cb90d29a171fb43ff914b1a921fec3fe839705ee0de468581fd025e46747b388010fa215543d191611ffa4aac9148dcd1a92452c3ff87ed0ffa51b43fd82f71ada342c8ce8f6710021f448b0839706f215547fe87a3255604bc33e93352452326c5bb8989216e48944b98f9b23be1edc6688a5f03fa2c9c8a28dff16262e7c7638bf1181a3f445ef90330c8e0964a268e9d0e1e1c2c78e8a471e26475c0e18cf51f653c4e544943d222a4f2478989f920f600fc8604f1392e626249ad8b1315123c4c9d04dcd8fde41ec01f8dcd1e7a3a743878cbca7432c6c90b93a1220243dc6a8d3131aa1326e3fd82f7072e37c27b3d19d1a161ff43f687ff1a921fec87f8f671a921fec3fe914b0fda467487f867d0ffe1c7c17b83791936342c1cb8e810c4e0fa409781fd0bb652f491d8551295649f47d98d751d6e36fc35286a70dbe1b8c7b18db4a97b452c33e87ff0e3e1ff46a487fb05ee0de43f6919d1a160e5c7408627228a36143238259297a3cc27b3c7ef1ece39949cf4c9b872e1f548198c9b1cc946766858d490ff61ffc8a583790ffa0bdc1cb871f0fda19f48ce8fbd1d02189c6928feb1ffa3bf4892914b1a921fec1a3919d07d2152409787ff0fda45141bc83970cfa176c6c2864704b23cc48ad86a50d4e3c14045909b29c144963f78f67273e41ec6e68e651e7a3cc43879124a137166484d4d258faa3eba685c7ff1a921fec3fe82f7229651b46b68b2706f237fc5898b9f181a262485b8fd117be1fd452e919d1a161ffc3fe8d490ff6452c1bc87f5233a34944c490b70fda48948a5867d1f723fac4b98f9b265e49ac3fa919d14ba1ffc6a487fb0ffa0bdca368d6d164e37fc5898b9f181a3f445ef909507f22a24a1e8a0f222a4f2486e943f28f22c6c90b936722064c4ca0c932116ee46e284ad14b0fea46747d787fc9a171fbc4fd91e7205638cc5238d0b1a4a0fe49978d8714a22a2484a8fa728f244ac88a93c91636499490b90f722064c4c8da94189ffb1c7c8a5867d1ff94d9e5898b1b164e4f249b390f69f73452c3fa919d0ffe35243fd87fd06f2)) (q (ReplayFast.packedGroup 6 0x283c74d8723072e3e6c8728a8925e24cbc93d943d173e53741838bf10fde27ec6ea83831cc6479c92693511f822c9c98d94570c8e096c12c86951d82520ca12915b1d0a2c4c7568a471d261fec5ee9407289e4c4c6f78e491ae24654697932123c24abc92e94b522264fb27d7c7fd1a123ebc3f84f65a7d21fb468487eb0ff23d9465893409ecb1ffc7b287fb06f21fe43fe8d09060e4fa43f687eb206a191c6f34f658fd64fa43f687f91a123d946589340a30b444c88293eda7da46127b2cf650fee1fe43fe8d090ffe0c1c9aa8d6d0fe14d564b890e50fd64fa43f69269130e3e6c997945124f63d94544943d0fee4d545b087f90ffa34243ff83070fea0fa452f90f117e22c9c8798b9f0e4e2ddc7e88de728da19f4a6987f1141e4dec66d8ec51d36189c3f78bdd1a7a51a47339313280a497488791b929924c848808e429ecb1ff468487ff060e51447b253558ff2342434087ff29ba4fa43f687fd0fd61c349aa8f00990f2d8ca1054dfa9be34346434d3d9f3634f2756cb771d5944069f1910529c95146a2887fd1a123ebc3f854518fd64fa43f68d090ffe0fe465894510fe537f68728dfd0fe152d660394b49dd7301477553ed980a4fb2882cc052969451e58e9146a9933034a6450e3981a438a756cead22093b867709104a927524c8804ea99d5a440277ecefd1d5152667cd9498a45f48bc3fa50f3a1e644529f4cd090ffa4fa47d787f0a7d34fa468494dd0ffd4fa63ff87fd1a120c1c3f883971be21ffc3fe8d09060e4fa47b28a890fe225c48728a0f1bfa47e4a1e933d0fea522c9af87ef13f23dfc68692f126a243fc7f39217164e1fdc3f98a4707d248a41cb8c0d0fd632c41fa83f1202653445cf8b6316263a7c90187f10ffa1fd40978a5f17e23bec5b58e4926423774a0c8e691ae24c048878f5b180a4f8c5ee834906862ddc7848df7237e410a7f3c7fd29161fc47f3914ea6bf1fd43fe87ff072e0c1c926935f24f94fa63f887ff0ffa0e5c68483071be21fcc3ff8d090fd632c41fc945127d21fdc4c48def112e128c8fb92dd1abe3f642948f372029357e3f58d090ffe0fe43fb87f1173e2a24658897121ca283c6fe932f0ffa0e5c60687ef13f6357ca3d91e71f063dfc6fb9427202653447e58b1316c650f49a78ee127ba0fe46588dd4a7bb3a7c90193dd26423774a0c897121ca1fc45078dfd265e479c7bf94271f9650f45b187ff0ffa51ec1cb8f831bee34249538b27181a2fc458d8b2f148e49845bb8f08a02b1c7c9f086f4a7bb2ddc8dc5301a60244ac9ee4d4f9a9e4c82767cbf31ae22f8a8edc4a123b54cf63f8933d0ffa3ebc684533d8ffe1fe468487eb07f253443fb521f8ff21eb4342921e9a131fcc4008d09267a3b3c3fe87f1202a1fec3ff839705ee0de43ff87eb094642cc81950159002342499e87eb1d9e15543fe87a10ffe40541cb90c90e661cd494390b324de40cc3f783850a12497c40085550a563e2292fd25f235d34263ff87eb1d9e20042aa87fd0fa2128c68490b30ffe1fc41cb8eec9d9f1fcc7678e3b267a1ff492cc7ff0fee1fc4a1983970ff64b4c7d88df1061249646f287f529163a82767c8011c764cf43fe87ed1d9e1fbc86b86811b8133f6593945719fa395a86bc7f3151625c487289870fd61fb49348f9b265e3b3c4fd90d71f9650f48638b2710023ac458993c90ffe38ec99e87ef0fee1ff41c18c0d173e43c4879911516c63b845f887f1141e50cc8f383970ff62f7483b946522222c6c92c8a5f28ae3502767c7ed10021fac3f98ecf213e1a049969486a13f1fc4545897121ca261c3f587ed24d23e6c9978a471b0e50f48638b2710021ff471d933d213e3ac458993c909322e7c52887f70ffe50cc3fd92d30fe6496452f8a6717ba07cc9708c0d21d644545b18ee10e522fc45078e9b2972501458d8b2f21ed427e3f88e3b267a1ff484f87f50fe61fc471d933d25a6496284fd4330ff5496640087b90d22405a863c7fd218e34743fd50c7a18e1fd43fb87fd0ffe4b944008e3b267a1ff43ff825524b21fbc68e87eb0fda1a443e587cf0e46126484f870d0fe64ca423585e91cde1e143bf923527b2139c274945320364fec99c509f900238ec99e87fd218e1fe43fb87ff04aa49643f78395213e34743fa87f126de3eac6c681f3025e327402a8309276a492492b92b123ae481465c8cb306fe498c65b8e5919d20fac1f283350662202c16a8d4927761fcc8c18cce9a9308846a450f7a4062ddc87b939317fe30048f48e10a18f1ff48638d1d0ff5431e3fe8e3b0ffe0e5486387f29a83480c5bb8b631a823e5c5b58dd9272639245bf91e919124fcc71750c790021a443dc933d218e405e400854d202d38ee3fe88010fd642b43ff86471c761fac7308801215a190c38686811c1612743229141282a1fca71dc7fb06f20bdc81983970fe1354640087a30a9a3542730c7eb100239843fe87ff05ee0de4856864720660e5c3f852e58fe204bc97251af90024dcc7c44e118eb23842730c7f110021a443fe87eb215a1ffc32386450c8639845b18a8b12e243943f88a0f1bfa4cbc87887eb100246bc5898e3b0d221fec85686450c86347c8ef943d0ffa1fdc3ff8f0f275e3aac88a8ee1164e4f245bb948b14be0e5c9258647181a2f745cf8bf121de1fdca62814b016a4b7a877c9f91efe) (ReplayFast.packedGroup 6 0x522c097940b03be474492a924507fa475c8ec916b19e649baa05c7ff2732400c3fd87fd25ca1c7c1cb8c9f2496522c5f8902110021e845ee8a0f2296291ca058de90d2202ac54587ef13f24a3c92c93f514be48bc72f8b77287a43cc90283f7173e0b6c78285590ab649149f092c121424d2474e89731bfa3dfc8d18d0d29062d8c78f86b91fba46c4a44948527624dcc69f8d531a723bc48488ed32925520e593948326921fbc2848bf122962a2c810913326362ffca0991e91626195c8d04f058ffa04bc1cb88010f4207e48ec908d24523c14a2f8e79037e3dc468252058ffa04bc3ff8397204220043d0914b227e481477f91d919e549663ff87fd2042452c1fe9258a0074e6481088010d2202ac0fc87ff2296400c8e8925507fa06243fe83972916327c09782f728f64e7c85e864719e21c7c8bc83472089400e3ff9085141e452c9cc8a47281637a481088010d2202ac0fc8a8b0fde27e48a2837920060ff41fb8b9f0ffa2fc49728397193e04bc17b8ec72066191c85982591d3a42b48eb89731d2e37f47bf81dd1b0e50f487991a714be3ecc6868b77269a0f949d88e55267e156ca498bdf0e7e1ccc8a08d3f26854cfe3ff82f707ee0ff41bc822705b642148108801267e4e549f78f8aa9272c9ca4187ff22662d8c7e8870929262c4c98991ed27c641f46439320a2672c9ca4187ff263644cc7708edd221d469e3ff82f707ee0ff41bc822705b6421481088010d221ee42a68d5127ea43447c5d1711f163ed404291a7058e41ca801c7ff228a02ac0fc900303123f8a9ccd02110021a4405581f90ffe452c3fa87b90a9a4e648e8925507fa445c8688f350ff63d541138cbb27ce399493787fca73340843fa939913f21fbc50787f51faa29748749021100215343dc86910ffe452c54594d506f22f7c89c8b27201240843ff914b07fa49643fe50099aa24ecc8048b6321923ed45cf87fd17e20e5c76383472066191c8568973148e38f48fa8f7f28de468ca1e90f3277a4c6ca41913327b644ac9bc8d8926d94e66a6a87faa2731ffc1cd9139273243249d950818a122cec59e9081221219e473b4fe38ffe3f8c9d54e779cee38e29d5d3ab2649405e40087b9202d38163ff93c91c0a47b47708ead26263b446958d4f27c5397e09790c906124cc48eb92051cbe0ff46e851e99dc24c4c0ee81e117e21ff48a58a8b204248c460091e91ed61d641ac92391ef2342c90c91b9277a4c84a1152319dc24c4c3ff93e3264246e45c58b8d24621ba46838e55243250ac756510fa62646e488754d5900215343dc8691222e4b4c80b4d31a44234c2705ce0b093a42827eed34d0ffa40843ff83fd1aa21fd4097839710021a1c0fc871f228a3f7491d85590ab65354a5493e126621bfc85a86a90c4e3ada7eec7ff20420ff46a8880105b61c7c9a687fd0fea04bc1f983f7072e1e8c34380ab03f245ac84690b52452189c7ee927f037e061c0c48cf51a0a420c8308e651b660ad48198d3b06aa338c9a98ce1069e09c46e380db24ed49fe9a687f5025e1e8c343927f2952517c6718e991d6e36cc76686b11b7e49e46fa4eb98e123ae2756cead2626508495193e2a2672c9c89994251c923ab49b54c91964e3f3c8f68f0aa1fb43f49a78c911b024db4725536ba626443a90fc7f908d6487c9b553e3a7c63c5c8824ea9964e520c7544e0b8e1a1a1c7055423a8464aba871cedf255d443e88790e2a83f507c95750e3a1c64c847db8e829e1744cca108c911b023c2a882d1051dd647aa8b6d16d1cc94abe957911321c63f7c76153d1a87a4f42721cedf255e444c8718e431fbf3f7c88294b5294e47827dbcfdf27c644129e8d31b27a23edaa05cde9281547d66fe91f4990f46e47248fd1190d4f9652393e49d532c9c7549493291e47b2727c7f51c9e048c9289026a2672c9c8994d098fe61ffc6848faf27d21fb4a2887f507f2283c3f58a8914be49a44c389711eca49344fc94071e8a291c8d954078ffe51443fa87f11a12501c5bb93e90fda1fac7d78cb10ffa0fe43fb934116c625c493489871f36439454492f1265e49eca1e8a0f1d36297c69e8f651f9e4d447eb914728ea3b8412a8397060e3ef45cf94dd17e24aa458990f5284239245bf93211bba53241838379206553263fd8bdd27c6444ca648ec329ca4414a5a8c0123d2412c8f054079eca34243ff8faf07f21fdc9f487ed0fd6125c6588a47280e191c7f08ccd1ed9501e9f487ed0fd61ffc6848faf19621ff4a2887f507f21fdc3f8934116c625c493489871f36439454492f1265e49eca1e8a0f1d36297c69e8f651f9e4d44593948326364aa458991ed1d5a49344fc8b9f29ba2fc48d98f45280e39249908ddd230a4fa43f687eb0ffe34247d78cb10ffa51443fa83f90fee1fc49a08b6312e249a44c38f9b21ca2a24978932f24f650f45078e9b14be34f47b28fcf26a22c9ca41931b25522c4c8f68ead249a27e48d98f45280e39245cf93211bba53745f88ebb17ba0de46c24ebba7c6444ca648ec329ca4414a5a8ebb1d9d46163fd8bdf1d8e4f8c8c2524d9eca34249f487ed0ffe3ebc3f583f90fee125c3fe87f10e460e5c6588307070649347e086470d263db63478f6d22fa11148ed4f659a124fa43f694510ffe3ebc3f583f90fee125c3fe87f51eca1fc4658934116c625c44c3926914be))) (q (q (ReplayFast.packedGroup 6 0x96c12c934b23ae49549218a470fde27e49a4928f27ca439c5bb8fd1215a42cc4b98e3d24f6468ca1e90f327a2534c8dc93211bba2fc49f192af17be3b7c8e291b116fe4e0c648935b194215649104d1d9a3a1ff2a6ad02110024bfc3fc87ff29aa0ff475c53e38ffe4c4c9f154d5a8661ff2868d0d120425352868d0211002153497f87f90f4643447ea534b81564d2c83287ec9fab1feca1987fca5ff4bfc7ea81f30ffa4e643f687ff204220048a58691193e077c96f8e9522961ffc7ea8c9f0ffa07cc1fe920b0162452274ace9521da191ca62926f248b02c4922916a9d2b12bc2558e951d69327e81088010d224bfc3d08c9f0ffa3f5409781f327321fb43ff914b1afe48549708fb1239a4214864830b061245aca6b8f3b247615642ad913f2486517c8b393e107ee0d941af84af24424a543119189258a3eec7af82a5054e06d48e45085a04220049cc87ed0ffa3f5497f92151f6247343ff81f322962a2c64f89f91afe2c4c8428bdd05b61fbc09783971be20fdc1f992291e06460485b923b204e517c9dd50b78ffe1ff41cb8df110021fb48e68987216e38cc997927b287a2c9c9e481f325c24bc49a787230d221e8452f8b9f17e245a46ca90af0e6a1edc3d98fbf244219149f091af255a433c23e897316c63fec71a8eaf27a23f3c8f68e05039206fc89b908125e63ab2702c7fd025e07cc5f8945f16ee4bcc70251cd8d221e848e68dd10ab2156c39993e11f7d3ec66bf908505b64bfc3f7850927321fb4391902110021e8464f87fd1faa04bc0f987ff072e452c1fe87cf279637c49698fb122920c247398f3b04b600d4861934d0f663ba490d92b1231e4d247ba94e31b1e38e46ac8d7923124a4c67b8f5320523a647fc8d7b216248f488f8600a42b35fc16d92ff0fde14249cc87ed0e46408440086910f42327c3fe8fd5025e07cc3ff83972296095498f914907fa0fdc1f9921521920c24998835f2016535c6e891d725be4a84a2f8e4f26120a1401d80c1231236cc8458ce319be06d49ff8dcb02de4724313828d20d60b2477e52158ffe09543fe83970fde4bfc90a914b1faa4c7c8a483fd1afe421416d85092042200434887a1193e04bc0f993990fda42d491d85590ab6459c9f084af2442450489e8dd1204a46249148f0328be0d6ca1650b58ffe452c3fe8fd5263e45241fe82db0fde4084400869125fe1e8464f812f03e60e5c9cc87ed22d23654955908d215e1cd485a922d24523efc910829123ae19149f0816f26a6517c8d7847d1ffe36cc653803b262d45263ff83971be20c248f74d7fa10a4bfc3f7850927321fb4391902110021e847ea81f30ffe1ff41cb87631afe0ff49e592d3229218f4993934923424d72842d02110021a4497f87a1193e1ff47ea812f03e61ffc1cb93990fda421417b90371e820de4a198e8f25020fdc32382592166333485691d7269612bc8a08dd123e248a47d98081219946868d0924a9aff20043d08d7f095e12ac75a855924453d0697f93990fda40844008f410c7a40dc6bf8ccd1f7e12bc2ac8eb4a06f1ffc3fe82f727321fb4391902110021a4497f8fd5025e0e5c8a583fd27964e3c81b8eed030e062418d92291dea52949a68cf108fa479468952ff8ffe3f543fd92ff22a2452c0ef92df0ffa39949cf52ffa2962a2c64f9399130e42dc4fc8e33265e49eca1e87fd0ff63b1c3ff82f7210a2f7c9f28a5f1faa04bc0f98b9f072e2fc43f6902110021a4439182db25fe089ca198e8f164e43cc1fe83f70c8e096c12c90b31d3a4b3c8eb934b12e6490c0ee8a4723464dcc64f8a5f2732261c7198fd50ffe07cc8a587fd072e1fec7479021100250cc1fe8a4723461fb439186910c8e4b3c4b992ff1d3a4b841fb90b727ca2a2c997927b287a43cc76382f7210a2f7c0978b9f17e23f2432692c51f5a2ddc31083472302486471a93bd29254dce5898b7726e62c9ca1e93c90ffe20047da8f0d27a248c29b9d373269a3a9c7d9537396ee12bc39188010d2242dc719932f24f650f43fd8ec70ffe2f7c09781f31b2a4dcc3118ed71dfa133c78f899f1c0a38d4a6f51f18ffa04bc3ff839705ee47c48b68e8e993f327c7ea9021100215343fe812f0ffe0e5c8a59117202e4e3c0c38189033e33cc6d78c992319327e3fd87ff0ffa0e5c74782591faa096c8eb93990fda191ca1983fd204220048a590ed2696490c0ee8c9f234d4b7e05792de9fab40843fa94d51fa9328640086870f420ff494b90af0e6a34c27eacfd505b6408440087f50a9a1ffc3fe839727321fb43fd82f7044e0de4a198e8f19420ff432382591c9a47fc34887b9090243449d98d511f7e45c47da8dbb1ac64df46d7909d204645ba7eac7f52042535481093990fda1ff43ff914b0ff63f5481583fd25053f563fe87fb1d8e1ffc5ef87f527321fb4810880116ee3f544c390b714ba39045cf839717e2452c54589f91c664cbca37943d22ba43cc7588a0f12e651dca0d93bd226618f43fa88010f722d8c855939b06f25192899ca47226545763fd8d1d0ff94a0e393863d10024a0c3fa93b31afe12bc8ae4e8f9d1e1ffaa0dc98713f238cc3f7941b2889405e400854d0d22405c88b90c9233d4c9e1fe88ad264d45461819150a1571a1c8555445930e38cca2287eca73302ac0fc87ff204220048a586912732400c3fd87fd072e) (ReplayFast.packedGroup 4 0x4a3c9f287ff0fea408440086871a3a1fec9e5938f07e60fdc3fe812f072e2fc49728b27248e2c4c5ee8b9f14be1e8c5b0914b15164a5c955908d22d61cd48238e0b230225cc71e932f24f650f487994d326264ab44c4935b1fe63abca0291ed148e46e47859320a697191c12d82592696475c92a5321a642507a956d2ad19414e3e810914b271e4b4c91d9168a7974b949238b131a3a2f743fd8b9f21a21fd40f98a5f2042200497f87f90f462d843ff914b15160ff49e5938f25a606240c38a471cca2fc43fe839724ae45249e192b1231e36dc05891450fde27e4a7194a10e86487c75187ed130e4a3c7198973269248ac9f290e724f6468c71c8d790d5650f487993d11b1635945c691c3141e38d49898cfd192244bca3593211c854b963fe87ff21a21fd497292ff0ff240843ff90d10fea07cc98f8df1025e34743fd83fd0fea20048e6922d23ae3e3c74c8e03194215649ba8d30a5cb4b943f64df18ffe4c7c1cd90d10fea452c6f8932b23dd491e68e87fb2042200497f87f90d0e43443fa81f30ffe1c2430e863d248e482c1fe8eb8a4174084400914b25a6482ca6587ee9a3b34743fe50e3a3722dfc989932121c5347668e94d51626408440092ff0ff22e7c86887f503e6297c3d18b610ffe452c545839728663b1c74783fd0c8e)) (q (ReplayFast.packedGroup 2 0x4914a6252e597e24f2c9728b27248e2c4c68e8bdd0ff64084400949725fe1fe43438b9f21a21fd452f8b6122962a2c3f789f9251e2ddc7e8871f27ca15642ad8e0b27c24b044b991b1244238f43f6898926b64cbc93d8a4721f64894a4c8d0d280a43f46488ea921c54f9697f87f90fde3f445bb90d113f2) (ReplayFast.packedGroup 1 0x3f98d0921a21fdc8a587f0a1a31fc486887f503e64bfc3fc87ff204220048a5868727961ff41cb92e503be0e0c96f934b2066))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x44008808000000040000000000000000000044020000010040000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x44008808000000040000000000000000000044020000010040000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleBLeaf.s0 := TripleBLeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x44008808000000040000000000000000000044020000010040000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [42, 52, 77, 86, 90, 174, 207, 215, 219, 230, 234] 0x44008808000000040000000000000000000044020000010040000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 21 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 43 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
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
