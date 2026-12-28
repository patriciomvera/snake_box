import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e23bc738af)) (.fork (leaf 0x1ea1d439865) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0xdc5b1360)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x20238440861)) (.fork (leaf 0x16e2a4538a3) (leaf 0x15687c))) (.fork (.fork (leaf 0xd619431823) (leaf 0x10d613424)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x85)) (.fork (leaf 0x10d18f) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xb214424809) (leaf 0xf4de2258)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x11d88a)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x13b846)) (leaf 0x2023846e8d9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x2022043f871) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xe6dc6250)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1a233c668cb)) (leaf 0x1622b45588d)) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x117e2826c)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x7a0d40e815)) (.fork (leaf 0x1b627c4d893) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x101dfc260)) (leaf 0x1a233c6384f))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xcdd94242)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x13666527e)) (leaf 0x1de39c71867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 26 5 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(forced h 1 1 (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 19 5 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 112 [110, 108, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 29 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 23 3 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 38 3 (by decide))⟩,(up h 115 [113, 119, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e638c69873)) (.fork (leaf 0x10a177) (leaf 0x146685508))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x12781e)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1d22a453889) (leaf 0x63e))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x13583a)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x640a813024043084)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xc214427849) (leaf 0xfbdf03de)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xc658523e)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12f65727a)) (leaf 0x1d2394628a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x2023e47a8d9)) (.fork (leaf 0x19a2b44688b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xed5d3254)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0xb5d64234)) (leaf 0x1de2bc558a7)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x11fe38270)) (leaf 0x1b634c6589b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xee19c1b827)) (.fork (leaf 0x1c629451883) (leaf 0x1528f4))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x107607262)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xd55a3246)) (leaf 0x1ee2fc5b837)) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0x13b66f280)) (leaf 0x1d239c64869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(finish h)⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 28 0 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 21 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 6 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 36 3 (by decide))⟩,(up h 114 [116, 98, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 17 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(inc h 1 5 (by decide))⟩,(up h 87 [85, 83, 119] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 31 7 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 24 7 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 10 5 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(inc h 39 6 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x10d1ef)) (.fork (leaf 0x1ea1d432835) (leaf 0x144681286))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xdf5b724c)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x110619268)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x6a054)) (.fork (leaf 0x1a224446889) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xf8dea25a)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xc2d7e23c)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xf61bc3582b) (leaf 0x13c8c8)) (leaf 0x1e639c718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x15224444809) (leaf 0x14785e))) (.fork (.fork (leaf 0x9611421803) (leaf 0xe95cb252)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xb1d5c2b6)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x11be3026e)) (leaf 0x1f23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1422741081d)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x103e003fe)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0xd1d9c244)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xf61dc39853) (leaf 0x1386694d0)) (leaf 0x3d8770e81ce38853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 13 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 27 4 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 20 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 53 [55, 61, 21] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 16 3 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(prev h 0 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 30 6 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 23 7 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(inc h 9 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 57 [59, 61, 41] (by decide)),(prev h 38 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1f23d4798b5)) (.fork (leaf 0xfe1ec3986b) (leaf 0x14968b514))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xe3dc037e)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x17a2ec568ab)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x114e22442)) (leaf 0x1ee35c698c7)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1322240c809)) (.fork (leaf 0x1b22644a889) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xfedf63ea)) (leaf 0x1da374668c5))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xc9d8c240)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x13365f4bc)) (leaf 0x3d0760e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1f636c5d87b)) (.fork (leaf 0x19e27c4888f) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x101147) (leaf 0xf0dda256)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0xb9d6c236)) (leaf 0x1de2fc5782f)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x13a844)) (leaf 0x1ba3344e85d)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x10a60d418)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0xd8daa248)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13de744e6)) (leaf 0x1e23b4728ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(prev h 14 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 28 6 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(prev h 22 4 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(prev h 37 4 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(inc h 18 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(inc h 2 6 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 25 6 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(inc h 11 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 40 4 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1de39c678af)) (.fork (leaf 0xf21d432835) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0xdd5b3364)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x2023c440871)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x15787e))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x10e615428)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x4f01e)) (.fork (leaf 0x14224447889) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x12d8aa)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xc0d7a2f2)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xf61b43584b) (leaf 0x12964b276)) (leaf 0x1ce394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x14624c41803) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xe7dc8250)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1d239c728e3)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x1378be)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x13e25c0f817)) (.fork (leaf 0x1b62ec4d893) (leaf 0x150870))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x102dfe3fa)) (leaf 0x19e32c6384f))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x122814)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1376674cc)) (leaf 0x3d8770e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(prev h 12 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 26 7 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 53 [54, 61, 37] (by decide)),(inc h 34 5 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 23 5 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 38 5 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1021e434839) (leaf 0x148689510))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xe2dbe37a)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x17e2dc578a7)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x113e2043e)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x12620c09803)) (.fork (leaf 0x13225c4a889) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xe214427811) (leaf 0x12f82e)) (leaf 0x1ba344668c5))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xc7d8830e)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x13165b27a)) (leaf 0x1ea39462865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x15a2744680d) (leaf 0x149862))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xeedd63aa)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xb7d68236)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x121e3c272)) (leaf 0x1fa3746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1622b41882d)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1538f6))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x10960b414)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x124818)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x141852)) (leaf 0x1e23a472869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(prev h 28 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 36 7 (by decide))⟩,(up h 114 [122, 98, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 17 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(inc h 2 2 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 32 4 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 25 4 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ee3d479873)) (.fork (leaf 0xfe1dc39867) (leaf 0x145683504))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xe05b924c)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1111a7) (leaf 0x2b9))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x11161b268)) (leaf 0x1ba3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x79072)) (.fork (leaf 0x1aa2744a815) (leaf 0x14c868))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xfadee25c)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xc4581300)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x12d653278)) (leaf 0x1ea394718c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1922a444809) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xeb5cf252)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x11a804)) (leaf 0x17e2c45782f)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x11de34270)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x15a29416825)) (.fork (leaf 0x14227c4e821) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x105e04262)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x123816)) (leaf 0x1ee2dc59837)) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0x13a66d280)) (leaf 0x1d239c728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 13 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 27 6 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 21 3 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(prev h 5 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 35 6 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 16 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 31 3 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 24 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(inc h 39 4 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1021fc3b85f) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1288a0)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ba354668c5)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xde1a433847) (leaf 0x1368bc)) (leaf 0x3d86c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x13a2340e80d)) (.fork (leaf 0x17627c4e89b) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xffdf83ee)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xcbd9031e)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x1346614c0)) (leaf 0x3d0760e81ca38862064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xd212423809) (leaf 0x12c828)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0xbcd722e2)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x125643484)) (leaf 0x1be36c6b85f)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0xde19c27847)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1558fa))) (.fork (.fork (leaf 0xce19431843) (leaf 0x10c611266)) (leaf 0x1c234466851))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xdb5af24a)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0xf21d439835) (leaf 0x142854)) (leaf 0x1da3946686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 29 1 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 22 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(prev h 37 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(prev h 3 5 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(prev h 33 4 (by decide))⟩,(up h 111 [109, 107, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 26 3 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ea1d439835) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xdcdb2362)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0xee1cc33863)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xe619431823) (leaf 0x10de14426)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x87)) (.fork (leaf 0x11718f) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xf5de4258)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xbfd782ee)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xf61bc3686b) (leaf 0x128649276)) (leaf 0x1e639c728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14622c41803) (leaf 0x14685c))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xe75c7250)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1be36c6b8d3)) (leaf 0x1da2b45582d)) (.fork (.fork (leaf 0xee1bc33847) (leaf 0x118e2a26c)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x13a2540e815)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1025fd3f8)) (leaf 0x1de3446784f))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xced96242)) (leaf 0x1ea2f45c8b5)) (.fork (.fork (leaf 0x108a0f) (leaf 0x136e664ca)) (leaf 0x1de39c53867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(prev h 12 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 26 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(forced h 2 1 (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 19 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 53 [54, 55, 61] (by decide)),(inc h 34 3 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(inc h 29 7 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 23 4 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(inc h 8 6 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(prev h 38 4 (by decide))⟩,(up h 115 [119, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1021e43b839) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xe25bd24e)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1da394568a5)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0xda19422825) (leaf 0x11361f26a)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xfcdf225c)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xc758723e)) (leaf 0x3603c0600b115c2a048030)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x13065927a)) (leaf 0x1ea3b4728a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x19a2b44888d) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xce12423843) (leaf 0xee5d5254)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0xb6d66234)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x1398c2)) (leaf 0x1c23746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xda1ac1682b)) (.fork (leaf 0x1c629c51883) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x108e0a264)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xd5da4346)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x13be70280)) (leaf 0x1e23a4728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 28 3 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 21 7 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 6 5 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 36 5 (by decide))⟩,(up h 114 [118, 122, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 17 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(inc h 1 7 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 25 3 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(prev h 10 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 39 7 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2023c4778b1)) (.fork (leaf 0xf21dc39837) (leaf 0x144e82502))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xdfdb824c)) (leaf 0x17a2ec5989b))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1de33c5788f)) (.fork (leaf 0x1ce2dc53827) (leaf 0x2b5))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x110e1a268)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x73066)) (.fork (leaf 0x1a22c448889) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x12e82c)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xc357f2fc)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x12c651278)) (leaf 0x1d2394718c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x15226444809) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xea5cd252)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xb2d5e2ba)) (leaf 0x1622bc5588f)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x138840)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x7a0d416825)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1318b2)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0xd259d338)) (leaf 0x1ee2fc5c8b7)) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0x1408d0)) (leaf 0x3d8770e81ce388630a6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 13 5 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 27 5 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(prev h 5 4 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 35 4 (by decide))⟩,(up h 114 [113, 116, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 16 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(prev h 0 6 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(prev h 9 6 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 39 1 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xe45c1380)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ea3cc5a8b3)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x115623444)) (leaf 0x3d86f0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x19222424809)) (.fork (leaf 0x1b22844c889) (leaf 0x14e86c))) (.fork (.fork (leaf 0xb215429815) (leaf 0xff5f73ec)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xcad8e240)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x133e604be)) (leaf 0x3b0740e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x2023f47a8dd)) (.fork (leaf 0x19e27c4788b) (leaf 0x14a864))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xf1ddc256)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0xbbd702de)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xe21a432849) (leaf 0x124e42274)) (leaf 0x1fe37c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x20230440841)) (.fork (leaf 0x16a2b4548a5) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x10ae0e41a)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xd9dac248)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x13ee76282)) (leaf 0x1fa3b4728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 14 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 28 7 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(prev h 22 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(prev h 37 5 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 18 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(prev h 3 3 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(inc h 33 3 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 25 7 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 40 6 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1fe3bc678af)) (.fork (leaf 0xea1942a835) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x12689c)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x2023f44087d)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x1348b8)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x5702e)) (.fork (leaf 0x1a224447889) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0xf7de825a)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x11e80c)) (leaf 0x1822c457831)) (.fork (.fork (leaf 0xda1ac2582b) (leaf 0x12a64d276)) (leaf 0x1e6394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x18628c41803) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x129822)) (leaf 0x2023045e8b9))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xb0d5a2b2)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x11ae2e26e)) (leaf 0x1c23646b899)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1035ff3fc)) (leaf 0x19e31c4784f))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xd0d9a244)) (leaf 0x1ea2f45a8a5)) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0x137e684ce)) (leaf 0x3d8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(filled h 22 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(inc h 20 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨⟨(up h 53 [54, 37, 21] (by decide)),(inc h 34 7 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(prev h 0 2 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 30 4 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 23 6 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 9 3 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(prev h 38 6 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xe35bf37c)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ee39c5b8a7)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x114621440)) (leaf 0x1be3646b897)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x18620c21803)) (.fork (leaf 0x1b22644b889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xe615429843) (leaf 0xfe5f525e)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x120810)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x132e5e27c)) (leaf 0x1ca31452865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x19a2b44680d) (leaf 0x159eac292))) (.fork (.fork (leaf 0x28c3183305609c12023806) (leaf 0x12b8a6)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0xb8d6a236)) (leaf 0x1de2bc5382f)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x122e3e272)) (leaf 0x1ba36c6685d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x720dc1a833)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x10815f) (leaf 0x109e0c416)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0xd7da8248)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13d673282)) (leaf 0x1d239454869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(prev h 14 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 28 5 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 22 3 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 37 3 (by decide))⟩,(up h 114 [98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 39, 43, 51, 3, 99] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(inc h 2 4 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 32 6 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(prev h 25 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(inc h 11 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 40 3 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ea3cc59873)) (.fork (leaf 0xee1cc33837) (leaf 0x145e84506))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xe0dba24c)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1622a453889) (leaf 0x2bd))) (.fork (.fork (leaf 0xd219422825) (leaf 0x111e1c268)) (leaf 0x1ea3646a855)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x610a212422843084)) (.fork (leaf 0x10e195) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xfb5ef3dc)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x11f80e)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x13d84a)) (leaf 0x1ea3b4748e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ee35c5b877)) (.fork (leaf 0x13623445883) (leaf 0x148860))) (.fork (.fork (leaf 0xca15422843) (leaf 0x12a8a4)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0xb4d62234)) (leaf 0x1de2c45782f)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x11ee36270)) (leaf 0x1f63746d8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x7e0dc17827)) (.fork (leaf 0x14227448821) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x106605262)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0xd45a1246)) (leaf 0x1ee2fc5b8a7)) (.fork (.fork (leaf 0xf61cc29833) (leaf 0x13ae6e280)) (leaf 0x1e23a473869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(inc h 13 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 27 7 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(prev h 21 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 114 [116, 118, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(inc h 1 3 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 31 5 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 24 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(inc h 10 3 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨⟨(up h 57 [61, 41, 25] (by decide)),(inc h 39 5 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1021fc2f83f) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xe65c5250)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1be35c678c7)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x11762726c)) (leaf 0x3786c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x130830)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x121892)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x134e624c2)) (leaf 0x1de3a473867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x2023fc60881)) (.fork (leaf 0x19e2bc4780f) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xb212422809) (leaf 0xf3de0258)) (leaf 0x1ae31c61847))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xbdd742e6)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x126645274)) (leaf 0x1be35c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ca2b452825) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x10ce12422)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xdbdb035e)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x140e7a284)) (leaf 0x1da3345686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 29 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(prev h 37 7 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 19 3 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(prev h 3 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 33 6 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 26 4 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 41 3 (by decide))⟩,(up h 118 [102, 86, 54] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e23bc678af)) (.fork (leaf 0xea1cc2a835) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0xdcdb224a)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0xda1ac32863)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x10de14266)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x7)) (.fork (leaf 0x11218f) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xd216424809) (leaf 0xf55e3258)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xbf57723a)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x13b8c6)) (leaf 0x3846f0dc1b034050060))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x12622c41803) (leaf 0x14d693524))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xe6dc638a)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ba36c668cb)) (leaf 0x15a2ac4682d)) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x11862926c)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xba1540e815)) (.fork (leaf 0x1b627c4d88b) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1025fd260)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xce595242)) (leaf 0x17a2e45a895)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x136e6627e)) (leaf 0x1de39c63867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(inc h 12 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 26 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(forced h 2 0 (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 19 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 34 1 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 15 5 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(inc h 29 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 23 4 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(inc h 8 5 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 38 4 (by decide))⟩,(up h 115 [119, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1021e43b859) (leaf 0x144858))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x12789e)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x17a2d4568a5)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x1358ba)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xe214427849) (leaf 0xfc5f13e0)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xc6d8623e)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x12fe5827a)) (leaf 0x1d239462865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x2023e4748d9)) (.fork (leaf 0x19a2744888d) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xeddd4254)) (leaf 0x1ca31461845))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0xb6565234)) (leaf 0x15e2ac5382f)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x139842)) (leaf 0x3e86f0dc1b63486505a)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x620bc1682b)) (.fork (leaf 0x15629c51883) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1328b4)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xd5da4246)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x13b66f4dc)) (leaf 0x1d239c54869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 28 1 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 21 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 6 4 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 36 4 (by decide))⟩,(up h 114 [116, 98, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(inc h 1 6 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 32 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 10 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(prev h 39 6 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1181ef)) (.fork (leaf 0xf21dc39867) (leaf 0x144e82286))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xdf5b736c)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1da3345688d)) (.fork (leaf 0x16e2bc53827) (leaf 0x2b3))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x110619430)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x72064)) (.fork (leaf 0x16228448889) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xf95eb25a)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xc357f23c)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0xf61ac2582b) (leaf 0x12be50278)) (leaf 0x1e639c718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x19224444809) (leaf 0x1478de))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xe9dcc252)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xb255d2b8)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x11c63126e)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x14227c1081f)) (.fork (leaf 0x14227c4d897) (leaf 0x151872))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x131832)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0xd1d9c336)) (leaf 0x17e2e45b897)) (.fork (.fork (leaf 0xf61dc39833) (leaf 0x140850)) (leaf 0x3d8770e81ce38863066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(bitC h 54 1 5 (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(prev h 13 4 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 27 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(inc h 20 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(inc h 5 4 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(up h 53 [61, 37, 21] (by decide)),(inc h 35 3 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(inc h 16 4 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(prev h 0 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 30 7 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(prev h 9 5 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 39 0 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x102a03) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xe45c124e)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1722dc5a8b3)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x11562326a)) (leaf 0x1ae34c63897)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x15222414809)) (.fork (leaf 0x1722844c889) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xb215429845) (leaf 0xff5f725e)) (leaf 0x1ba3346288d))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xca58d240)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x133e6027c)) (leaf 0x3d0740e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x10ea1b)) (.fork (leaf 0x19e2bc4888f) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x107147) (leaf 0xf15db256)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0xba56d236)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x13a8c4)) (leaf 0x1be36c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x10ae0e264)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xd95ab248)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13e675282)) (leaf 0x1e23b4668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 14 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 28 7 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 22 5 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 37 5 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(inc h 18 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(inc h 2 7 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 25 7 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 40 5 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1de39c6786f)) (.fork (leaf 0xf21d42a835) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x12681c)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x2023e440879)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1578fe))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x134838)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x5602c)) (.fork (leaf 0x16224447889) (leaf 0x160eba296))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xf75e725a)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0xc157b2f4)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xf61b43582b) (leaf 0x129e4c276)) (leaf 0x1ce39471863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x18624c41803) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xe7dc838e)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ea3cc728e3)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x11a62d26e)) (leaf 0x1c23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x4207c0e81b)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1508f0))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1035ff260)) (leaf 0x1de33c6584f))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x122894)) (leaf 0x1ea2e45a835)) (.fork (.fork (leaf 0xf61dc3a873) (leaf 0x137e6827e)) (leaf 0x3d8770e81ce31853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(inc h 20 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 53 [54, 61, 21] (by decide)),(inc h 34 6 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 15 7 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(inc h 30 3 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 23 6 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨⟨(up h 57 [58, 59, 61] (by decide)),(inc h 38 6 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1021e42c839) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xe35bf24e)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1de39c578a7)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x11462126a)) (leaf 0x1b235c69897)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x14620c11803)) (.fork (leaf 0x1722644b889) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x12f8ae)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xc8589310)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x13e84c)) (leaf 0x1ea39452865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x19a2744680d) (leaf 0x1498e2))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x12b826)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0xb8569236)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x12263d272)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1622bc1882f)) (.fork (leaf 0x15a2a4528a3) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0x109e0c264)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x124898)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1418d2)) (leaf 0x1d239464869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 28 5 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 114 [122, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(inc h 2 3 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 32 5 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(inc h 25 5 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ea3cc71873)) (.fork (leaf 0xfe1dc39837) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xe05b9370)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x15229c52889) (leaf 0x2bb))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x11161b434)) (leaf 0x1ea3746c8d5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x2102202402803004)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xfb5ef25c)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xc4d82302)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x12de54278)) (leaf 0x1ca38c62865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ee39c5b877)) (.fork (leaf 0x11e23445883) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x12a824)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xb4561234)) (leaf 0x1622bc4782f)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x11e635270)) (leaf 0x1be3746d89b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0xea1941a825)) (.fork (leaf 0x1422744c821) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x105e04406)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x123896)) (leaf 0x17e2dc53897)) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0x13a66d4d8)) (leaf 0x1d239c72869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(prev h 13 6 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(prev h 27 6 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 21 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(prev h 5 7 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 35 7 (by decide))⟩,(up h 114 [113, 98, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 1 2 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 31 4 (by decide))⟩,(up h 109 [110, 111, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 24 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(prev h 39 4 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1021fc3b83f) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xe5dc4250)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1da394668c5)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xde1a433827) (leaf 0x116e2626c)) (leaf 0x3d86f0d81ae3484b056)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1b627c4e89b) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1005f93f0)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x121812)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x134e6227c)) (leaf 0x3d0760e81ca388620a4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x2023fc78881)) (.fork (leaf 0x19e27c4780f) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xa212422809) (leaf 0x12c8a8)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0xbd5732e4)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x125e44274)) (leaf 0x1fe37c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xde1ac2784b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xce19431823) (leaf 0x10ce12266)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xdbdb024a)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x1428d4)) (leaf 0x1fa3b4668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 29 3 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(prev h 22 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 37 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(prev h 3 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 33 5 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 26 4 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fe3bc738af)) (.fork (leaf 0xf21d432855) (leaf 0x14267d284))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xdd5b324a)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0xf61cc35863)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x10e615266)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x4e01c)) (.fork (leaf 0x12223c46889) (leaf 0x14b866))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x12d82a)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xc05792f0)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xde1b43584b) (leaf 0x128e4a276)) (leaf 0x1ce394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x18622c41803) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xe75c738c)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ee3cc6b8d3)) (leaf 0x1da2f45682d)) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x13783e)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x102dfe260)) (leaf 0x1a233c4784f))) (.fork (.fork (.fork (leaf 0x1660d419823) (leaf 0xcf597242)) (leaf 0x17a2e45a835)) (.fork (.fork (leaf 0x1021c434831) (leaf 0x13766727e)) (leaf 0x1ce31c53867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(inc h 12 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 26 7 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(inc h 34 4 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 23 5 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 89] (by decide)),(inc h 8 7 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩,⟨⟨(up h 56 [52, 64, 24] (by decide)),(inc h 38 5 (by decide))⟩,(up h 115 [99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1021e434859) (leaf 0x148689288))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xe2dbe24e)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ea3945a8a5)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x113e2026a)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x11620c05803)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xc214427811) (leaf 0xfcdf23e2)) (leaf 0x1b633c6584b))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xc758730c)) (leaf 0x10e1b1)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x130e5a27a)) (leaf 0x1da39452865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1fa3ec798db)) (.fork (leaf 0x19a2b44e88d) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xee5d53a8)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x11b806)) (leaf 0x1de2bc5582f)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x12163b272)) (leaf 0x1ba36c6a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xde1ac1782b)) (.fork (leaf 0x1c62cc51883) (leaf 0x153876))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x10960b264)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xd65a5348)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13be704de)) (leaf 0x1e23a4728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 28 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 21 7 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(prev h 6 5 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 36 6 (by decide))⟩,(up h 114 [118, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 17 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 32 3 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 25 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(prev h 10 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 39 7 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0xf21dc33837) (leaf 0x145683286))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xdfdb836e)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ea3545a895)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x2b7))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x110e1a432)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x7506a)) (.fork (leaf 0x13625449883) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x12e8ac)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xc3d802fe)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x12ce52278)) (leaf 0x1da39471865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x19226444809) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xeadce252)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xb355f2bc)) (leaf 0x1622bc5382f)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1388c0)) (leaf 0x1f23646b859)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0xda19416825)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x105603262)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0xd2d9e33a)) (leaf 0x16e2cc4b837)) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x139e6c280)) (leaf 0x1d239c728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(prev h 13 5 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(prev h 27 5 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 35 5 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 16 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(prev h 0 7 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 24 3 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(prev h 9 7 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(inc h 39 3 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1021fc3d877) (leaf 0x14585a))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x128820)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x17e2ec5b8b3)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x13683c)) (leaf 0x3d86f0d81ae3184b056)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1b22e44c889) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xba15429845) (leaf 0xffdf825e)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xcb58f240)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x13466127c)) (leaf 0x3d0760e81ca38852064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x19e2bc4788b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xb212423809) (leaf 0xf25dd256)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0xbc5712e0)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x125643274)) (leaf 0x1be36c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0xea1942a845)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15587a))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x133836)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x12581a)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x13f677282)) (leaf 0x1da394668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 29 0 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(inc h 22 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 37 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 18 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(prev h 3 4 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 33 4 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 40 7 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3dc3f8780ef1d43985706e)) (.fork (leaf 0x1ea1d432855) (leaf 0x143856))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xdedb624c)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x10fe18268)) (leaf 0x1b635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x5d03a)) (.fork (leaf 0x16224446889) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xf85e925a)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x11e88c)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x13c848)) (leaf 0x1e6394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x13224444809) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1298a2)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xb155b2b4)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x11b62f26e)) (leaf 0x1c23646b859)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1422744d895) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x103e00260)) (leaf 0x1de33c4784f))) (.fork (.fork (.fork (leaf 0x7a0e41a833) (leaf 0xd159b244)) (leaf 0x1ea2d452835)) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x13866927e)) (leaf 0x3b8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 119 [120, 117, 115, 127, 87, 55] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(inc h 13 3 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 27 3 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 20 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(prev h 0 3 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 30 5 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 23 7 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 30] (by decide)),(inc h 9 4 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(inc h 38 7 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1f23d4798e5)) (.fork (leaf 0xfa1ec3986b) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xe3dc024e)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1622bc568ab)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x114e2226a)) (leaf 0x1b235c63897)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x12222408809)) (.fork (leaf 0x1722644a889) (leaf 0x168eca592))) (.fork (.fork (leaf 0xe615429813) (leaf 0xfedf625e)) (leaf 0x1ba3446688d))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x120890)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x13365f27c)) (leaf 0x3d0760e81ca31052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x15e27c4888f) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0xf05d9256)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0xb956b236)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x12363f272)) (leaf 0x1ba3546685d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0xea1cc1a833)) (.fork (leaf 0x16a2b4528a3) (leaf 0x154878))) (.fork (.fork (leaf 0x10aa13) (leaf 0x10a60d264)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0xd85a9248)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13de74282)) (leaf 0x1e23b4728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 14 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 28 6 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 22 4 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 37 4 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(inc h 18 3 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(inc h 2 5 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 32 7 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 25 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(inc h 11 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 40 4 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ee3cc71873)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x146685286))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xe0dba372)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1722a453889) (leaf 0x2bf))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x111e1c436)) (leaf 0x1ba35462855)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x2402803004003004)) (.fork (leaf 0x16e27c4c897) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xfbdf025c)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x11f88e)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x13d8ca)) (leaf 0x1ea3a4728c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x112a23)) (.fork (leaf 0x15623c45883) (leaf 0x1488e0))) (.fork (.fork (leaf 0xca15424845) (leaf 0xecdd2254)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0xb5563234)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x11f637270)) (leaf 0x1ba36c6989b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xde19c17827)) (.fork (leaf 0x14e29451883) (leaf 0x152874))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x106e06262)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xd4da2246)) (leaf 0x17e2dc4b837)) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x13ae6e4da)) (leaf 0x1f23a473869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(prev h 13 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(prev h 27 7 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 21 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 114 [116, 122, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(inc h 1 4 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 31 6 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 24 6 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 10 4 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(prev h 39 5 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xe65c5388)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1de39c678c7)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xee1a433827) (leaf 0x11762744c)) (leaf 0x3d86f0d81ae34863056)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xde13c1780f)) (.fork (leaf 0x1762744d81b) (leaf 0x14f86e))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1308b0)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xcd593242)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x13f84e)) (leaf 0x1ee3bc738e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x5)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xd212422809) (leaf 0xf45e1258)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x11d80a)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x126e46274)) (leaf 0x1be35c6785f)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0xea1cc2a853)) (.fork (leaf 0x15e2a4538a3) (leaf 0x185703604))) (.fork (.fork (leaf 0xd619431843) (leaf 0x10d613266)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xdc5b124a)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0xea1cc32835) (leaf 0x14167b284)) (leaf 0x1e23bc738cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(prev h 29 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 19 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 33 7 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 26 5 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 58 [57, 50, 26] (by decide)),(inc h 41 4 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2a0276ece7914fd3b6e73c8a7c9d0b3a1453b4ed99d0a29d276bce8514e53b567428a709da73a145374e779cee2962768ce7714ad3b3e73b8a549d9b39dc5294ecb9cee2942764ce9914913b1e74189f29d8b3a0c4f84ec39d0627ba760ce8313d93afe74789d09d133a244e04ebd9d1226fa745ce8b136539fe74589b09d27268c7498e7f13293aee74989909d73221428b4eb79102126a75ac88508fd3ace441826e9d63220c1364eaf9106022a756c87f00793aae44a884f0cfe1f22754c88d0afa24542bd4ea78a0e15ea752c58109ea1542751c6650fae1a5a750c0dd11113a7e5b18e5f16c93a762f985f50bee17e472b86f70df6229274dc18d1119378e03a806c9cf727244e58e758932020c4484e77949a39745274e8594d629b4740c513111a04dc28a88949cfb296c46c8a5c9cf329e47328a7a9d0f12fc4474e97947228dc50588d11419378651080c714453a6674c8a331442288c7468e991d223a0c5198de113c627cc5018e991d063a3c5198de1146a286450d8a0b141a27fc4f88e9713c13a3646789f69bc3288c51089d91192276a74cce991bc23a0c4fa8e9113ce3a344eb8e89138e3a1c73c8e7d1d023a1473b8e751a3e34744ab4e759cea259273bce7712e53a16742897c9d033a044c54e7d9cfa266a73cce7913553a1e74389b89bc33a0c7488e8f1d123a2c5038a0913ee27cc4f189e513b2276c4e989c11366378473f8e7b132626544c789831bc626026f0c9a3133a267c0698de09d333a0c7488e8f143a287c5058a0d1d2a280c4f989e51d2f27444e488c513953a565068a0b119a27da749ce9312fe39644c04e939cf6260a6f0c4d511113a0e4f48e6313d53a467478e8d13a93a3e7478e911d0639fc73d89a5134e267c4c98995131e260c6f089809d233a2c4da4e8f9d12270a746ce8d1d163a1c4db4e8d9d122712745c9ad1cc226ba744c9bb1cb626f2743ce791d0626a273cce7d1cf2266273ece811cfa2622740ce851d0225ea742ce851d0e347468d89549d0f39d44b14e859cee25c2741ce791cfe265a73cce7d1cf2261a73ece811cfa25e2740ce811d06346c68c89529d0739d44b04e819cee25ba73fce791cf6261273cce7d1cf225da73ece7d1cfe346468b89509cff39d44af4e7d9cee25b273dce7912ea39ec73e8d151a26253273ece7512b539ee73b89689cf339e473d8d171a2a253a73dce7512b939e64b58e779106259a73ac87f12b139ce004890f001539c6004890d001539be004890b001539b60048909001539ae0048901001539a600488f50015399e00288b5000d399600288b3000d398e00288b1000d398600288af000d397e00088ad0005397600088ab0005396e00088a90005396600088a70005395e442888111413956441887f113d394e44088851139394643f88831135393e005887d00113936005887b0011392e43a800a9c93218c0054e4790c2002a722c8150015390e3c0800a9c831a540034e3f8d26001a71ec691000d38ee34780069c731a340034e378d16001a71ac689000d38ce34380069c631a140034e2f8d06001a716c655000538ae32980029c5319440014e278c9a002a712c52d000d388e29580069c4314a40034e1f8a4e001a70ec525000d386e29180069c3314840034e178a3e001a70ac51d000d384e28d80069c23139c0014e0f89ca000a706c4e30005382e27080029c13137c0014e07896e001a702c4b5000d380e25980069c0312c40034dff895e001a6fec4ad000d37ee25580069bf312a40034df7892e000a6fac495000d37ce24980069be312440034def891e001a6f6c48d000d37ae24580069bd312240034de7890e001a6f2c45f0005378e22e80029bc3116c0014ddf800e11640024ddd800e115c0024ddb800e11540024dd9800e114c0024dd7800e11440024dd5800e113c0024dd3800611340004dd18006112c0004dcf800611240004dcd8006111c0004dcb800611140004dc98006110c0004dc7801211040054dc5887a00226e1c43b0011370621c80089b7f10dc0044dbd885600226ddc429001136e621380089b6f10940044db5884600226d9c3c7001136c617980089b5f0bc40044dad850600126d5c281000936a613f80049b4f09f40024da584f600126d1c2790009368613b80049b3f09d40024d9d84ae00026cdc2550001366612980009b2f09440004d95849e00026c9c24d0011364612580089b1f09240044d8d848e00226c5c14b000936260a480049b0f051c0024d85828a00126c1c143000936060a080049aff04fc0024d7d827a00126bdc13b000935e609c80049aef041c0004d75820a00026b9c103000135c608080009adf03fc0004d6d814200126b5c09f000935a604e80049acf026c0024d65813200126b1c0970009358604a80049abf024c0024d5d812200126adc08f0009356603580009aaf019c0024d5580ca00126a9c0630009354603080049a9f017c0024d4d80ba00126a5c05b0009352602c80049a8f00c40004d45805e00026a1c02d0001350601580009a7f00a40004d3d804e000269dc025000134e60028023000d34de0028021000d34d6002801f000d34ce002801d000d34c6002801b000d34be0028019000d34b60008017000534ae0008015000534a600080130005349e000801100053496000800f0005348e000800d0005) (ReplayFast.packedGroup 6 0x39e47428ed114d239dc7638ec51d323a3c7488e83149228dc52589f71d2a37844fb8a39146e27244e580ab099e221a6f0c9d113ca37844fb8a39146e27644ed80c309a622226f0c9f313c227c45028a191bc228ba762cec513fe3b2474b8a149d8f3b2474b8ec7143228c474c8a4a9cfb413c549505d954e2a9482e8a951cfa2a5a82eced114ca3b647708e8ba09e2a42768ced11d163a24518905d1d8e286a745ca471d1228ac5108a23148a28e44698a369d13417450b8a151d2a417e76189faa0bb3b0c7628a009d873b0c82e905f1d123a2c82d8e92a0bf39ec4e7505da086277a82dd05b1112267423d899ea0b72674804899ea0b32d547348b56a0af2e3c7338b90a0ab2e743538b9ea0a7314c3bc8c50a04b40944498cb70ff232d2812ccb51fd232da7b1cf6319c2406c66f4f6391263d8c670902519bd3d8e7b188989d7f34047388d02a0a334247398d0a9d8f3b145028ec720863a444f14ec59d8a414473d8ebea0a3410c4f04e7b939239ec443807f1395413e543904f150e223c29c8a88a09f222c5448157112d41365c086811705412e44982f51e21412628886390bd9411e446819f00923c0a822cb0b045e2c32821c9d9094e276a820ca371472137426d8e569e4f144431c8f269e9f2264414882b0e2a3d3a81fc88d031a35ec0c8503d88ce1dac7af503b9cc6395281cc2ff04ba0cda81bc5f70bea3be281acc9906f2326a819c89505ee0d8c1a8503199320da464d502fa056183c7a0502d911a3f8c70a8576a05718443098ef8a053356c6af81e2a04f35b46b381e2a04b1004811d01b112540861f68898a03f1534445501d8a72223a80dc83b080a226280cc1bf0382394280bc8370f0a20aa80ac62f046e222a809c67f0e7d40464458151201f222c08b819b03094036205821903c9402e268823b0175402623e80571119401e44983a905fe0cb2802c35f06c23952801c31506263942800c3a5075a228a7ffc6f50dfe395a7fec8910cce1d9c38388371ff71c844484ff987fa0bf41f94ff78f62224a720c73f1c821cd27fac2171ca93fce03e80b69fe332643ed8c9a9fdf24843b14fed83c623040f34feb881e09843d4832e9fd30eac44b4fe782323ce27f2c28907353f8e2ba888c9fc3225c1ce88fb072d3f7e449836102320cca7eec35711be0d427edc0e31cae399c7784fd991220b74203826105853f5e2cf859b11493f562ce85a311493c9638b8f249fa71a7c7294f6399be33847b1883f11213f463ac87531cad3f3e46e81929f9b181c4524fcb9e8e208a7e4cac315b13f1e585821b16193ec644a850f1f613f1607088889f87225c18383b71f4d3f0639488909f7f19fc4048f349f0b0bdc7c24fbd912e0c1c7ddc3b91f4d3ee639f89190e793ede28585e49f6b0dfc4514fb3911a3d1446f8f029f6322544288efb1e971f3449f87d09ef33de44454e0d9c1a3d2a7d7c88b1eb23de42f64fad8a6a3eae27884e89f53225c1ca890307313df644b83b71ef93e9e1ca88969f4b22544278efb0f993e8e6648e6d199539066fe8e409f430bf41f84f9f9932326c3f087e31cad3e764448f9b8482038a7ccc0e311113e5e44488c701b93d2601a8f489e873d0c44b4f9597ee302a7c9cc5d1cd6317a7c4cceb1f113e4647f83ee9f1f0bf41f44f8d878a09ca7c5c4bd111d3d6e7ad8cf49f133d6c6794f6f9ede22427c3c2f71e5d3e161fe83f09f070fc447783e69f031f3c44a4f7f9c7638fc35a4f7b84c23dea7bec2f507293dee33588929c37222c2a68e1b0a953dde7bb888a9ef3388470e85489eb33d644454f779c46387c2a44f758806070c1f64f738b5a13a2797c899083a3cba7a9c8591ea53dc67b588969edf0b2447b82ca9edb395c77c86990cb21aea7b5c88d077e3c0a7b4c5830b0e22927b2ce6d1ec93d9e64c836319353d961d1835b075e0f227b1ccdf081e33827b0c6db122a1b627afc6b712821ad27aec75511493d6e6778e6f19e13d667098e150a913d5e2e085bf1ca53d5677d88229ea714442f24f478e263d1a7a8c70b1e16214c71985eb1c2e395a7a7c5bd0b76394a78ece8103fe3c727a6c69b1e553d2e704854a9e933c5c4474f478e22394a7a2c19711193d0e3fb87fd11260bf41cb4f418dc21b8c4524f3f9116152c49785489e7b211c42688a49e7719dc3684f39866223dc1994f2f9132070c7974e419c82395a79bc1350772066279ac6d312821b4278ac7f70ffa3c544494f338cce20dc3d84f318cbe1ada797c3ff07dd3cb644a8efb1d553cae38587730ec53ca62db861c9e4f16dc42885e49e4b1c547294f238b6e2262790ce6f08593c7e09084fd11253c762db8f0a9e370fac44c4f199cde0b742164f17897a221a757c4a71d5d3c5617a839a9e27395c77c86710db13c46449832d066a36141af8e549e1f223409a83b91d353c3644584650b0a154a719c7351c661cea785c8530bc93c2609a834c9e0f19ec39a4f059012202c781c19111193c0643388350ff621da77fc60d1df13bf636a893f0db13bee3c887931ca53be637286df1cad3bde23286e50d753bd6286879309d13bce446857d125615da778c0e501ce3952777c8910e4238e43924eed855e0ab47284eeb9a22348274fce9f16dd3ba674f8b6c9dcf3a7c5b54ee59d3e2da2771ce9f16cd39e673c8a849dc339e45414edf9cf2)) (q (ReplayFast.packedGroup 6 0x41745674ec3944e3b6a768ced11d8627f2768c9f914253bae67c8eea9d9f33dc7754ed999f233f2770ccf719f945768ae8ab89d17457455b505da2ba417455d4edd9dba2a7a8aed15d1d163b8476c8ecf1da2299a8aecedd1545456e76e8aa09dd733ec7754f5b99da3d6a7b1ccdd1ec5456666d8f62a0f7336483d515799ae41ea7d1ccb31f4545566588fa2a0b732bc82d5053995a416a75dccab1d7539fe6278e7e9d7b313475e4f9398963e4c8298c569f273e4c6315153982245465fe914f97da45365eb906b9782413682a8bac9d9b2dfc7664ed596fa3b5276bcb7b1dad415e5bb8edea0ab3b8c82a905716ea41345c25057a0ae2e4a82ad05517413a7e5a28e9e9dd32d0c7744ee796823b9a82ccb3d1dc93b8e8a58ee320b22cec8358b4aa0b341645ac514b964a4526587914795f24516572914395ae45065608ecb955a3b4e8278a989db728f4821504fa04a413c76d8ed314be28ec765504fa09e2a2a812ca251d7f27e45074ec1931e3b02828c98d1d813bae77590511d7e341a828d0511a1d3bae77590251d7e3412812d0511a193e8e7d18cc7204a32f27d1cfa319a1416e82d8cc5204a32ea82dcfa3199d3aee75d8cc3204a32e275dcfa3199939fe73f905318b539fe7c98c669d7b3af48298c589d7b3e4c6324e7b9cf6414c62a4e7b9f263182766cecd1cf641345c64e7ba0ae2e6a766d05517513b5676a8ecd209a2e2a766d05717313b5682a8ba69daf3b5c76a904d17113b5682b8b969daf41545d24edf9dbe3b5c8268b869daf415c5ca4edfa0aa2e8a74fce9f1dbe41ac5a94edfa0b22d82774cee91dbe41ac5a84edfa0b22d7a773cee71dbe41ac5a74edfa0b22d72772cee51dbe41ac5a64edfa0b22d6a76ecedd1dbe3b3c5318ed69dbb413c5475043a0863b7476a8ecd14c1410e8278a8c9d833b048218e7b1d7a39fc75d905aa27f11a483c8886a27b0c3444a83030f16224a89dccbf20c633027edc4a51112129c2508fda9d230ffc208840d1d2144e672e8159025e042289bce5f0d4619e432b51359cb601cc0365133898a223a898ce5d05f6044c0844f7f9cb60294044806c9f4322641fe8fa09f5739747d54fe791260d847f35017a02e2262752cea511153a8e7338ea29d13226441c878d10493bd672e8ef49c7f38ec71f8e891efd44be4448d551a96038a896c88b030223540c14e0d9c1a222a7cbcf971f893ce679c8892a257398c05151298aee2232893c57d111944961f78898a2470f9c44c512187e2226288fc34d11294476734864ea23715e444651198af6223288bc553111544561628890a227397c32b51119cda205a887c7b3112544363e58894a2171f4c44a51098f9a2252737ce6f10c9441e7338696a20b1f2444a51038fa22252880ce71086943fe05d8886a1fb1c9c44850fb8e46224275cce811d7143e672f8258a1ef1c944484e6b9cd61e0a87ac32d112543ce72e8108a1e30b0c44850ef858e2242876c2c9112143ae1668890a1d3399429750e79cb601b2872c0b5110d438e05f8886a1c302dc44350df8172221a86ec0bd110d436e72c8032a1b3064c44650d7866a224a86ac3311125434e1978892a1a30ccc44950cf869e2252866c3571129432e1aa8894a1930d4c44a50c79cca0532862ce6d0791430e0c7888ca183061c44550bf8302222a85ece6100d142ee0be888aa173060c44550b7830a222a85ac39d112d42ce1cb8896a1630e6c44b50af9cba13a2856c39f112d42ae3da8892a1531edc44950a78a9e222a852c5491115428e2a8888aa143152c445509f8f72224a84ece7110ed426e41488989ce739cc43c50999046226284bc61d111d42563d78892a12720ac44c5091904e2262847c8251131423606d8888a1170364444508787d22262844c4d711113a36739843ea0bf0d941b588a29d13250c35d5079807611b44454ecf9d9e41e45208a43147228dc74b8e8920f2290474b8a371472290c26c8a23144e284482f8e8713ed3a2644380ed111228845138a1120be131c4fb5079a0f23a245118a211d1a3a24510908920f2421c82f8a1313f23b048218e7b1d7a39fc82d8ebb131a22e44c750899d12288483c8887141a2844843905e9d1b282c5088e8d20bd421e05489f6a10b308c7e88c24a10705fc4455081850a0a1c728507f911a05640978e9aa0fb2234094819b1e893cde55e8589157d3cce79988929a9b0c047284d579aae353479b502d81be2222753c88d0b023a9a779c88d1de640b42c28e56a0b7416c4d04e899d1228aa7b1cf6319c941ee7b18ce2a0f33a245164e7b9cf62732821d04313b941de0f288db03d141d658585fb161941ce6118749184941c65858601161941be35f86bd0fee11ac445803b110d41b62c881bd1cae399c72a506b96923a645a3506996322c2c4798b0ca0cf2f4c3738bd4a0cb221c05b88cb0169418e40583bb1129418609a8354a013402423d88889d271b6477e868106a53b260ca888c9bc33a6431c863b111a22241e180551d353a56098863911193a0e3a2874311493a46413870511213a3e1df815107413a664478e99048a190c4464e998c8a22227c1cf8311313b1644685111fc53b1e78f8fec9cef0b643a488909d0b0d4444a4f1f823e3c7c4454eb3912a0d541a68da30d023aca73cc5090bea17a273ecbd305562f5282ed05d1cfa) (ReplayFast.packedGroup 6 0x47e444952bf8cb219bc88952bd947203b451b4e359c6a440a95dc65f1fed4ae626084c31ca54ade05780ad22294ad602892ae9c5f38e4717873ea567214c42e9120a56338f4718873ea55f00dc86d52ad89de4282905c49f24154aae7a4804521b54aa61dc83a0a54f19fc3ea52a38ff24a8a952c88b0fee13ec79f52a39fd2224a950c25d253d38de35c8e370d6d4a7e13490f8a53b36b416f8e549c6b38d488250b3875242ca910cef92442395a94dcd891ca94a6644685810a0a3aa294bcef91cae199435f523da47a1afa94ac2a51ca94a4e445858109ea3a944899116a5230e8c451528f8b02395a912c735244a1cfc6fe8e56a51b214c945c4a50e694a266499189242e4a1e6508ca31ece321c646526580fa4992942cc8d19394a0e55e81b1157d4a0674085eca4ff2c2c3028b0ca4fb3cdc5559152a08704ac8654e97982e30aa768ced11d2e410a93dd05120f23b0293ccbb3178d49de55e8599157d49d664c87ed1935353e87f8d4f21c149ce55e81a3157d47d64458e55238200e48fa4e6b9cd62292938d215112549be44a8e8511f2432a936c88b09ea1664851523f98f63232762c88d1d8a144491f526b957a164455f526995c62baa710c88d0a0a446471085eea4cf223428285ed1c424462932c11d03c1498e0738888a4c32c2c3048b0ca4bf381c6ff90f69ff704748684e178bd6385c2f24e019f8238047fd525d8cba444a92dc0872255496636a893d0dad495e55e858b157d495602490c2a4a722546448f67230632446509216a4a32dc47bd8b72a49f0974728524d9de24372925cc45237a311a924cb710cd22dca923c4a10e76381c2f5521586ba4852922c73f1bfa1cd2921c501248313ac857523f9bd64462918c5f3246148f648986bca3ef17d48fb523b8072395291cca39146e03d407c8e54a46f42bc7295235835e4312919d01d111548c62fc88a4a45f306c617522d80de439a915cc2f187948a62518e52a44f0edc85652258ce21cfc71e86daa4473be472b86710db5488633286ba9bdf42846f790a2a43f248c80f521d98fe486e6488ca0a43339dc72a5217a316414c7ad91571dc23e24767521586b6228a909c5f71cad48269048894a4232bac57f51d3a3a6225a907c6a91ec1483623c8fbea41717dc2f5520986b60ed486552078bee12842f54df588ca1ae46fa901e9c3314142fa85ec9c4b389470c85ec9be31adc6f886bea40b225c1d48fe0a407100c8434e8f87523a3a900c3b1074642b2811c41120453ade44991d71d6d47fe0fa81f91d3547f683183bf0da147ee3319136a3f313e43f69094a3ef14242f651f5911642fc46b90c09f7705447dd51b59df2180c8da51f381fa03ec45151f18a7a14ec72951efa3a6223429f90b2a3db054c7284f4b9e9622528f5cfbd111947a629b85351ca5479e01b8ff2a3cb04448f1c13121e5478629a8faaa3bf395c77c86730db53ade449909f2152199427c8e569c7742a471d8ff6a3ab22448ea8eb6a3bb1e1c3c48e52a3b7197c88951d98bde24b42f5501ba0360ff48484d559aa2355486e51d78fae1f6472b51d5810239d673a88869f9f22347e78f02a3a742cc47390ac9a9b0bfc6a64ff3910e08d47f951d190a222527c2cf851131473e08c90b6a39b226420181c920413dd67ba8898a39707340e58e50a39322641ff81c5210d471e12e90f8a38b04bc87951c386220c3c72851c18336067c72a51bf80fa44527eecfdd1129406e80d840f112546f6172876f112146ee488888720f21db43b390e1237301f444851b78f1a1e3c72951b59e8217f477c51b38f1a46c633b9112a35f071c08881e0a35b22443b38ffaa357223c2998623212d46a6265888ea34f151c2a290969e0308b40ef4e718ed239c43188f00a34b221c87188c321bd468e03d90fea34331e4647519f98f2322a73dcc6d189239ea8cecc271871466e5ff8c18a3332ffc609519797b22fba8a1cbaf1785415e5d78bc8a0b3416482b514b96222c9a772cb1116593b8e8a08afa9dbf2b9c57d514995ce2c02765cecb15b1413e8278ab4a09b2a6c55a514fa09e2aba8a9ca9b155d45468a89153185145468a69151182945368a6914f18014536835914d17e141ae82a906b17b5415682a904d1789415682a91491dbe3b8c5bc5055a0aa2ec28a4d1491dca452c59f5149a28e45245945147a28a451c5895145a282451457e5141a282450c57451419d96450456d4ecb9da63b2c56251959a6234cc73088891de2012c7e2828f00d13b4e8278ed31561378e72d8d291dda378a827cedb209e2a7278acf15112d464e3bf82eaa0db162c0dc906c9ee714ec3c48e5d0a1a13cc7b94fb19b9e372c7d84fad9cba1e3c2df8fac9e3b129c74c8f1ca323192c242518f90be14628c6c8730b4d3d8e439849c9d7f0bbc046502585de0102761c433007d3b467688ec2a0873b445139043204a28fa76dced11db63afc5144fa39f463d8a8aad1551ec545667d19158a31745548ac5189992e329a8c3cc95194d461664b8ca4a3073254652518198e632128bfcc73190545f66208e7ea2f7308461a5179983e30d28bbcc21186545d660f8c32a2e72fdc6065171979e2f928b7cbd117c945b65e88be6a2d73b345dd4e9f96663a7a8b4cb351d3d459e5848b1ca2cb2c1c58e516396122c7a8b0cae115e5417682e8ad0a2bf))) (q (q (ReplayFast.packedGroup 6 0x3a64903889523ee3bec95f5365a6ca35bc08a936311254d9644790f303c2214c80a85b70d4e3a043858e5d111e132c2648e5326ca425c299888d0262225477d867b1e8e444c9bc9108a6f71e349b353638e16132c2648e53251219ec9b14fa5911e18e42db9096a6cb39747298e811d2a4d9444a8fa51df63d1c88993798f3e224c13090f4a57f4afc72b53779aa24d2a998cda71b4236b499890d7223e20e47a35375911e18e48d55373911a436445d8ec8a35f223c92685b1235e0434879524d821a43cc6be81e29ae7223c6b9924d111e044425e9359111e16c48799349235e43d499982bb26d949369b584bd110d35ce44784bd099a1314443888926d6044487993491ae643d486888b70576369c6bf924ca6e31314447536f9d32411a9b6c4cd24c643da9b5c1111ae308d40f05353a6a6222c0a990b0a6a7223c25e88870b6e4d4c311935d1ae242c29a9c88f099639742648e53097a131426693530e16425c74c936b2162056499a888ca6d74dac8db936526cd4dae44488870e16224c08a81e303c243d48688d910576369c6c58e551de21dcc86e8d491d423e646d784a7242a22544278f06a6d3045487a53678d3e476a9b2c67b0cfa225474a911ea6c719f488f5353a03a42c26bdc2a9114535ce6b98d6f260642dc6bd9332a6bb08ec0f04f3fa0f23cfa9b0d33b111e21c42178431079e0f6c1f083df07164d84879888f0996132472e8e53022a4d74449534d894e3f129aec70b26b94d8672e888f1ade4d849a6888b26a64d5c7a6536183c607846de8d7d1b224cb425e84cd098a132c26488871112394c9ae88930746228c9908daf1b620b4486e8e551a923f1478e8ea0a6bf202475550138ee6404a9aec65f0d3e46ca9adc67b0cfa433295dc8931ca646dc95d53599e2e223a9abc76d0ece44529aac4cb09923f4a9a9cf7b0e16223c2d88e5d266a22340988895099613249a8ce531df619ec34f9112a69f12f42668d54a66b4cd444753339ade39546d38dad2692434a8d7c88f02464cd4446534d8752224c447811121e6214c9a685b1235e08d4999534d8e1604449a68e81111e20e4416878d0f0a225474a8133026217b4785888d0b8e128c8f89096a69b078411a88870ed63d329a5c4bd099a498c87151d1826247429a4ce811072223c2d8870b10a620b43c288951d2a04cc78584a3235246da86fc625099a498c86f5347894647c29a2c0492687090474d5341a3d2425a99fc53321454cf62628888a677223c438807d110e1dac7a653398f0a4cde427882ca4c712f42629263110d4cd631c91aaa1bf221c3118629111600e486f5333897a221a998cda11b5a435c3c290cca65f049c0a990f29abb3a846ae908aa65b132c792532b8152131c4444f47909e3d1c4165329a0ce2f72993c6bf1be238f472b5325957a2afc0dc81bd1ca94c8e0f08d8303c94c8607480eb114547366d68e549f1f22641fe8f8e9eab22644288f54a63f226498f8315239a400a98fc8990806449489081c51dd9473677691cca63b0b9434d8feea6373b4476d92bd14414c6620191149cf71db43bf87629d972234095819b21b1453e4909096a51346dc8ed505d9ef64174889513b897a223a90bd21722764a2290bc8932276324c8c492e9242d49ee8288aa9110e49ec506914f111a3f249658eca9dbb4144555888d11162a5c9398edd15662b1a929d13b24a545f689d9216a2ab44ec8aa524ba49645f2928d251249639ea75dd13b1d753e4e9258f92a2b741448ad5059a492416276bd2491dad451e8288ec1228e2cb276ad2491da945ae924916a9d1741447455317a0a23b72827cec120a2413a8aed05122b94536760924920a245346095055a0a2492476090549dc741447608ee2a28b41447609144a0d73b04828924920d62fba98acec120a2453a989cec120a2451c5935311a0a23b047654ed3a0a23b047694edba0a23b0476d4ed1a0a23b047685141a0a23b048a08b00a2c3457c8b0518ba276462a7d1d13b1f45456689d9158a0b744ec82d5053a276414a8c0d251230145fe928917e9d7b492c75e4e7fa496310c73f530fa4a231ba986d25118e13dee3348f7b11214c2e44380e70072438a984c13321e54c1e4498e55200a4c1612f90d2a607420c6a890b6a603202c7d350f7a1ba22dc87f525d8cf2497287dd0fb127243da97fc3b902623a6a97ecda71ca94bee4459117124a407a97cd0c311ce3d1297bc897077e056c7d352f5961608b458652f384d61cfa978c89100fa103487852ef913216dc4299098a5db28e426c8a36a5d73c7c27d81e8a5d332846518ff119123232973cc992586326a972cec120a23b4c7e48ecb1e6e2aaa971c88721be230486e52e1826a3b22932c40d24c94b7e5e38bab17654b7689d8c93250e46248ac905325b73d6c96cd1571f124b4296bc5e71266179282ec6990d3a394a967c7db06e6225296ac62b00fa221a8afd05122be4b5455492d3259e417296ace8b20b94b4e9398a94a4a3225c634913d18d5414652d8f1f14b944ee89d88969d833b0493d888708d64142924d24924a22242925cc47188a492c3b88886a5a333fc77552cf9dba4572966c3b707414b2e79b8a96a5930edc88f52c7911600dc1d4811d210538c67188e3d0e794b160238f4921b54b0e3f687eb1cad4b0617082e31145473e0cd91cea3f3) (ReplayFast.packedGroup 6 0x480a913c307244d4ad60aa92b4a82b4e246f150a99126443c49d90a8a82706840ce88a29ac7358c6b493cf225550466038ca11836324461793df2705503e54b904d11162b1c56492731552454aa06d07318553d763a68f5ca817222c2c084f72145502603e81e0a80f2c2c1148b0ca80b4c8c72a5163908239ba8b3d16722c62c2c5868b0311e62bda76bc89310723fda986cbd30dfa2f52956d2af1116396486d8e5320f24ab27f4cfe91125492e925930c9cff39fc986517f9cfe45fa773cee71dad3a2e7458acaa3034574566530da61a4602766d30d19013b5676a92491d9a2ef2a01ced51771500676a8bb69d7b30fc75e53ff846e222c11d8633110d4f7669593dca4b734dc92d53fd910e039c9c490dc9adf1c1c6b753fb912210348df514fa29e223a997c10b265d473e8e7888aa56b029c95a52ff82b24bfa9c7c2f9254147ee3c391faa3d714cc80e91ea9f773eec44b51efa3de225a8d9c711236547960a791e4a0c3225420e90609bc7348c6f153e1850a4f829bdc71526f540c664c8c9b20624e3a9b0c38326c1478e18591e2a1f743ec44852f9a5f222329fcc5ad09de14d4857504da2b641328d1d1a3110d4fde444808720594fd672e8e50a7e7213c84953f1907a42429f7c85321214fb62d8908ea7d7226480190869adf21bc6b753e988c61af29f3d00321f14f9633f8894a7c70c1c44a53e186124a7a9efcc3d1d794f768e1929ea24f13cc8575109912a1f5c33a9108a237161488d4df39be637a48934fe9a1a6435c78f8fe921413a1e1df90b0a6574cac7438886a7b7222481688bb1f894f66925917ea7af41e487153d59fe222529e9ced326223f249398aa8a7874f0c8398890a7a3222481688bd1f314f3e6ad8d5f03c946468c888129f2730ac987d30f18763e4a9e6cabd1faa2afa9e5cabd03662afa6b4cd671ada07926b1cd631ad20792947c585251d4f262da85b31ca54f1e7118e56a78b34dc69a8d2f1fea496a9e1cc2305be3092974cd371a6a28e451b923901de221c9768888a5a3224c63a8c7b192646248c58f5b25a23e248ab92e920a54ed66b193b4a783397c8f4522b983648ac75e53bf9ece3e7c44a53bd97a61b9c5ea53bb9c363be29dccbd311fa2f528ced19d24a14b6644785330c72425a8d0cc7d19264b748c48c75231646847ad8ca320a64b627e9c6a11fa54ede63b8c7aa76b35a40f153b390e2223a9d8c88f1236425a9d7c5eb125217a29d6c89506c204b493750f7a1ee221a9d5c1e11aca079a9d4cc23253a30929d3caf720ea4e9657f8b14a747103403e81eaa637221c506931aa43b414c986921ca7433284829539f923a3caa9cec039033e06229cdc91d0ec5496e778925a9feb08547fa5399a23e368c86553978e121c347294e959d2a37829cacb0b161a41c430588a4a727223c2648e52a097224c206825f2095417e07480eb20be3bc2948c3a7252141a658d906915ee2bfa80bc84f202d4e4693f92611cad4e3e1b788a2a71b13144474fb59932326c81a8fb4a7170e2c1c28f02a66f3bec99b51b99e2e1d9c8dc5389814a029c728536186c60e0444a8e550fc24d829c3cc2f19424e1661e8c911d7a4e0e9868c7ea7030efc74d509d8c4e1fd484e537f8ece46e495f537d80fa3ff29bcc8950772447a996c8950772432a99dc3710fb622527a3cf4726764cb27a3c88f097a221a8d6c3a9111538b626584c91ca536c6448825f26e94ac69588f60a677208440d933b1cba223c1e783df1b6213244474db1899636c47298e2d235a4afc3b98feea35b01f473a91aca11b422c465908ca6c7129c39a51e382b2478a95fc76d0ece43b29acc4cb111d4d263b98734a65b0f7c99d888f1cba4cb426584c91ca60f3c6d88f30a66716dc9bbc85310593cc63518677222536c62658e5d0992394c25e88871ef619749bac89121d6230c877524d84be3952794c63b0bc940560258f969ceb01fc73a51afa586398472a4d6f8b6220f44165345a68a2232944c5b710a220b292ec04b1f894d4e098911ea677223c99d887111221d9c7a653619cc2395a99dc88f10e210bc21883cf07b60f541f083df26764d849a98391111e132c72e84c91ca61314444932d24ba4a246b7869f235e1a7c32f91b2a35f43d48688f7b0676225477d8db8a513223c2658e5d0992394c34f932d21e64a2444784cb1cba1324729869f098a222426684bd265a498c8d7888f0222222c2999014a35f4d2c9858d4f1a92222c73d8533235e3a8474c8f28a51304444459289249a16c49ba52899caa369c6d08dad1d0a435c33d92889b7319ec889525d9cba394c34f888d07660ee444a86791df64dec92e905d21ae445487a8dad1b7236c46b78d85114639540d58f30a663012497c5015911e40547d253719cf2395a798c88d009208fc7a24d73907220b29a9d3612676223c438842f08620f3c1ed83d507c24d4c1c98d72a35f132c72e84c91ca612f444384cd0c5e46bc9a58d4f112641e43b687f71e6146be311811526b94d963b98fbe9ae735cc44593530d4e397444793650e16222c8d786a7111e16c49b8888f111646bc72e8d6f2662223c44585b126694cc60ee85b1098a132c444933126e64ddc72a5371a1e64dc442993332692222473090f505764d6425e80e7099a132c264934f21ba352499a8e5d1ca622347818fcf0262)) (q (ReplayFast.packedGroup 6 0x4c3437c88a4aa4f41ec7c45525976a2f1aa91cc172a432f74a718c02aa3f49247339390a99f2bb4a675387a70e45f2a86d38319aa5432a8ecee715da2caca67caf7274e2bfca67551b980631eca8ccc171f25545e41b882caa2b2cac77355139f922bb457f551180e2439aa87cff503d55436648950b9942542682992da9aa7222c0cf8d532259541e8c193832437486c8be550587020e0c72a550388c61ae2a80cc992586326aa7fc58109ee429aa26d44d111942fe11990bea24f143c893502f847e3a828e2c1cb238940ae815902ea9fb225428487e3221953ee99093d0a9f3397c71654f79de24f429b4c89307fe4da2a69d4d3112553d620a94f387f244928cbd143232d42368468888a2a3225433a9150a9e3190473954ef911e16dc96c54ed822a43caa75c5bb29d3142c85750519f2a414286ad0d511253bce753888d1cae11bc77951518fc24432828d17527b146c633091b09d8304bc72854598e0a5162a10c1112841492658594b91619494644a91d722163d2c33985091cad45768eb8f4aa4bf398c72b50c7825a431a777ceef24be395aa6ccf4929b14f4e3ee87df1149519e3768e56a4a73b1472b512191320fd42099120a91b17dc2fa92310dd6395aa2dc895190e3234a2d5157a2ae3e22a56c6771ec152dea5b94aca97b52f4a465217a97a3b3490b925328cd5286a5b94a127a54686a5e91a0a97752eca5094b722ba49449248ec120a2454461c4e9fa97652f474f52d1a97a4b42a73d4bd242d4b76a5e92dca4f75284a5b927aa5cb52dca5092e4a9cb52f4929517da97a45f28cbd4bb232d451ea5094b7228d45cea5d91729f2b52ec7ca504fa942413a8a6d4bb294252dc8ae914c9dc75284a5b8ee2a28b5284a5b9144a62b528498a5313a94252dc9895311a94252dc9884ed3a9423b4a768d4a11da13f26a5b8fc8a28352dca509140a2c352dc8b0515fa96e457c5708af49eb752f47ad4f89a97a3e22a71d4bb17e55386a5b8adea9bf52dc56e54dda9762fd2a6dc11d07fe0cda77fc67f221540be8178eff1e81536602190daa9af226489088f1210d484e2fa9212a9ab044c87954d3823a0ffc87a506b824a43ca82ad4b72976528482a9197277241aa96dd4bd22b24b6aa68cfc715ed4b0ea378e63258539a673488a2a99f2c5c5718edea8e351c4a66c83700fa2242a65d4b729424c547e492d32621532611288a29dcb3b9477353ed913220e49f65473822a51caa63cdad298b362c72a54c386460c9c88a54c191321c1c9f854bf823a51ca9dcd3b9177d52f6673885d19d152ee5f4870f17d541a65829068a97308b41148e54a38b044c8e254b795a62b54a5ac5b9111d435686b88db21a93ba66158ee8a9674e0c64854b18d461a9472951ed82aa47b2a57d14b20b152b6a508f3711164c9497493d2a9570ffc0f354a985fa0ffc7fd54a7a942222451192bd1da5529639c89450e6d528e729939722254c6e08a91389db7528476d931aa9434cac4fb549fa8022f2aa4ec3fd05fa3e3c4789120a43b4f7c90e4ffb91260ea47fd549b8b5a16bc72952ed8236078a76dcedb1da24bb4511549991221d9c7e050bba52242b26a5c88b0072352c85d54979126395412f8f10a92b221c0739488a8233b9c58a8b2a9dd34c3c63d548fa91e4262875c11321e9359e88a8d6721d544c609991309dcf45747734e9fa2ba459c5828e9f163245ac59791711dd23e54a00917517964f645f0918317ea50448be5059a2ba4162a49d15d1dd145a68ae9168a923457474f5055a2ba4152835d15d20d5523e49a9092a91b321c44a8ecd1922485c8c48c7b22fa31dc7f88ca0a9170fdc1fd9412a2030fec8805489910e00e48d25487912e0c1c85853778e164ddaa42c89705ea520e1d490b0a903082c1028e9aa8ff04d41ac547d8a1e3a042859379111938de95183a91c6e51ee233888aa8f32264437870b213151de449811b06c24342934cb1920d241d493454759cc24012a39c40d03c151c6811883903c151be99d92cf1ca944f689e8896a2372234239911a9c43388448c9266a8db18e49e48e530a1617baa35cabd0b422afaa34cbd30dde2f52a33cc7518f546be96791aea78f37bc9e390a2a8cb1a9423b86d0a8c722548828949221951863b3869b1fdd517e2d4888f12424cd2a2ecc87067a3222a2dcc9d193e3fc463b919ea52b326464d87e326c139f65e98bd51cfa4a52a2cc8372671515e44b922711ca3f0aa2ac2ad11221c3c3b387730d363fbc4475453a22e514648990a2a89f188431688a4a89b11cc2c29128a897399c72b51afa67646baa24c89525920edca23cd7f219951166c290d6a88721bc7ab9338a78b01e49e252c9a5922252a20cdcb1b9e14c4278850b284950fe3c78faaa87b21bc944543b912a04d49bc54398432084c45154379d024de2a1ac08727a150ce30f8637212d3ffe5e98fff17a950c6a1690aea85f143c857542ba8562252a16ce810a16143c44688950786447aa15c3c31e1150a681183fd2135457659c93ff166d46068c0915d284e2aca8aed15d1595509e55e8abf155623ac554536199324d8464d5425a36e48daa11d023106e43b26c8c1e11b22078aa10c1bf06164c22a0fc07d046a0784a0ec8ed03bd506e35d91bb0d7d50663b3876d257e369c88a541784ca43e2784c895083a3c22901c8991dda) (q (ReplayFast.packedGroup 6 0x586eb0281deac333c7c2c49452ac2f0904787548382a2520a942c89519123d9c9425615a5224342b09d2a3215957960ad95e4ac234a8c858560f9afe36249b9560d9d0215a474d560b8c464d72b04d45f1555581e311914eac0b08ac1138e54a05f0d9c1b6902ea3cb07148f25603a4fa4b4c82056018c6a425aaffcca920a557f6095932cabf704ac0d492f89d5b179c49b85e8a27f44fc7565135839244d2afcc07921c557de26584c92b51358e03c8d62abeb07140e49080abe74ffc31590e0a74b2bac9d29514a4fb4134820927d29bd57c677d8db8a0b3222481f9058abdf1d9c7e99536abdb224c08d8fed1b164342a76c159038a04c4a764da59b3e369414f543591120394a1a55eb912a04ac1b0926eab4716dc8db95a2abc70854af152418a064902af4d01d1f4d579e1df92f71f4e57960ac8e50abc7046c7f655e1834a06ac72a53f7911203949fb55df923e425aaeecb152925576e302944b2971576676f8edb2a75575e01c80e7217957560e881db1e35560e7688edb1446560c5064f81a21624b47c0557790b255daaccd4012b31574e31a85eca983226443794c0a0c7418c44b55d1910e2834a5351f59a6234bc69991f4ab9f2f84a6e55cda6263b8c83a94aeab970bf490255c98f2e1ada881c88d112a144476285e5220617b2ae3c69b0d821afaae2cbbf20ce465a881cdfb2205570e93095c1a5ea41b2a46c6e9291956fe31c93ff1fff248484b4e7d9cfa398c7ff55bd89461d02addc4a50e7544a623991289c4b1dd442b86491ce538d699090fea207440c71a8e251cad56e61d4811d081a0cdaadbd3911cc24922775c8690c4e425a7adcf5b1dd556d639d893d0e7147f680491fca87b3beca1e55b3897a223a898c1cb22613f0631c85a91c3148363be920ca64f41d477251298b1e44a2700ce01264e3f02ad8d403179544b601c912caa9b55347ff55af839a3dfa92cd3ff2615440611e91009c3314142fa8e18a4473be4911847324b156b67b98e52a46f47c491b55ab923217baad4d1dd26ce394aa10c1532841541e9ec9506a363132c26491b72362394a767c4ed215d3bfe44a884f1dfd3b867708eceab4f2254288958aab4b141c88655a390de20dc9bb55a18466469270cc5ef123238629d3d3a72a29567e4829086ab3b08d40eb9064ab373b448a955999796565e5f094e0ab2b303c8cc5559aab2300aac9c40300fa07928f9ca3923e628daa79c41329e5564663e8c8d1946414c7d18f5b1dd6549c75d8c9d193e3d9c63a919eab1f2eac87e558d8ee65182ac5c89510b219fca3154cf95c62bac8a494ceab13307461755878d023f7287ed05720ce54f2989cae3228a52bca689312a9331d9ca4c891721f953265858b0d208a5322836d06d157945ce64c91af1935542682f8ea0a3133b349688c911ece32848c495089dab13e487454159a5234aca0a54419ba616eca205169a2d23b52a48d4911da945ae8b4916a9db352448b54f5b9eb63b62770cf5b1dc15376a6e9172ab0b537460454e1a9ba301a745ce8b29c146068c094e0a9272cc4a4954df9592537aab1d5631125510e38594429fd355447f4556daada226282ec4c5111d53fea7f888aa3631c0c8d854f5a9ea2262a4ed49d1131489e9138896a7bb349c9ee536d897a4db4443525b9a6a496a825cd371a66412a6e8cdd11ba64172ac1c4b9111d471618291c4a24f1e2489354a9a952224aa2fd45f111d4cbe185932ea5ff4bfc44655818b661e2428791e09d631a0475854c79ada531aabfc03901ce067c02490bcaafb0dec1be8ef0a05f2224990902f114555ee2da84a30c723d4a80ac88901ce4052abcc403283d55de2878f28aaeb072403981e0aae701cc7bf53d3a7a6326a794c4a51e5155c61ff9086a1f3098c87c50599de23a82a88c0852a214c4e9899058aa6b54d464c555f90b218e4aaf54f190aa53c2ab7cb151dc93b9e6078c16a70f303c9c35147a28e3b9aab6c3fd1dda535aab5d1d7221555a628785ab0bd154be617952eaacf1b9423986dc9c47388c8865507a7be321c44a889318ea3fc4a83521ba306486aab1c89907fa535cab190f4aacb3f248a4556382263bb283dd05320f5558642c84a50c8e557e28892d6a17342dc45b90b89dbb3b74a6f540fa81e537aa71cbdf29c5557674c9096aab718e49d854e5a7065392aaccbb32a8d555e83a8b14aaab2234555927320a93e265118ed0a0f73e8c75d8f5b20f63b647c48eeaaaa7308c61555519126435c46b90d2aa9f3d0436a554d9cca39f28a5d14b20b13e7e64c8c9b1f3e0e0c1c0903aa38b053c8e2554b8482422aaa4c38121ad542e64892dd231231ec63b8ff12a15519e9ef938325b942fe0ce90bea96f3b346484eb5a0123ad28a5d5292295449e2d59126a4af282c54b92571f92399ca5b546997a62f54a349466aa772a5c445888d155649cca9d5329a652538aaa3cbc72a79533ea678fc716293a7e7e48e9eaa8b00e48605543836a228aaa0cb2f292554fe64c946f193552ae08e94aaa0832b1ca6f52579416221c54b888b1f92528492b9040a0db41b455f553d97ba538aa9dd1531f9154e60e281c91ca154de3bf8fee9d3f2bb474f5535aa0a326aa99c5090fb213e4a98c5f521d154be9ef9506a70f460c60d9386aa5b078c46a81e4aa573f2457655299f923b7a986cbd317aa) (ReplayFast.packedGroup 6 0x16c46948e5b014a48b403a8853282a56bc2538f272352225493796ab1126401401c80e729124ff4119969785c24852a24c88f0e165632b63c4c5111d5b0e7a38d7aac771dcc44785b1120e4ecc385963b2766241c218842f07c20f3cb54910f2d8a1dcc1ea870b2d865b1c44a8151111e16c4a2484c5111d5126a248e5d2d2e224c41c88532be220b2a24c88900aa225438583bf28921c2c2d89509271235ec72d88532d9639ec35386a12d565ae44495509898a2222a24d3891af6214ca0a84a70e6a1a04a2492c9219a3c74a84563b912220f4b1d88532b4220b43c795f0ab435ae444955f18f1a38b2b63c70b077e05447bd888f0b624ce444983a9098a2224b6385b12672224c1d483bf02a239743858fe509961324af88e2cad8f4e247f28fef0eda1d9c448825f2d8e5b2c6bd56c7a7120154427870b077e5b1cad084a72d921a7c6dc55a1a7124f6c075888f0b624ce444983a9109e5b1c7788d6f02322244868941506ee0df4ad056cb80ea505406590f6ab4356847284d7ba10235eab64c889111e5b2474c824125ae143c71656c99112054482c8ea11aba3c9c77881292c855b1e44787930f2238b28e7c151239d5b1644396c3897a223ab60c53f216148b6042922cad7f224c1d490eba1d6224ab55c839236e20b2ad1c4cb2b45568644380a7006e228c99095a0a21f223c88787072b19443e1ef83cf111e4ecc88756a987be0f3c44793b32d525aac887c8911e9a12f43b6888700fa4452b5cc3bf29054ce641c9338ad6b16c47298efb266e1734b5356abad565aa444883df079e0f5448393b32d6a5aa444893b32d7201f444356b58d36223cb5982bb2d6a1324887888ea4b7496c10e821f11455af62d88e53236e13cc91b53398e164ce2b5dd2a321615ad66b5939f265643da887c2bb04ba224c41c8d951ef616c472f84cb1c5a443c8db84f326da51bca218e84ad5f43647408fcf0c764b5ab55d6a911225aac03e888f097a221ab5cc76b1e995aaeb5483df079e0f849d996ab1122096ca9696b911125abcb5a888f1a5e5ab2b5ad6b51ca95aaeb559114ad7313144475679911a05441df9678ad6f412444a56b59ada5ace95f8f4cad63221c11a803920c95abe9918235110e1dac7a656ad897a4cac443823526464c2c72a56ab8eda3d32887c893099638b426491b709e6443a742cfdd1d0a22347409236ad53596c44756a78a1a48dab52c2351fea358c08b8feca0f7224c08e9006a8b7321c63e8c8d28b6328c83d566dacda2262b51d3b310de535a74ec88d077e0154b1f5671ace21bc474e56a1910e01ec17080f321c95a7e2d594e8ac07456c4468aab1566580ab4ecaeb160a49a2ad3c8951012569a6adcd5b1ac243ba6b2cd6d1aca43bab4dc58903522232b4cc88b075204748e081512171473e1d491cea18f401472a8ff5218d5a5e09894d49b1f402423c8d8eac371024b0d5695912a04ac9b98d892191555e76d915b1566410457691412aae533a85fd0bf1115556e8f8955aa5b7414c96d5693911614cc9495327911a3b249cc91c0a10f22641ff82f7210d3eee44b83091f754fa637293e8a28b451499353d3a7a63262aa5c8890112552a85cd0b911155a460398d70ad1f013c728568d84be4702b45c88914464af498a568991260bd48028ffa9e2b0ee478a562f9a9a58bab43c5ff23695a1644b82f5077242d2b14cbab2b894b6e8ac92db22ae21c4770545191163da42999117289e514288bc88b0a663da488b50c5855243128edc67923b54a0e1839378a1cf348c776807721cd56ee3bb95baa64b2af455f932511163cdc44692832c515a0e6bc8d8126e55a062db9098acff16dcb2a567d9132213ca3c567b8362407a963c88b046a4b1ab3cc19f009a3f3ab3bc81910363d2ab3ac889200a4854024823f01e23a82b39c7631dcb1a8c71654d1941a221c4448a23257a4c4a8c4cc89231222528a3d4b525b1533e76d915b156641048a98fc9299e2b8c8a2914729a23b9297dc46525f559c691886f31d3959be08a9080acdb107478d566ba00a59a613390cc9aff57946bf5663913220dcb315667abc6358a6b8c11d1ae15996a6482a12089598e8db908eacc30dd41bd9320acbf22247788e55010a4f42a22d44521e95976b0892aca4db49b4728565b8e0256326bfcd891afe0662b2cc2d7059d49b6a9c93892a213a96752926d1e05595e08d822903bd595644480552aba3a826c7cd8f1d35594e89a95e4aca3129ca52560d9d325832b27c0a721b53c0603c8f00ac9b070c57b564b9f2a45d2b22cd291a5a5912b24d2ff2711410ea9c9202a05f22548179042ac8f090c7465645862a579ab21c151238206626bdd2b51ca141165858b0d208a492411282a71af55906380958cac7f090483f563da51e15fab1dc6a70ece3fbab0fd3ff2c3d58e62c290a6a22f513c88b5637aa7255c2b1ac4b9141958ce28793f89b1f363c86c5631816658c26b1cff51ac6395298dc1bf263558c605881deac5f394480c931a9e67224c3fb84f10f1e3cca9f7c8990b6e4fbab16c895026a4cb2b15c1fd03e63fb2787d5e51ca2014c787562983523952b13c0f71ca958961b7836911454fc644c85b127e1588e0d288a2ac434c3ca918c2aac3f50749ae548582a2521280bc8990e0a405aa1cc8a3287208c40f2561d9b0a077a845d55d2115))))) (q (q (q (ReplayFast.packedGroup 6 0x10c448393b30b6e357c7a38da31b7a5854b5e8049205a43d47bd82bb04ba4d3c86e90791e923944a0a88532666129c78e9063077222549a88eaa9e3b3c7480e8773229e428439d863d0c6a1fec3f98e470e9e22926d1c3cf07be4afc9d98f4c9b77224c87a90d3222a0e8c6dd82e111455ab6449838b2d5a57929a8c50f26a13c769b98f1d1e0540b64468049098a4cac1c5838525220b846d7934f27b63a8478e9372ad7b224ca6390d321a2097c1c583851caa361cb5e56159b7a224c07380eb298e5852796cf7b0cba4dd26afc88f098a4cac1f083cf0e160f7c072902720524afc9ed869b2a6d577e44784c9111e3f7c44595df23d219dc9bd5449898a223a819c88d1cf654dc95f94191b7a36bc45183b31e0640fc9a78e54abbf223c2db94e9110e3f7c44587f7214241e47fb870b079e0f8444793b32bbe453c9958e992066039486e94491abe3cb48165033a29e223c9d9932b1fbe5a5ca748ff70e160f3c1ea83e1085e10c448390330992222c3fb90a108c2221c83c90a31b46223434f937b0d023e946c591db1fb9368e74c84c9111a38b4a128e812b02368ca3e8895265a0ce46c58e5500923cca819c1e310a635caa24c1e3107251227d2d37b0d021a7c4438fa5112a3f7482f90dd0eda1dcc7f74fa58cbe374c9a84f338362430ab4bd4e9110e3fdc7ef888b079e0f849d9935c9dff224c4438e511e923bfc9fe969721a14d76a2f935d29dd3bfe7a4804307160e24b275449a666223a6b9c5b11ae553a625e888eabe357c49ba8da105b236b4866884f20253cb63bf931c9daf0904a1a5229910e01ec69b888f0b621c2c7ef888b07be0f3c9d9931d21da48a49a053e587724f92af8cf7b04be57c476b4ff79fee1c2c7ef888b079e0f541f0890727663cb4a748d790236224c4478d852892223499695810b6e4ddc6c0810d1dfe223c265811b112635e46c28e5b00ee360c446932d0cfe5604ad44eff9ca2013caf290d920c60ee4887879f1dfd53a6a748f2d1e663fdc3858fdf11160f7c1e783e1111e4ecc7d2888700fa40cc3b984cb263a44546d385b710a648a49c493411cb6505491684a71caa1cec39a8e610cee3f4472991e92485512644794ef25aa360a914c853111e132c3b9870b1cba3d1c16f8fb90e7619dc9145341910e3bc44478773263a4e2472890dd21fe34ec7a493ff1caa358416f84c91f323ee474c8677268140ce7d2888700fa3ccc1ef83cf276643b43b68f4c9e7b3d249a54fa5897a223a6c1c88f0a66360c7d293ff0c4607928dfcef120155b1e25e888ea41335e46c092f8a9d313144474f2d911e13144444f339e66223c79684cb1ead3cce7998f2d8cee1c2c9d986a322261c7c7954f339fbe222c44784bd265613142648e2d23d242bc79986231ade17748a74f33a15e397444488871fee1c2c7ef888b079e0f541f0888f085e10c448393b31e66505442984a728fa1a047964f339ca23ccc9ff914f0c722234a1795e5009e22541dc960c9e67221c03e81e5264642bc74088891e66368c77890e321fe3d241708e552c0a088ca74942f114648244464da3a15e3a04a74942f28fa22346d1932c9fef3fdcb2d888e9e5b20b438e87389fef397c7ef888b07aa241c7fb881d1e5a365444784c91c5a47a4a3e90ae9e5b0f7c1e7888f097a221c79693b32d8d3cb603e91149fef3f7c4458ff70e160f7c1e7888f1e5a1dcc98e91be9e5b223c25e8886ad8f1db47a64ff79ef609747fb95f18fee224ab56c25d21e95b164468e5523825af66be93729fbf4ecc7ef93b3111e12f444383df079e5af4b6293b3111e12f4443807d046a131444483e1079e564c1ef8d6d2d5a50647a656bd80fa4afc7a64fdf91221d9c7a6558d870a4dca896d12d1ca9502611a9408ac7722348e08e5502564dcab54d0090da1443e26584c9226f3bec7298f25226d5b16b62910f1ef6223c2d896a907be0f849d9870b0ee6132cb1d888d02a2131444484bd26561324443958d1e9a1a6c448876d1fbe224c1d4825f2d7a223c9d984cb1fbe1c2c44793b3221e131444484bd265656344438f4d0eda224411a95f0ad7b22549a893371df63974b5e96c7112a19fc42790631e5a1b6c2818f3cad8f4dccb638e81009e01249fc8e51217248b481956c7912a213c9b98f031f9e3a0474c85cb0bd940ceb418e549e7b491477c56bd910e066c8e08ef12d6b01ec87b4fdf89921c2c2d888532d5558eeb1d913b2d8a223c26587730e16443c7bd85b1079e0f5448393b3098a56347a6869b0ed21d9444488910eda13249958fdf1ba614ec8a793ff0c3e5ad444a95f110725aac8db96bd09e621344238f3d1d023d043f78f610f763b5c34090329fbf4cac34d88871ef638b49a891b3112a224c1d4825f1fbe3bc403e90f6abe3221c1e7890711260ea412f8fdf1de2468caf8563b8c72223ab62d10f111e16c4b5483df07c25b14b1d888d2d8e2224a2488911e4e3a0478596a900ea01ecb614f0b9e1635ec7a388532a12080c9959434aa132224072888d2276223c2d8863925ae17b425385fb22560aec99590f69e4f0f5448393b3111e16c4b548431085e0f841ef96c52c76223438596c7111251244488f2723da35eca6a889326724b243408e5d26f638b29a8c70b26a13c2ea0a95af094e18e478555f19de25aa47a38e5527125222793d13b111e) (ReplayFast.packedGroup 6 0x10bc218890728c21cd4719873b0d02381c9bc879324823c7472b8f1f1d8e39846c88dbb04524932a9bc3e1111e12f444390332656378c25388530996396c38583d5120e394c3b995369c13383c7048f1ca37f223c81983df097a221c03a95af0b6e0f849958de3094e214c91684cb1cb61c2c7ef888b079e0f542178431120e4ecc8df93b3111e132c1f09033097a221c42983df00ea56bc3858e5b2656378c253922d098a0f3c1ea842f0862241c78f8ff71df622541dc8f4701d6032406580e7205e360c72a4f4789963bec44a85b72d56224c25e8887098a4cac7a385e903ba3a0470790ff265a3f4c1708e7b2ce946fe8df84cb0b6e5aac44984a71df647443bf873528ea1a04a1b85e8a3a3132c77d8895077216dcb558893094e12f444384c52656474444a80eb0192039c8179306a3a33d1c2f585e91d323a047509399009257f28dfcf1d266613bc2e48e530bd23a043b995379e0e1cd434093789b0750647a64f4789963bec2db96ab11261dcca3ac8950e6a38cc340921328ea3f72819c88f20663d1c6c180e5099612f499584c5099254dc8df888f0b623d1c69a81591a5a1c2c1f089072272478c87988951d02474477d943d1e3a35bc2e485e9094e4f6c3bf9228aa6f39747e9888f1e8e5b1c38583df079e0f84a9b5033911e40cc03e8f16aa6f46fc814902727b64afca9b51bf9e3e3fdc08a91b71125360e44784bd110d5b1e03d8f16a06740cc9d98fdf11161c2c44796c7110e0f7c1e783e10ee63d3498e941926564d76a77935d1b0646fa819c70b111e40cc3b99460a067223c819937b29d2223c70583b9112a1e443c98e2c9c171c2c9d9888f097a241c1ea83cf07be4deca748e0b2b1a224c88987731e9a132c98e84c928324cac88a8efb1b2e394469f93fd21ba0394afe5113a766241c218842f111e0f541e783df0e16444c9bd94e92892382cac68d6b097a224c3b98f4d09964c7426494192656445477d825d21624164192823f1dfd40ce25e88869e3309746ad4d6b9126579412e91150ee64c72ac6c88f0f1e1e347164e0b80fa3c5a6e8c07d1e2d4dee3b98f1f22261c2c1ef83cf07aa223c2178431120e132c25e932b098a1324443937b1ba2207c7058efb1c5a3f4c72f8e2b1fde3944027958d00fa3bfe44a8893257e506477f95fd1ad635849ed55fd912a395480295fca6f7223c7ef888b09e238b433b937aa2271c2c7ef888b111e1dfc889946111223c64447870b0efe51844489113097a221c1ef83cf0f1e224c03e90331ca2013c447870b27661dfc26484cb1df622540ad8d271fbe222c88984bd110e16fca30889100fa0ee429a84c526560f7c1e7869b263a54dc876941926823a6406791cd229d4d0681f93409e333c742788dd0a067224412e931d222947369ff90fea227223c38593b30efe12f444384c9098a4cac1ef83cf07aa10bc21889071c5a3f4caf78e5f1cf654dc4488e512bca013c889881f0f1a1e447158893112a0ee48e6804f112212f4443807d206608fc6c98f02a06739ec99584bd21da35b46d78dbd20664a4406796ad21614736ac691cd02564dfc6d79215219a368439f82df1e3239549488f491e5a435a8e6c895110e4cb490a8daf26fd444e447870b099257bc88988909e5b0afc9fe5363a6c63e62ac6c23f01d24d8c7cc56ad9a7e4372889cdd11e3a3f7c44584f1111e444c7164d5f9e924b8a889c67726f5374648383cf1e3a3c7c4498dd11fbe222c1ef83e1111e10bc21884bd110e444c2778ec71b22357c48383cf1e3a3c7cb5683e10e164ecc44784bd110e3f7c445911309de3b1cac68dd10b7e0f7c693888f097a13147a692bf28324d026afce5104ba596c6dd51138e164ecc44784bd110e13141e78f1d1e3e37447ef888b07be0f848898d5f1e5a473469a8d37204e16c49a051cd911e0f3c1ef870b120e3c7478f96ad097a221c8e68e2c9e5b3cb47984d5f9c5a223a889ce5f1c593746447807d1e2d473644691cd0cee0e246e890f4a41f1a6c3b98f4d0cee483c8894f3b8ee63cea82cd3891ca2013c82c51cdacb64cac7168e5f0cee39446e892ab21ea434c9ba83852c1e4732b5ecc2d261d3c7644794e9098a2222a74d4e9110e01f4447965b079e4ecc1ef8f1d120e0f541e783df1fbe222c38596bd070a357c44785b129d2221caf8869b25460e2c264932b28920f847fb960b2bbe224cb4b888d04ba0c5c9ad8f7b111e13243858fdf11160f5448393b31d3222ec84b902d23d2443cac38dd0a6b74d6c024804f2c2a47a471690a31cba42bc7288e81245a5a6c9b9535b870a0e2c995888f07c20f3c7ef888b1fee582c446870b07be0f5448393b3205a41647168e7b222a3dec18b935b22253c7688a876d1e995a6eb4d8e54ac2b1c2c33b8dd0a05b223c29a90af2c1a453a6d1d07921b95af61e7888f07c23f7c4458ff729d2221cb0595df120e43d438596bd07be0f3c6d1875b0ece1db444783e11fbe222c7fb94e9110e582caef8893120e43d412e825f21a24cac6af85b128925a5c4468535215e453c7408e99205a3974024804f1ca248b4b199614a05b4be46c48d551de239547cc808524515af671686771ba1585680288949b474ecc7a6558d9b16361c6be958d21a1357e44784c92656132c1e78ff707c23644a7488871fda3f7c445960b2bbe224cb4b888d0e16)) (q (ReplayFast.packedGroup 6 0x581411096e2ae4b5b8c1118e54a46742b49198fa6aa9312f4447550591260ff4a8295491e72046472a55499126097caa4572392761ae2b90ce092a115c7e09690caae3b59f444a571b92624292b8cc76d2ce55c5e446815b009e585ab8ac4c5111d3f9e7f396e91a6e5ad29d5c1151a5a54e41ff93aa9f0754e41898f829bf717b46fd85e4ae27224c17b921521a154c627a9530ae234024028804f26ca2232b87c4a10e8e1d02b86c89721023e9ab85c89510b25c2633f910cae0f223476488bf1e89581e2d49606ae0b1314444525fa4ee497c9925089911211e43be8647094a4222b81c70b27e53e067c08894aafb55f499057019ca619dca5156ff8a1618e4b7ed2132b555bee8428e6124315be6951906321695bb6b768898a7db46dc9f656f7a40e3be2b7ad2a31fc15bce42e88531f215bc69cb8db8addf3becb3e510390b2440ab76d1b71072423ab75cef91ec15ba67f3929aadcf408c1fe93eeadcb0ea4b424d57833e012407380391aae42f2b71c3b3077a228ab70c8092acd5b7ea8490b520c64412a6ace511a9a5352b6ec89304ba401ab31c8990e0e598ab6dc25f1cee43c28bec89907fa0bdcb36550798ea30748bd902f2a0d47466018c1d22f64f648c191d122f94fce42793f3126a4262b6cc4cb111d5b5e2508f5d0e815b569879595ab2a30b2b69c4771f7d5b4631a8f5ca1270974b17547180fa0784a38840321255b3ea5a85b124c9567e44c959f20415b3644982f725355b269cd876326561db4b5a529b91263954802929aab433a0409a85e4ad97222c8f490a0a5ef225c14392f6aa13225c1dc830721695b0e80484791d953c2e120805503313c9e44983a91fcd5ad64438ef12d6a3952a12cdd31b9e3c7c08e94251125490e262888ea5c322341dc92e0a227444c35f5265846a4992799c88b0232066c85c54a18396073484052a982a24aa2972d2e52942222aab8d571113137f67038dfd0bcd3a461ff8e91113151f677c8efc9d173a2c55e9181262e2a5c54a88e9157d3e96445901d02bd555e44a885b083d44fe89f888aaa9f15c4aa75145a28a533ab53cdcb2d4d3c3e787888cab7f56fc4475059818a4162988d3112aad5a56b4a888c9fbb4c447ee555baab6223a6facdf5111558deb1b8898abcf579c44b559dab3a221ab43ce4f2d0d585eb0b888c9daf3b5c4445283a5062252b5cd6b9112d439e0e490e6a3b71e1c8ed4db98f0e36e2a42c3b92909520ea418896ac8b591444b563fac7e22329a8c4bd111d5a6e25c888ea8b712f444754ed862253b2880c2e3220153cea7988989dd73bac44754f1900e53c2ac8d59128b5448e831880ea6130c440e593089f2322647c89122a11f226484d8947211d56be15795ae9deb14ec77a522d814a48b28e7d1cf111556aead585eca6370c0498d55db8c12576aab9c1c12ae54ad614392b4a4334864611524da49a580a93ed27d281d4fce9f988989f9737346e98899109e3f2ab0acd331a5e4c92ac3cd391a6a4c926cecd991b3a447aa72c89318ee5392816d07921c14cf6120933ca93352644485303a1a24c0c85b5433a866223a856c8971f4e2394856535b9d7a30ac616907317f64662b4bd5e51f793a0e4008e829be737cc72b5681ad022262945c8592515577e7329084ac174a3c754523789fe13b491b507b91261034449825d20f557c644a90cd11c24322aa7c6370ade553a798cd811ca93cb62d0901ea537097caa854bf823a1034a0e94beab730bd472a900504be56e290ccc2527864862981d303253547360268f02a683176c39b4eff91260bd490a8f38a0b3039406680d1019e032c9bc4d6b81ca468aa24cf7b2479444e48886baab1b128439b567b833e59ea705c25d21a550f6a1e88949adb35b46b08210a9d358349bdc8e321854bbe9778898ac07580ca074f17911614cca055229913221bc38592efa7de252c97753e7a7ce3942ad7c0752b5d4ede3b9884f0cfe1c2c922501799a646247669017276e4b726b7c871111d50f6133942aa86f48c42d491d8a8eb30748bd93d92306462c7ad915720a647466508c9127064f7c817cee718613d1e811840321353fde25c888ea49b410479b940e9b7714fc4474f1da1023f0aa23d447223d4de681f8f03225e3952a9bc74f0eae2292a5dc85d10a6448a6dcc65f1b7159a6778905f2cd138264478e09098a22228a6d14d297549c61a190d6a9774674a5d935da0e62feab35c8952cd639527efc8951012518a77ac5bf1de940ce27895a89c133824448870b111e12f44438773263a4cac819888d1fbe222c1ef83cf07c24ecc03e911521da369c9ae8f4ca36352c48d84e09acb6223a7eed5572a2940ce44790332cb62242b59c7731f7146fea6894af25ea4c92819c3e12066223c25e888710a64cac6f184a70e1646fc3bf87350d02032c03a8fdf11160f7c1e783d5085e10c448393b3263a19dc33f96b321fe38b444a8fdd1b5e08c47048fad24e159d6118822503c946fe447903307be12f4443807507c24cac6f184a710a648b4262870b1fbe222c1e783d5085e10c448393b3237e3a043b98f4d0e6a1cec95f86810cee19fc16a8e2d112a3f747d69675112546fe8df888f20660f7c25e888700ea56bc2db83e12656378c2538853245a54dc70485e90ee63f7c445888f1c123eb444985350e160f7c1e783d507c2) (q (ReplayFast.packedGroup 6 0x2014831972f2df20ea482c8f051cce3f54bca8e56adbf222c1d481512e5e489428196dea54f223440491f12d4e14349af8f1f0f564a9c1b18e1f1c82434488d91acaabb55749b152a98b7e372c6e793370f2650a417e867f1c124aa4baf889105fa3824b9c945504ba4feabafd2251d1e222c29a95e711120154448945504ba471c88a829b25aa422a912d74d24494aa63c985bf05fa382428192a902ba5d7c7de8eaaa553140c3c982fd1c124904857888b1c3e0ea49549676af6721bcbd94ea7911a2024a268ea71cad5ece449867f112e5eb4bd9870b2bee132c7048dd31cba510c81194cd0f4a1e7477a888d1b360c1c7d84d9b8ee64a8c33f91d30d4e420479586ad1b361b6caf2972eaf67224cbd994590b8216fc8d857b3af661c2c26584c911261e1433f978f206657dc8f48f57285d5ce698088092bca2232bd9c88b1122224c3c2932b2f66372c6e98e5d097a1c2ca2193b70ee61a6c81194cd263a3fcc01b90791dda5e8cba886e51df23dec8eb9738af67224c33f870b2bed5ec603e840326d54d8e750877f26c55d760ef94c726e94dae0e2936aa853408ca14975d11215eb63b997ad11221c14437884f1cb6132c34d8fef20265ec438c93370b7e443aaa5c88900aa552abd8d0130e363fbabd6c7732f595ebea0396faaf5b19fc3858d231a523bb4427932b0e6a129c89a56919a56348ca9c9690aedb502411a81171caa3bc4bb6568d80fa4daa875c88b1126044c0a790eb2d1a42e2814cd8b1fd94ed69da902927b55eae7998ef0af5308a42f657a79116224c83d92c71ca15e9611f824325215e8e35d86b91ef64d5a9b4ce2d221e397c7bd93691ca15e86bce9302a81b466ca0654d5a3da04cca6a579fa3da5352705ce0b11255e766d490f4a4ab22340d89254a6f722341e181352f06090402a937aaa772aac745915f1dba2bc48b38a0d1db654ec57690692a8245a48b894dd17c22f2c5d59400a4ab22341209254af370434091831521e55e66445928f0a66188c9498e5708ca3c3480f8f1f254643d2b1ecdd91baa18e4288963caee35dc444c57979242425abcac465203d4e8e7fa93a2ab2b2fec8cd9594ae9b5d3436852238d36488abc9ce992b554cee64c8c9b0fd64cec55e8abf2c2a497ca80888b0b225e46939888caf1f1a6c38a91daaf1b2234a09815126e559b644c83ff05ee070cb364fdf8a223f7abc5c40322874084704830707e5538ea9e94e32772450abc4c07d26453a3617483c11d195e1ea579785ac2a51aca8f5783911a01541e19342a4fb2254134942a9f133e2493e521b9912306c8bd8c3127b24f7c90b9383261e486c6159275210948863fb9220af03360479c577f9fa2398494e571bae36429aacfc8392b3d477e77c8efd101211cc8ef577d912e0544a8455d3ad0e574c7a0577b9aa2352497c54e798ea31ec968887129cd3b2616b82d1282547f64468f4523fa3b22bbcc0551ed558ee0a88d391a6a34c41dc963aaeef12f44474d4d9a9a48126e4c88b1b9a37243fb84612d955dd642e884f1f214fc644c870527e15dce9bd8e9aae7f226443881c32e7e0c1c44b5771860e5cfabb7cf251ea95db601c80c0aed705a478551b5911a2aa479b9766a4f75a74aa052578e021c3c4488403204340844838f1aa70305449c05707ae0e2232aefd5df2431519633f880928c95cc6b988c22a69319fc9a44d738f0a35ca6cdcd9b1b2e4d5a7e6c89504ce0d7caf84fc98efe39ec9cd90f6a3cb0c448f2516f87fe0bdc892516da2da45bc9dc8bcaa81f503c44484c5111d593658c964d16055da6bb492f72a3a34aca9c551d912e0efcb8651539db6454aa07d40f1da2288c4478edb09722832a07ca97281e5474447953b1f922aa48a98fcd1446495c95e84bd24f53f36262888ead0f1b8c37096871f9a46d2bb4cd251a5a54e27e4ca97281e547444592731f925da44438a0d294e13144475769897a223a837c76b0d3649fc9309502ae9f2174ba755039df2540c94b5343911a04d49a1509f912619943eb909eae475c8c83753e9a7d21b942319722aecf2acc82057659642550284fd09f112554760e18b212a395d8e25d8a0ca46f372c6e78dd30b7e48dabb0c4c5111d5d7e8319232a6fb13242658ee52e01424e448909327f5589669b8d391a66224c1fe96cc9e43228c79087db2c4a225273ace7526f95d76427870510595d6e3b986770e69528e336865b29455d665818b18aeaf1d547b45755977e419caa35753957a2afc2c68593114958f6299963ca4bf51ac92f5751a046533488a57078252066cb835137899244da734cc23184a0b547349536ae9f3a041068f28ae835d044465727ae4e222a929c89520c60efc886888d0cea47c4929574d9bda1b6a719c4a50eee38caba5c77725155d2672b9213094217c2ba3c1f32b255d1631d84a51c2d5d0e4468055111a04c4ba0c3c31d355cfe44c841d1f2143e612d90f89d9f140c767573d8346166444556f19ca63f4cb78573b98460b54612573989da42aab9bc8990b7e59f2b9accd528e95cce80490630ae63a6a84fd09f124e42aab98d53718495cbe83190b4ae5b1abc35690a0ae5706ac45151cd911a067c8e657299c363db29f9cefb27e55c9e23390a0a0d7043c835510b8cfe2154402910aae4b4f7c9878e7f2311417e82f836706da4c82b02d6052e4a) (ReplayFast.packedGroup 6 0x373c6e591dd1ba55f86445928f1cae1194b8d5259a12e4ec492c57df8262478c18c932cafbb4a8cb4257db894e5d6a89ccd25239644e2becc77d25155f5e5da9056afab379c35d54d38752534aa06d40d2b29433e44a90cf120a4322be9c1311dda48a2be8c4c5111158766c5961cab3f408cacf547f877251fa8d9c65f236536ee0ae8dbb11195f3e3f28e56a9d317ac9d794e90bd15f365909540af97573cbe194dca5032234823819f1d324a049b957c99db646d454b52ed842a4bb2aaecaa92ab95f1e6178c1b2f8b565ca7097c3a7722f1a7cdc8890112015477880a51f353bce446863f0a663bcabe0c5eb2c1a3ab2a13c88b0fee5c9a9a1c533203a4d0a6ffc6cb0d8a1afa6fccdf91bfe3ab276dcedb2082537ca139152a31331d460d917b27b2224c6448c17205e51d49ef8c99193649d48c492cfa59e3d5abb9d77311195efe60b921aaf7b16a499a57bb8ee64892796c4651e595ee6a5793252a515edeab294112a2a5ed67e39738a85f306c8bd93d9205e305ca3a93df1932326ca8587e31eaf4c3cb7d8c2aa5a341049698ed0aa173b34a8592d0a06754a49698edeaf1f470472a81a928a546c61848269259151663c3888f0f1238b27f1c0551fc538f644c94a122f938e671c8e3d0d753ec67768d9a9cdf39bc3aa87511cad366e20e81c32f153bd644787890f0e38b2a66d1532a515236a469212a8875a1c35f56778e1a4d22755d383261e539a911c77324455ce657b9528aebf18e42f251ad88ce1dac35c57958772590a7ead7b3111d351ea9a918523163d6c8ab90531942324464382f71e21416657f95dc9ebf1e9c3d68f5e9da33b4482094df284e566aaaed2a91566537c8da8a972b355e46826952b152e3cdcbc88a94a4f7458493d56dfa29245148b38dc52dbd494e1db9252acd359a444a504fa552413aa70cbe329c156165f19584a9bb2f8ca6e516d97c25612a01d40322d9513ea018bcca80350048b64e47a8022f32a49cb172925545658b9514a4d32c0c58d4e8b9d162bbab53ce8b15e1457e745915ea30346045775145a3022bc28a4d18122bd4b9697291489dbf4b9476f504da5ca2bb276dcedb2099456e76d915a9da33b44826554f8c82553aa51d4a31ca5440e88188949fff05747ff53f3a7e622626a6cd4d112d495e92b8898addf5bbc44c56dbadb62242b03d607111d50966e59424ae3321c4b8c5701a9625c027c1cf8311315bfe2d696fe9e3b3c7444b5311a62245126e9cdd32d4d5e6e0ac979aac0713144474fdf9fbe22529c0d38111195de6bbc888cab97572c44b575b8e125d6aa65c4bd111d45be8b78898ae435c8444b5751906e5d4284ec84321394d7e9af8894ae075c0c44c548fa91e2262b1dd63b111940868108898a46f1e3c91b4ecf8f123b3a885d10b11294eae69293aaa3b71a648ed5485a90a225aa02d65b11213fae33f9224a49b2c8476d915b230222245119289257a49347f594910b525504a0294cb25ca4cd454b55838d3e36e63848db8ac6b58d451154cb955622344448a23257a532a6b9cb2115563a2c57b8d732b065244b019268a4f7459c93d56dfaa82524293dd27b292149a69349540a5533b448ad540595e22bb48344dc595ee41d4bac4feba2be2bc48b3526995e22c0c93452899112288c95e904e9fb33a2c571915f15de459a6b9caf722be45948b3907515c62bbab8dd71b11154da643892f72ad95eb631c8fb6a9cb2efc5e39328a45731dc8bb93d924565392a29d45311154ede44391bd21fd3b960b2816321c55ecebd984bd110d446e44688092235439e69490e6a8f75544a3d8fe8a8533d0445287ff0db553a64468e991d0253a26b5c5330a7e48144455337a8aa4f827bcc4650d71443e0e195e2a54f5afc6bd57b3909e5ecc953886f0e161dcc809910f2ce61db47bc86b326565ecc99b84bd0e16213c80984c511124a9c8878f7b10de1dccb39876d0e3235aca1488911c5e38b472f8ee5276e225c33f97ad26d216c46b9807d1fb13de638c8f7b27f54de6bd293789fb31c6444883fd1ef6222417e96db1fb243c416a82df1ef251141d383a30d525e6444695e52f4a4a2480480550db14a26446888926c640fc1de93209ef3222472a8ef11cc2437472b8d490d625a4c9b18f591ef2223474c82412b554da61f297b30e16213c80992a7221e21bc3b996730e3222441fe876d1ef64d2425384c5111213242658efb097a225c17e867f2f5a4cac03e92f12db63f6416a82df26d2046c7f692891b163faa9b4ce551de2353c97182311e923524afb93691f8a4d8c6e292909ad722441fe93ff0c464b546b596db222a353c1f29404a8531c2ca1453378e16222ca14d7b3112e0ea495382fd0cfe3824bd6884f10de131426484cb0ee638b4772910f11123bec72f8f7b23da5cbca1494b50b62499432e8890a85350a499b87a92d7e35ec36d86a91e994a9e44b97b305fa19fcbd6884f2656372c6e78dd30b7e1e4c43784c50e161dcca149337254e1c2c9a484a70b7e372c6e7886f266e404c3b987931cba0bf433f8e090d363cac3b6871b25524204b6f8e5d10de1c2c3b990132692129c17e8e090d361db42df8dcb1b9e4cdc38d8e431c964aa484088911c8e22243c993b70cfe14d492092251df2477c3ff88051dfa513c804908b2aba41646a395e51dda09749fd5059819e)))) (q (q (ReplayFast.packedGroup 6 0x224418396f30772402475b9823152e13eca2f816f1c76607c7d992132f2535162d4909f0cfe484c92290491cae351474c91f69d6f427c75b921329d1608e5fd915b2dbe2eaca008f95195222446078cd5209a4e9cbf48bb32436305c601953d178e2efc97b920aad5f16a441c886f26ed482e8f29202ad87478c9c44f298b5218ecba28f29240e395c70793971c65363e5068edb110e4af48268b21274d5f56a95904d262a2a5c555862329dd37b66f697d4ae9f402431d84a52e9e11c423c97451b1e5b0c90596af1cae4bec0cf816d02d6399cb508e54a9d31284a745821a012418c2b99772b03f4024740856b21b16076ab297f6b037538c6014e9f95664b4283ed2a9209e41048a29149181e2aac83e93152df63a7a8fbc85923ed60663f9901e9c474024740856b25f1385670a8e22a1e7225442c90f326cd605e83183bf0db5476e38491daa1e7143c7a5576b825e5dac8795815a012156c0d18fceb02756bc6bd58118b622262c07d04d25a654aaad6c4772b59551e36186cf2a8d4ce62d8886f2671457644a867f10b21cd492285e322b9603683a95dca67f222c2ad933eb01742146155709a4123ce2aa8cdad2aa14fc69f88bfb1f2a334c9f8922b2e7b2fecacb50a5aa7a5612737ce491cdd3dde44584f51eb23ddc852973d1f663c0c44a90632e1160264208e6eb00f2eaca4f58059eba5292c01d3892cbd3c36af5966a9e5f59b4bf3554797aa551a6f3cde72109351e8b188a4a9c356c4a70542f98460b7461257e997665f126a2c34706963a6ab95cc23184a577c16e82d52e553506a959564a4ff168c7ae4de78b2e5cc2ab5c895248a55aa6f5cdeb1bce4292aa3cbbf2a8d5f16a2797c4a5bb13d4a2951d197f64742a13d42711155f1e5d993df289e5f1aa13c4fb284d42ce44b82fd2165519e0fb90209d77513cbf55527aa4e32a475d57fd8e2e46da82bc889010e03947cc58018eda1d8a75ecd6d27895fce34c91b2afff1dec739538d911639448f692c69fef3fdc31f8a0d23562a5c76d57fb8e0a20b2b31c15b111a0554445945f16420554445815b111a2a5498b91b5228a598caa08aa922be459c8b497fb271a5f2ca0197ff17f63e54bf98c0f1d7a3cdc4478ae33002221c5069057111e1314bfe505795ee3f5466a8ca9098a222451195f3257a2ed4a278c77112630dc5d5958f20ae300cac28c1d205e305c8bd917f27be519c9c1905525ba49fca038f5718f55ff644797fd02aa222c6e888932fe60ff40e192ed1b7634f46a08d4502b622345548b21152a4c5c8da91452cc6550463b8ebd2ff64e34be597ff17f6457c8b3916928063e5460798012fd2419caf98bb5289e565c60d917b1112221c17e97b319aa32a461b93d9285e498c77895352432097c61793df2706351c1c58f2f190e5faaa17cc77038630dc66a888721ba3e5c3bf958f180650bc643841d24ae4c72bf4c88f111637441fe81c325da221c6978d371cc65fa410b97611d8e2224af994531e1a3bc49e28bb50b023e7c86e944f28d20ac4acb8c372b1e366c6018c872f6633546549474b00312f444757ffacb6223abfed7fd111d599e1ff9666a71b566c9c68a22affb596c44857fb9242223ab31d69d28be2b8aa70d2df29c15f2e79b952b2ff13af661b8ca91d7a2fec5908155152a4c5c445815b236a45144468f3715525f2c50691532a5641a4aa0915f22ce45a4bfc94031f2a598c66a8c89112a303c449906716422a5498b888b236a45144468f37155228348a9952b20d255047b38c77111e5feca278bab17655feeacb8c1b22f64f648c192db194232449c193df205e300cbfd8bab17655fee446888f1552563c26295f2aff33cdc590945f202d5fde7e39410afeb3c7ca29501795c65edaa06d40d261d3af6b2d888eaf9712f444757ef8e1e45f2b31c88f097a598aaf9c88b1e6e2c8454a945f29a1598e0aa888b02b62234447886f1a8a34f438594ef2cc6221c96a97f12be5598eb2d8890afe31dcc98e52fb8832104c45157f3911e5fcc44c886f02aa222c0ad94ef11194a3e3408f60a817222c3fb940b251e4bec72b57f3911e18540aa888b111e351469e8e592fe62264437870b0ee65fc444884c92cc55fc631597f1110d5fce69e8d4502aa222c447889910de5fcc0aa888b111e18ac44388991a8a34f438387732fde5fc45fc57efa0e6303cbf78b21111e0554445862315c6056c54a9317236a2bac4468f37155218ac50691532f6e4514b4e9541226653445da944f1806305c61597c718ee2c840aa8a95262e222c0ad91b5228a223c3118ae32d3a550493d8aeb111a3cdc554862b141a454cbdb9403113221bc89994d1176a513cbe59073181e45d48bf8ebd202e30dc98757f391224b54af9876d1e995fc696a931d2be55fbe590888f02aa222c3118ae302b62a5498b91b515d6223479b8aa90c5628348a997b7226653445da958ea02f224c6549016a8cf31dc449940d23364c3c6188c7b28cd57e644380e52bf15c7689e82f52e3951dea3b9496afdb1314447531980fa4c62bf5cbab20ae43f4a7091d09a9b225c6948d2502a63532799c88b07523cca9f6d3ed11315fa669b8d351a5e4ffc311862b1ac6221abf3cdc515c65a72bf2c897077e42b2723cbb31c8d3f8e8048fe2a6cf394c9cb867b26cd5f8e11a811d07524e760a8939c9ba7) (ReplayFast.packedGroup 6 0x2ed45e3953d18063074817917b27be39fc75594bd261e58a4aca4eab912e054465495092c520ea4aca8c751d5556b6abd95acadfb2fec44b888b02a249cca078a97177e41d457b8ca9296a2254644950917560ea45d98c75178e54f460191d1183a40bc64c8c9b22f64f7c8bf87eb242e4c3caca96291dc62aac2b7856b08e65bf27c8d0850b2a5cc2bc7d44b2f1d42763b4909c9dc73b8c59094aea3eb305c60d902f22f65c948c48c2b23ea4862b42d1452c9a5d92928d27d23954cd6a95904d262a2a5c99a8aaaa3af225cb2d91d7110e1314444925104822244ad7888b09f6188cb4288950fee37ac99c8773267e40247c8913d06260c5480195e527123dd489e889523b619fc3b9888b0c461fdc27d8deb267e221c804885d22ba418c1c7956b21b61c3483c96caa2bb083474d4f759eea1c3c8ae4f91910e222412095af1116188c44a93390cfe1dcc34d87f72eea3e44957907d055a1c3caf28fef1eee083474d507d8806535a7bbd063302e48943578f76b02b395c2d19804a55f3a7499c83bf255e056c90152af9d3a56bcb8651d7910e49445909685112a32a4833933902a230dc5fd88912012475c17e8313062a31d426288892b5e4e24c099003177e4abc1c78bab302a22241208887257a288c66a9273112a3fc46438a0d20ea54ccad3907ca3af5a1444a933924a2224480497751f22475c83188950cfe518c8ed850f1c59475ead39772a4a349448319685112a476cac5850f1c594946b42889524a22fecb428a0d22b6221c93991d71bd211cc2388a391556288c944968b208254ac590914520d24e9cb6f97cd28063e5461b88951fe2321c50691b323b63354bf582fd18ea55dc54b95811c595fae654815124e62bdc5fd88951fe2321c85a8bab07522eccbf48c75289e4744bf595472b9a562c54b816f303d475eb4291d7152e2254ac091db1c594946445862309f656046e487730cfe476c42c93971ca6128c39a5577995249cc57b8bfb2b9a2ed4a2797eaa3af054461b8bfb2d0a22547f88c87201246cc33f88592b4e3354be08aab23ae32a4abb913d05fa49447a5910b18ea1b0c3ff960d0a12395c84f8ea30fea1d2ca1b84a51d7555deb42889502a232a4ad38aab2366335433f85a9186e2fec7f88c87216a0ea463a8ebb08ea55dc9cb97d89d7728348ad8edb228a37148a4907515ee459493991532a562bfcaee9169175650047ca88871112288c95e8d8f1dc62c845d994af1d755f062d484a10bee5f02b3bc859094659dac04d8091e815dce103820d2ee55a16b2d9684a23b187c31a85f322395a1644891b3112e5dc444388912d0a222c3fb84fb0c4637ac6e497d1257a32a418396f3141a456c54a8edb228a371457b87730d3645248b3933f15562fec61b90091f223ca475b8fbd2a122eac8b5960916425504a008f952e8a288c6c797e917664e1c1838f910832104c3b988871f1e0e9c19483a3055e0ab438791e326424e24728931d1a7e4b8a9c3cc75270e58cc9cb8d44ac1328348ad91492d0a2a5476d914522ce3714448888b0c461fdc27d8deb1b92419cbe88f291d6e2eac8b595091f7a2bdc99f8aab17f61324262936714465f346c794011f2a2c845fd8bab2fd20c1c4488c0f183645ec5d98f910832104c66a8887257a32a43b98c37141a5824be98f8f074e0ca41d18bbf055e0ab4387932b23c64c845e38e51263a54f469f8c0321ba40bc60b82b52aa65c928d9c69b2366608cb5757458b5218ecba29207252e395c3ae8e329d6f0c1c0ac8eb6a6cf58cc9b34f29860e2244b798a0d22b62a5476d91451b8a2bdc3b9914922ce222c27d8623267e2aac6f58bfb186e3ca451197cd1b1e45a4a018f95164251640ac815b24055166a2c830711223e4420c8413110e4af46548bfb141a3ef4a848bab2fd22ecc9c38c751f1e0e9c19483a30e1e01f415691e326424c7477693892d594e1e6078c1b22f6322466a8bfb27b2486c9c38c16afa70c1c4488a0d25ee5f4c0ac9202afa70c1c97b8ca907722fec4488fbd2a122eac14a97e9176658247c7831b2fa64322b04cc0f183645ec6448cd517f631d48c493d9270f300cac795cd2c2a4cecaef9386afa313144444eb782b6480ab42d685112d3a5e60795df1d2d5a169398bfb112230dc506915b110e40241dc830702a21a6cba7968518ea3adc6eb8dd52fa251a45909609228a11cc2388aab1d96585cb4596fb2dbe3714be6952b274e500c7ca8ca9175637b4bf48bb30cbe45dc9ec920b186e51643ca8c891936608c9c3520bad5e33546078c1b185e4f7c9c194e7261e30ac60b8c032a7a2f1c5df92b52415608e3c78e2ca70f33549c35609a2b63b6c8208a972c122acab42c15107525a12ba7d2a32a113ade4488eb72ee2132cb5784c9236d3ade3b9906718ea224418396f302a20ee42d48c37141a456c44390091d6e1a6cba784cb23661e3c2648e52ae9f51648338891060e5bcc0a883b90b5230dc506915b110e40247c8841308325df41d283ad2e9e47cc4448a2325124c849688b21228a3714be69823152e188ca2f816f02f205ec0bb93731f66478c74c91a52b425e5c9c484a327813adeb578f9108261064bbe83a5075a5d3c8f9888914464a2499092d1164245146e297cd1d6e567c156870f1a8a608c54b817902f605dcb6191a49d6f2c840a8977d18ea)) (q (ReplayFast.packedGroup 6 0x4e5c72998012ce6397c728807521ba3bc4b3483cb283137fe9609114a3ab01540ad82872c9d4fe62d484fb0c464fe43cc85d12a72475492b885d1bf15b5e3b2972d0dba39148919231114a2044420884b1ec61744b6b91d4ae8716a484b5741852e5d02b65c5a92c82224431197972d963a640ac9742ad27225c44a830711225a4c4488eed060e1fdc6ff8f7b27c2410ab49c76d2d95539649088971116188c27d8dc90fee1dcc34d84c92dda539495296930a664cfc7df846528a63c4c44a855d1bba0ee418386d11e761a047298f092dfd5396264888b0c4613ec6e494e523ba4d9ab76c8990b625bb2a72c4c51116188c27d87f70ee61a6c44b8895060e0ee4a728f090d0237ac09a841d273241844908dc9111209048c8815d0a6a4d0c9708e19268a4e5c8048e63258659cc36c8f130d5e16647ac9530a323539444a88971112222c31184fb0fee1dcc34d830707723c243408deb026a4184490945324aa4b0c44586230fee13ec85094530ee61a6c6f588951b9242742d491b32c025e5c31e91911e821abc35588411fde4254387966ca9cb13148e892bd2366335454a9317124212f45068edb228a371457b8aab2292459cb2d8bfb20ce2efc6548c371446413482c916922e23e5459093a725a25394445862309f61fdc3b9869b12421324bf591e90cee37ac44b965b17f62a5498b84bd141a3b6c8a28dc523a24af4511904d20b2372429a939716424e9c968861902ba2efc833914922ce45a48b88f95236633542d488950772224484e8c370a823aac7c88e4f1c9a215c9038faf1e26395c75a8e670902120c778918d231e169475c81b12b56179472a85fb094e5b1c89582df1f713e4634d87731952222c8c886e31f223ddaa72cabf22ba2ed4b1494e5180a3dd28c8c6d90db63ad48c891229bd71b946f586d8afd7596c5fd8bbf20ce2a5498b8921097a283476d91451b8a45248b3888b23a24af4511904d20b245a48b88f95236633542d48ca90c4613ec3fb909d186e514c6f78d8f25a2581cb00863d1bce3dde8bb8bfb17562eccbaa8c03183a40bcb928c2b181e305a891ce45224541f633287652479494644c8897112a0c1cbb892f724a15bce44a97172de55efe44c8897112a0c1c66a8ca9208653b46078c752f7d5bce74e95af23855d0644b92ff2e824234b868e81094e3564b7992d6a55f1a6c25092af0dc63d047ae884b29494abe44c8eed060e1afc7bd93e120855b2e03e906503a6480aab5c84b240d457644492bd14462c84ae651dba4ee497c6ee8f12a38722548e1927d1ca13dd6aca8c1d205e45ecb924eab825606a49b95217a3e215942b38f3aab534bec9cc559d9ef65c026f2c5d30baa1cd270cd3452c1e39527d9c4bd23ad474626288889e8b01247a2505995ee41d482c516da0ce2efca4f95cf1912224c7b38c7719aa2eccbaa916d23a241cc607922ab03f1a6c9f4580b87460ecc85a550788ca5e8abbecf7b21a5603e25e95d0aa375d54a8d5139862a44e2a5ed5cd21f956665d58bbf20ce5662a97ca0d2d1540ce44492bd14465a2c81954fba74e2eccbaa4f8590e2542290dc4bd2ba13f0e37386e52afe4b0a84ec86b213944061d691009fef3fdc76e514b95ee452ab22c113210156165558fdcaf874a4419b544ba4ee51aca25516da2da5f0cac252d1977e56c4bb45289976a2f1c99456018c3e5802b57cb0d0c0a2c2aad6cdd51bae51a2771caf720ea3b8abb4d0672b2d5f3e88887e72f9d36e65d58bb2a3af13148eb544ba8964c92b7ed52b16424e9a8ebd1d70386475cb7e8db9110e475cb7e8889112e054495a97689b73222c31184fb0fee4cfc6f58db91556222c31184fb1b9256b4b57878f0f1a38b2ad6d5ad19aa221c4458623112e59044488c37060e4bdc54a88891446363c506915b25124b448a28dc52eca2eac5d98bfb2fd245248b3916928023e5483a8af7257a32a4a5a8c892bea59147e191d31dda3ffc74c8c0f183645ec90d830711124e3c1d183a71f0a4484af2938908323564a7d521b98ea4f6490d8c171806563ca978ee29b73222c31184fb1b9256b444a552fac2a4cecaef952eaed3225cbb483132a715bf6b7e862309f636e444a94bd14462834443915b25124b4444492bd1b72569c555968b301e225499c965b17f62efc8a28dc52eca2eaca4f90672b2e45248b391692802573c34d87732efa2ecc5e3953d180630dca8354bd9b9256b2a83cc1d22f640bc44b815119aa225433f8ca92a0e4f7c17e83a91cfe52f4b978c0f261e562cba68c170a12602abbecb21274d36e6b2d96fd0fee13ec3118db9112e0ee4b2d91d7110e22443b996fd0c462224a5a900902a25df40bd816f303e3ecc2b785731c3256ac2fb92229f673ecc74c97971bca14d49cb931d2b3936e654a8dc91bd64cfc8d98c3719aa2fec5df8a23141a221c8ad928925a245146e297651756527c83395972292459c8b494012b9e22245558d8f17662f1ca9e8c03183a45ec817877320ea2bdc95e8ca927be39fc6078c171b724c3cad49216ab5b1dccad4d5810cfe21649cb8735094656a26dccc2b2b2a577cb1496151dc55bf65df91d714462834443915b25124b448a28dc52eca503cad890672cb62fecacb914922ce45a4a0195cf0d36222c9398a9720ea2bdc44492bd195230dc8d98cd52dfa36e4ad68aab1dc6) (q (ReplayFast.packedGroup 6 0x456c6e49273156641048a28dc524525c948fa9583175645ac44b8ff12cb62fec8d98c3716425f14aa08a972802454c7ca952b274e5fa45d984c5152e32a40a88cd517f649cc8ae958f18063074817947522f64f7c63a924b2a160bf4b5c8f33261e0a34abf92191856303c60b51f5a3ea225a746c41904863a328fac921097a28348ad8dc924e62aac5599041228a371459095411ae62254b1d91b32cb62fec57b8ca9175650047ca91f52cb62fec4908d73097a28348ad8dc924e62aac5599041228a3714590954124525c945d594011f2a2254b1d8151078646cc66a8891257a16a4b8a8a23266a4e9cbf492db01ce55fc995828d291205e4a4352db99524ad444a8c892cb6224461b921922ee37448f284031dda4b6c3fb869b1932326ca808fc32a0d4b6e8d08c7527b2460c96d8ca119224e0c9ef8c2f181e306a8faca9722a654ac9d397e91b72131454b815119aa2fec9398c3722ba563c6018235181e47d28d0d2b523ca3bb418396b92b720a149365725a3a2248425e8a0d22b637249398aab156641048a28dc52cb62fec8d99067177e30dcb9288972b062c846b9954122e23e54be28a9722a654ac9d392d11b725d546018c1d205e45ec9ef924b2b2a13145115725ae4a225aacaca0d22b649cc5558ab3208245146e2954117f62a5c8a9952b274e4b4457b8db92eaa300c60e902f27be32a40a892bd19aa4a94aca930f1d9a4684a738f332fc648648ce8c0f23315f16ac08e2ca31300dcafc52a5941a5734b1457259952596c5fd8bbf20ce24846b991711f2a12f4506915b1b9249cc5558ab3208245146e28b212a822254b1d92bd236633542d48c372e2a288c99a93a725a236e4baa8c03183a40bc8bd9725254a303c8c452a5afc648646158c0f182d540e3b59502a84f4574ac754e5a0862262a3ec7730d3651f26e4c88b0c4613ec6e4892129ca509c952853308ca514c2c485570b0e15742ac97c51ee6560c71657c5af8a225cb20889120fa5efcbf68888a0fb42742d48e252b5648c4b3892130d3641f2be2c4c92dd9509ea139228af7f2254183927d026a0efcad795e51e15509e44594272b02560c71652d7a1b23c0c7408e9925ad509e44b94e52c822244a1396f323a1509e44588972c822fec54a93171242188c27d8dc9284e14d42628a231da245146e297bf164255046b991d1257a532c506904d274e500c7ca932b1c1233549cb8af71556224465487f7186e1dcc98e97c51116188ca138535112e16a4ba18e2d0cbe13247e9815d29ca474402a8895077e1fdc2a08eab1dee1aec941903704ce56ac7408f5921b248840d8903aaf8b2afcb8d915d20f211945da958f2f8a300c60e902f22f65c9497192631d2d5d0e30c9426af7f509c55597be9bdf214cb5557bf9116225ca72964117f641d454a931722922bdc8b28623098a288c76891451b8a22541838bab22d647448f586a7097a2834be694011f2a4af4826828525ee16a444887f7186e46cc14a84c923d2186432f8b211dee4e9c5d997e92506150455f915d2b1e300cbdf528391161fdc77b86bb206e56ac7408f592506488442e9206a84f225ca72888b23a2188c3fb84fb214241e48ea964117f62a5498b9427141a3b6c8a292bd12421314511904d20d241645558def1b1e41d48a48af722ca45a4a018f950b524caca298055112a0c1c44883bf1952372484e8c370ee61a6c8d984c919aa5d0c8eb8eb50d9a1b1c218842f2c0e1204b008e990c7a3d8c6f395fb25fe3bb45d58bb32fd245dc99f93f90ebe1d946078fb91bca306c61797251856305c601958f22ba49dc9e68841109639ba9fcc63d1d322254b2087f7213a3fbc35f8f7b0cca4f8490993f90a0217742ed98151c455d0e490869b09921dcc44b94e51116474431187f709f6428483c91d50b524cac6f79453284e015444a83072c820efc6e4909d2e8610c421796072c023a6431e95fb1f7e19c433b92131ca6571c3af87650eda49fc42e966925c549fe44584fb1bde484c93f888b09f637bc90984a11fb61cbc9e385971a8d49fe2f48e810a024be472b927f0e75571e340889125fe3bb42188773060e3fbcae387330e623dec2f493e11d0250b472892f90796104c03a81b3035a37fa7dfc63d0d3613243b9888b0c4616a427d9453284e42747df8e450ebe5b5a722d1b30d361dcc44586230fee13ec6f79453284e3fbc722863d1116188c3fb84fb2142427436f86ab206e3d04420884b1bf2383c2ed87bb1c9252926fcc88b09f616a431188410ba2212c2f48df90e564f1c8b14e458e1e18f434d8773112a225c3fb909d0dba391489188111ec61afc7bd866527c2484c9fc85010bba176cc028e569f7f1a6c26487731116188c27d9453284e16a46e4909d272e5b5cb3957439242222c31197430c7a3efc445862309f624843fb889729ca225418392f723a25d0c8d99427214241e4b49876d2d955a4eb20889123a2015444a8e9925fe3bb48d983070fee571c7bd93e120853efea728897112a0c1c97b91b30d361dcc44586230fee13ec85090791242509c8e88dc91f7e222c44b94e52c82224444a830725ee3974490869b23661dcc31187f709f6428483c85a91bde509c8e8909d2c025a4c36e86df0d5e40dc7a08fef255e212c9e3929722c6140439585e89f7f4e5cc0096caa67f3bb434d84c90ee6) (ReplayFast.packedGroup 6 0x225c44488950b524dbc54a8ed1228a3cbc6548af720ea45247b38c89257a30dc5fd8c77175645ac8b88f95301222544488bfb10d621b44388f212455602625e980f141a5e44607948a9e434b7473096a8a6df0ee444982fd07fa054479396cd28be4dbcbcb4f05a09e12f4506522b9132303c91553bbafc62a526d1c0e500f6398c86e90f71b4641e49dd504f9da24b4c8275749a2ea5d226b0c889112201ec0728f6f1ac23c149e84e1ba0f2386aba4d3d9245e54368c193df2a195dce4448055112a22447dc8735094e5dcc8459005053643240959748a9172eac5fd90592b3245e49ec918324fa3d6c7449053194252cc9ef9165182e300cbaa8bb316424e9a7d9c8910e7e49149b1974f30423ecaa40d05b1d115dceba78f059d325e5ac10c89100f60b7c7b74da380f603946d197a29fd340147f44fb3a0121b6477c8e652e933954884c2d91b615c1e8f492aca367461c8d9521da4fa3b84607921cacf33d6c8298e88aa673ba499c521da45e4874744551ba7be2ecca8d933998ee224c8fc928720a63a247708fa39f4644768c393831ece321a6f4cde922393b5660b90531f263284815cc7b23f14dee5df906722e13f0e9369476a3eb52cc55e961527be48bcb11cc23184a486416e82d52c454a3633b928ca30b45e460b93d922ca460c9ef918b29663d6c6509184a367462c6508ee1230b414c8ab52dd911642146f392dca9bf2acca6f519fa33e327a766cecd230938067668c92a7074e0c8c251f9a706324a928cc1d186145e660d9178a2cb306c6185149a29245928afd15f22c945868b09164a2cf45248b3576ba2be459abcad16122cd462e669918aa2b3334c8ac515799a6455a93eccd5231550f666a91589d1333548ab52d790de22629b4c86f26d14fdea1a93f6a41f1c449074fcf9f9e4b5a821d04311315a5eb4b8896ac0316a4b0056e582a25b927fbcff7111d534ea698892ae3b0bf4b8e5319a6322242796cf2d1115423e25e888ea49b493444752578e16495a8a0d04d228144062179100af2f5e5c44751b1a3622252bded7bd111d5e6e0e2979aa5cb4b94826cedb20995aa644595df08ca222c44982f5184630949e195df24321d3c8028dd71fae407c08d92a31e714fde9fb90570efe5aa2843d44b1fb9424eab99092a5035bec90c8fc10bea4a02a87c235023a01e4a87522b99aa41d457b914922ca225444991451b8a45ac8b88f952456565ca4f9685210d5d3e44480e700924d8aa87c1c307fe543a786c89507863c32a15ce8121855546aa88db0a13b21642d48af71642573455590490c72171c8a7504184ba472a8b6cbab22d93f5e6118c25210a1d5c7eb504fa09e4102b76cf9522ed379e84285951bcd3726a9b95b4ae673bf4b9986da9aaf05441208d56adef21648fb96f6a20b225c8828dc92b063dcc7165483877e471484094829b9313146e496ed213a50ac84e96ed1b925d3c44c85b110721c2c8478e890f1e38b2a15c895077204d40a888891e16066c1208055256a0c1ca15943d24fa5e547cd91cb010e35ec846976b0526521aba7c89507720544437887111325b947de974f24a20c1c353889120c2211433387010ece47e4700509d898a441431c85a9213a248426491b30ac6159429d856723e256ac7e98e252ce21dcc33b86dca367372444485a91242441491496ed2cb622448d98639212e4ad444a91f511221a6c3b984cb0c7216a47e091e500fa100c2e38eed2b5615b42858e2d272e5c6433b90ed2ace3f44b5951f5a56a225418381511f7a0a148fa5217901a3892b76c895077244146e487730d36131499589210996132444496ed060e485c09a841d20c23c2412093990d023d843738fc32afe4dec34d8773112a0c1c1dc8f090d023d8409a841d2732222412090612cb622440a8909d0ada1574406902b1daa3be473197951caa013c6c293091f614dee368900926f5485e88284c90d36485c2d486392f2e171cad5856d0a1638b42b58f3aa6f7415cbca54758e621cccbaf5105a20a13144445105912e44146e4815128ea09049bd9339113256bca9996792e0e0efc95a8e9d2ef242046bd90031dda43e472a8ef100f612f4858816d02d64cac8715105acb62242879c4c5265650d2893d755180554ce9bd867f0d3613243b993391132560c6e4815128ea090484e85a910b254cc262932b099638b48ee91270a1e43cc88291090c321f6483197491baa51f48048fb33042415c7829773290210c421781ef238206840ce8f9d1d9203aca458f20aa6721642d4867f02a20904970961703464024a998efd1e6a1b9436f9037100a1ef43e297490c6a60229bdcdc928ea22549bd869b0ee624840a896172012090497081a3077204d49a2963b245210741838f092c5a4e6499386812d92398c36c8709206e3be47e184f921d214047165475a8ea131444451f5a3ca410aa3ad47523ea225c6e4963b0b525c9442c958302a20efc91483072f8a3bd4730957f25020a3490994852d76427abe2d21920ea2aac8af8af722ca12f4506915b24e62acc82091451b8a2eac8b591b319aa596c5fd8c3716425f14aa08a972802454c7ca952b274e5fa45d9917720ba2fec555927322ba563c6018c1d205e4f7c925963b1952224490c91a118ea4e0ca73930f1856303c60b5475990e41d4555915f15ee459449084bd141a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ecc9d395392f220974a3d8a0ca2db2fec44b8b21220a224c51192a902a22a5476891451e5e5504a2f8aab2b36222495e8dbb186e6024b6f937b1f2a45b4bbb8a0d2f224e9c9688ca91ece31dc5d58bb32eaa300c607887117f622448bc8c1727b249449ef938324fa3d6c7449053194247e463d8f932d7a308c612919905b25714992909ca4e3097493891c6a2db056c44c889305fa22441fe8fa106820d24b1b825d238e0e3486b5637ac6e224ac04c88911324414449889705fa22441fe88950772602429a8537203a14cc9cb916d048204d420e9061268a5c5c8028773263a01ec82082ad1dda472c89c8d6d063a43c28b6d8090a662aac654901d220a224c44a8f671912288c9548889257a226444b8c3717f6224463b916d17564dbc1578c0f29b24f0cb11887126a235cc5908a0d209e5a2cbc8914520d241649d394012fd23e54ba45623913253b478e54d9912222649b791051126225c8b68895111253b4a6c5041912222641fe917d2082359ab95d72b1cc2588a9b7d80911324414449889705fa45b45d58af714464aa483a91490a662aac65488951ece322444492bd186e2fec4488c7725424dbc59093c31db25bcc4389351141a413cb459791228a3cbc82c93a728025fa47ca917727b2460c93e8f5b1d12414c65094b327be303c91756f39126224444c82fd25424bdcb1b536fb0124414449889722da2eac4448af714464aa483a91490a662aac29b8535272e225495e8bfb16423b649b79351141a413cb459791228a3cbc82c93a728025fa45d98f9510e222644498bab195222547b38c8911124af45118c37112231dc71686772de6224c17e83fd1e4e5214a4596ccade72a548b2536f91320bf497b9636a5430a14950548b851a55fa8b2cbfb1122303cb59917927b2460c93e8f5b1d12414c65094b327be48bc8b28c23182e0b646019325297945b657b8a23255241d48a498090a662aac6548895220a224c7b38c8911124af461b8c77097a2834782968b228a5e449158dc520b245a49bd916d10e2419c57b92a920ea452482c916926f62efcad895cf181e522ac04c8891132225c448980926de517cb79536f912e22644448891301256bc9b782ad2bca303c3878773177e4414449889507720bf483083611e121a0409a841d27322c847b38c8914464aa495e8c370c462fec63b84bd0d36419c5068f051fde45148b38bab1db245c47ca8ca92cf634bc9e192c522ea2a549ec904d230641a493e95412b3248bc9ef94b31942414c7448ee110e23d6ab3dc895077204d49cc82412bfa38640248f6103321ab4357967aa6df441444998092cda2252c04c89530124dbcb24888900aa0394448807b1cc6225c44c82ad055e579438785a90772441444982fd0c46422c438932b2caa517cbcb877f1d323a5426493d12ef23bb484084a723aa584483c92ad0d3e3f247528f2d1cae19b47188e3f1c721964883508babca226478e8e952f2d59266548773177e4dbc69b8d351a5e225c44c889130120ab415795e5181e1c3c57b8a23255241d48a48895220a224c7b38c8911124af461b8bfb18ee12f434d90671e0a28348a28dc5175645ac8b88f95258a2a54826922b20b245b4438948aa58b0ea47c296c8a6df225c44c889130120ab415795e50b52225444491051126188c9b794d91d2a5e5aa6cc2ad055e579444a82fd1dda4e2478e908107a25364786536f94464aa488288931132225c44492bd112a3c148a28dc5112212f45068c0f15ee41d48a485a91ece322461b862317f631dc654936f152a413482c916926f63e54915916d10e2522a8b6cca922da2252915cb21274d60262d48897112a0ee44448899220a224c17e8623112260246978d351a6e48ac02a92c50eda59247bd825d28be5e5c74c92ff2712597caf290811ca258448ea907909921adc34f92acac93222402a80e50b52225c8828893112222641fe86231ab64f84a2f97971d3259249e852c5a6563582915d105112660245d593c319522bdc51192a920ea452444a8f671912222495e8c3717f631dc5df90671e0a48ac8a28f2f10e245ac9a8945f22e228345558f952d165e44607948ab0134414449889130124b1412e908b220a224c44a8897112222642d482fd0c4621c497b93271a525392845cbfb220a224c51192a91122188c44c8897111222542d4936f152a3b448a28f2f15ee41d48a48bab22d64b1412f9325301e54ac82c94011f2a32a47b38c89186e31dc590935128be4e9c5068aab17665fa48ae90fd1806303ca86d179182e4f64928950ca413224c8028e55207e48241c58f38a243222402a889911260bf47c791211d1a4c9c6ac908b27a20b9c07480e71de24a448029708a58b44144498a23255222443118899112e222444a85a926de2a5476891451e5e2bdc83a914907fa60245d5916b19523d9c64492bd186e2fec63b9375258a01d488a8c0f05c23c444388b2126a2517caa08a0d155650048268f95274e2eccbf4917927b2460c93e8f5b1d12414c65094b327be48bc8b28c25182e0b646019325284d4b169f085a91132441444982fd07fa579499597971d2a420472891d5258a41e47f44f119112029444c889305fa0ff47c791211d1a3564bcb8e9927a203a407392911e214c9eaf288991e3a3a54bcb5809a0ce2efc882889314464aa444886231132) (ReplayFast.packedGroup 6 0x419c83a8a2325522bdc8a49105112e6024449889117562c8476c91711f2a32a4a2f8aab1e6a45b464392bd186e31dc607917927b237ac7bd825f264a4f4c1d492a3062e2a5481e8c991b1e28348c18bb31dc649f4baa96291dc2300c8cc919b1d125af4928905318f64f7c8fc8ca0a7a721b44358ca911320bf434d85a9190e1dcc33f972f0db65bdc37086e30c6a4f4cb9891832439574e9ac9351141a413cb4597912d0a4e9cacc8bb32eaa300c9bc54fb8ee619fc44492bd14462c84a2f9359155632a49bc968b18065e44a7d53a198ee224c60b925127be4ce4a598c7b230e3e4c93e8c251dc21d64744929527414ab62d4867f2e5e4ab442c867f2e5e435ca2295d329fa5dfc9a052adadee1b6a9bcc859181e543494a84a10bee4914ab493969bd722240278e5928be3cd488288931132225c17e869b11223e84c0488590b5245b43b9867f07fa4dd46da8deb0a6a186c9cb91f72dee5acc39a9225302e0b5416c84a726f25cba6f5ce5910da21aca2f910511261a6c42c85a90ee619fc31197971d32390c3868709272e13bc28795d307524a8ca298deb255a0e1c78197c11d4a06c4bc755d390b219fcb9790d70db65c2c3ef95d29e6b2fec51192a9112e2c840a88a951da25b7c44c9075220a224c4488f8f2d0a4dec7ca8dbb05fa1a6c8b68c87301230dc1fe862318ee32a479a8d2f278601ecacc917727b24b7412e934526ae4a8c6fa8f9f2306487296ec15b2a72226279ad809112e32a45fd8a2325522c840a88a951da25b7c44c9075220a224c4488f8f2d0a4dec7ca885922da321c44492bd186e31dc5d595991e6a22648828893112e0bf40ad92dd1a5658da79ad549141a41349d38bb32eaa300c79a8e5f1c5a303ca86980725293cd644c889302b60bf4b1b5533a7be54cac03c4a12a3717dcab452dd90d6226451192a920ea44144498891112e3e3c0a88a951da25a145fd9599175660242d48ca916425b7c9bd8f950c463ffc31e8dbb05fa1a6c44492bd186e0ff463b95e504ba4dd4607917927b2390c3ae934525460e346fa91c725ba36849178e372a354d160ea90f49c8718d431e87730cfe5acc7f78e430eae50a28b6d8091112226444b889122da56bc9a2870f055a579409a82410ee619fc34d97331fde1aa4a2f87730cfe5c5cb0b8e5120123974c038f34a68b22648b6841d11122244ad78897220a224c17e980907fa45f4a6b94b503964d1444995e507260e2c9385345ad464d6409a82410ee619fc34d84c92e665714b8b9617268a39448048e631cbe3cd477c91e91ca61f049205345826a09041dc8893268a5c5c97090051ca251fc7058d9904ba505c79855c5a6ca15bc8d5516da20a224c7b38773177e288c9548889257a226444b8c3711222fec63b8af720ea45248b6870f055e0ab460795e5195257146978d351a6e4f0c5d5869b20ce12f478292c5141a451454a904d2456371482c92d12b622ecc8b5937b245e573cbaa93df22ea300c9259383182e49f47c98c7b23f24ce49439678ab8b602433f877322da216438792452896441444b85a91952303cb598af7177e288c9548889257a30dc5fd9067097a3c1450691451b8a571443893351642517c6b99059274e2aac8b892d11f2a2eac5d991272d99571644c8891097a28346548c0f20ea288c9548af72292222495e910511260bf41fe8bfb18ee5b94be68a95175645a49bd9599209a3e548bc922b27b22eccbaa8c03182e49449ef933918f63e4cb5e8c2323320acc3a995c52f322aac8ae567990e259e2797ce891eb5601e3e0937ca2db41d451192a915ee452488288931ece2efc44492bd112e30dc5fd8c7722da601c69b93c31756419c78291451e5e45ac8b88f951952542443893511642517c506954115565664b4591772f224f649d38bb32eaa300cac493df270649f47ad8e8920a632848fc8c7b1f26303c60b550999522fec5df9067175641d49548af72292224c8a28f2f22d645c47ca869b113231dcb7295092eca303c54a959922f248bc9ec93df267231ec7c98c1718065d5471b8bb2b00f2bdc44b910511262efc51192a911124af461b8bfb1952419c78291451e5e601c43893511642517c6b98a0d2a822aac8b8968b2f223e5491592d117562eccbaa8c03181e5b32c03d1051126288c9548899112e222495e8891301245b478291451e5e419c654907515ee45241dc8bbf05fa30dc5fd8c771f1e3e84b72950930165d941a58419181e2a545d59599074e601c8b4937b2b9e45e49ec8a231112224c448889907fa2fec63b945f15564dccacd972b245e4f7c99c8c7b1f26305c601975517665bf4b0a958703aa4c1a71bcb2128be4e9c555904d2b362834b7e876b1c6e497ab66c8931ece226417e889107fa2fec63b9179182e4f6492893df270649f47ad8e8920a632848fc8c7b1f265af46118c2523321d64ae2944b22ba2a5479397e32d9945b688288931ece602451192a911124af444b8c370c462fec63b815b02a236ec590945f152a2aac768959b228a3cbcb6f954126f63e54654916d27862eacacc917727b251ec4389777141a5e449d38bb32eaa300cac493df270649f47ad8e8920a632848fc8c7b1f26303c60b547b98ee2fec95496df11264dec7ca917727b2226417e889107fa3e3c7d08341181e48bc9ef933918f63e4c60b8c032eaa)) (q (ReplayFast.packedGroup 6 0x36c41688f10a11b44144498f8f111201541df889905fa4232771d04d274e2ecc5fd8899255241d476896852fd219fc42c8af722ca4de49cb8c0321fa3b8cac3946b24ee512c7ed951aa11b3ea414b908d28be356474d8d752a393cd644b88991112224479a95af2d460ab4af287730e1e4c7412098090cfe441444982fd097a1a6c7f7916d1a5e34d469b8e6300f603946b393f7112221c4bba901305be4f129fbd32b2d924fdc82b90dd20c62024804804f20f23bf4a3e8eed0d5a13d40978fb32e3545b644498090cfe3cd4b51870f04824cac8b688592e9d45b634d8921301244144498899112e3cd444488912b5e0904b5182ad2bca32a433f87730e1e288c95e84bd141a413c8338c0f22da321c5df8c3717f631dca9a9733164249348b88f9522ea4f648c1927d2b0a3d6a7d9c59926e5359e44482410396472c9c4804f20ad56167449053194252cc9ef922f2b325504b3c8859248a512abfccb21209a5fe4ac257338cfe4864aef81290dca5ccab51c8892d4603948828893112222641fe88971e6a1a6c12095af0ee6602433f8d6704ba132c9959057009e39448e58e5d20424e5c42e931d1f65359e44896a31cc6226479a910511260ff4444869b099209043b998090cfe188c9ba8d6705be4c7438484cb265638b48f4949b27ee415c8a7900928fa49043df85df0e6d5a8e5d58bfb177e419c44b88991e6a4414449889107fa0bf4a6b96a3097a283492691711f2a288c9548889257a413c8a28b21085e10c48b68c87186e31dc6078ca91f1a0e8c1d48a952ba2413483495412b3247d464c95352afa01248c951f5a2f24f648268b2117f62244a869183180649f4baa8f5b17663a24bfb97f920a62aac65091f522813e368828891112e3cd4444889311320ff417e8f8d04ba4dd486b94451b5a3954778804923253e368828891112e45b479a8889112622641fe82fd2d46535c2188ca9181e2fec5df9067097a283492691711f2a288c95e904f164210bc6438c3718ee4cac7c68889220a224c448889907fa225c17e8f352d46535cc0495af048245b42188eb109964cac25e867f2672097c15d82bf2b8a52d42d6902110ba390c34d87730cfe39946c496d310125e02721ce431ca9571634d82410ee619fc88295c52656362472a8ef11aaa43748fe8f491d814ce644c910511260bf444490d7288a36b472a8ef10092464a7c6cc231b6245d499293d92cf25504acc922f27be52cc8c3927d1eb63a248298ca1193240d4a9a957d00923e347ce5781a72e5eea6c4c12923fa3624bc05679a552451483485a92669390e9cb974ea3274cac7ce8f8d83f6083c8104eb191122244449815b07260e2caf2825d238e4dd4a228da11d6239547788f8d00920bb484982e123264cac7cb4f35b01221643b9867f11223cd43878735094e404c607907514464aa457b91490b5245b46438bbf11124af461b8bfb220a31dc4499067097a283482791451b8a2eac8b591711f2a390c9e1807b01ca0b7c8ba912b27b217ec8248aab2d165e44915905925a22ecc917975527be300ca598c17230e3e4c63d9287287a32a4b3c93389c872efc8338a232552222495e904f228a371483a8af722922eac8b591711f2a30dc8828c771126390c4388b212ba653ea721d105112619fc3b988590e1e491494a8bbf20ce288c9548889257a413c8a28dc520ea2bdc8a48bab22d645c47ca8c0f186e31dcbe6959922f24f648c194fb0ee61a6c7f787690eca21648098c0f0cfe49142d48c3710da32a493e8ee11d12414c65094b327be48bc61187571c8650a48fb908528fa3f5c6f455d3aa82566279acf3510e2517c6b98aab22da321c5df8a232552222495e8c37220a224c5fd8c7720ce12f48b88a0d19523e54827968b228a5e449158dc520b24b44ae993c322ee4f645d58bb32eaa300cac493df2966461c93e8f5b1d12414c9438c7b1f26303c60b55d397f6288c9548889257a3cd443884bd141a413c8a28dc528be2aacb45979120b248ac9688bbf1ae6419c8b88f95301245b46438c37220a31dc4498bab29f53cd644b8899220a224c17e8f3519526024ae98d2f11220ff433f87730d3601ecb7c8f9f2786419c7c7916d190e288c61b8bfb18ee303c5d5907525522bdc8a48bbf11322c84a2f8ed9155645c47ca917527b2460c93e8ee11d12414c65094b327be48bcacc8e9f2d0959369699766adf31194372974d2df25e8aae9cf35220a224c44c889711223e3c83a8a2325522bdc8a4916d190e602444492bd186e0ff45fd8c771756574c12e93752c9a2eac88288931132225c17e869b20ea60248b68c870ee6288c9548889257a30dc44883fd17f621ac4368ca9255a0ea454a8ed12d0a566444983a9152a3b44607906720ea4aa457b914910b21dcc33f8bbf17f6224463b8b2128be3b6455591711f2a566c8bc93d92742300cbaa8bb31c6e5bf416c958d2895593625e8a0d209e4514b42964d22d24decacc8f9529f5574e8828899112e60243b9889311223e3c5d5906720ea288c9548af7229245b4643867f177e222495e8c3717f631dc590945f1db22aac65491711f2a574c8828899112e224c17e91c9112e2264882889311223e3c0e488892712517c55591051132225c44988911f1e41d451192a917f639446f593d304be566499297672d094f4e4448bfb177e) (q (ReplayFast.packedGroup 6 0x224c44a8f671912288c9548889257a413c8a28dc522ce2bdcbe6916926f63e549958c77264a303cae69179182e58a49ec92512332460c9ef91352d7a52cc25395912b6a4674a9b859f1bcd3cd62628f34afb319fcbec4f3591123cd4846824121e616a4b0c88991112224484695af112e3cd4882889305fa188c8ff93690a66520ca3385592f2d47fe8828893112222641fe88971e6a0efc4448055211a0904b0c945f23fe3a6c1069020a8cf0ab4ad783bf28a63c7c89c8eed2102519a9b4c89911220ab43879619220a224c311889711123cd484695af26d2303c1208055077e602451192a9257a30dc5fd8c771556585c83f903f190e3bb4840938930261dcc9558a9517564864a9a8ed1097a45145069167209a41a48b58ca916425504a008f9522ea4f648c1927d1eb63a248298ca129664f7c91797e91fba512c33f88592489519eb0891d520f2407a6d6d0811122224c9c48e5123aa4aac83c8e5504be36c46d682d705a2434c9488f1f035a5c6ab0cd1051126224444c889711123cd484695af04820bf41fe815b02b25794776956d210209741c590f9288a586444b8dbb0c460544882889111262264444908d2b5e579412e82fd07fa056c0ac956d071643d478f9453288a3cd4776908121f23bc472f8055077e519c2d68e2ca8cf22247ff932b0ab23e7492a820928cd58668798e54a6d3090402a83bf05fa4da4a418d2d02b204bc74e9139033214ccb0c508d8ee6602442c85a911122244311908d00f6039478c8e9926565e5ca6593590a6a13247e993971c5a3fbc33d93b71e0e3ee425382df03b244aa78cc6231132225c79a85a9211a3c6444480e51cc634dc69a8d2f00aa0efcc04910511260bf44488d5b055a5de26add08d0c46226444b8f350b523c6444480e51cc634dc69a8d2f00aa0efcc04910511260bf444883fd2ef209746ad932b27a16086c108fb8aef32224a2f977926b2188c73c870d0e124e5c8f48e5d2656597c72890812cb939e642c85a91112188c264932b2cbe4f449b184a70cea19ec73c8e5723d238b42d08e5d09de35eca294f1991120394882889311220ff40ad81591ffe3bb49958e9927a23c64c01c1591a6e34d4697888930065792846d80910b216a457b88891e6a015444b83bf14464aa495e8899220a224c61b862317f6224463b908d0e1e0abc1568c0f2bca5f04a2592951242132425e8a0d209e45146e2912f1d3208fc12191f72f2e46ac59093351ae647a45559541274e32a433d940317563e54bf48bb322f24f649538e61210a47e2953cc77181e45e49ec8aab257a226444982fd11224a9cb41960f1e720ea454a8fa2a25f288c9548889257a42343878bfb112e602479a889911220abc60782ad2bca216402a83bf2f82512c8828893252a248425e8a0d209e45146e2932b0b5230dc63b8b2128be4cd46b99541274e2aac81f977928063e546548bab2fd22ecc8bc93d9254e3984ba7912f0cea129c9b852a795ee4af444c889305fa22441fe8bfb18ee486472a922f04be4f7c9539383152a49f4ae68f5b2b1e3a246018ed4a11b602442c85a915ee222479a8897077e288c95492bd220a224c61b862317f631dc8468e99047e090c7ff91f7240e5e5c590945f28964a5429a853715564e5c654976717564514b6f8dc52a8250047ca8f8f299613247168a0d1fa6397c33d9335274e5fa45d995691cc242148bb93d923f155a65d58b2110b2481ca2592bd2552517c55597672996283499a93a717662fec8a28dc52a825fa4b6f94011f2a224c94a889905fa22441fe96f72ad2469c2a186bb2f463dec03a92a6aad32a547d1508da11a22240738e611e6a4cac9e884a7301216a442c8e7911324414449889107fa19fc34d975b26925294716875f1fa255a49ba90372891423644b8899211a517c2178431301221644448f3500aa0efc882889305fa22441fe86231d924414448889311320ff444b82fd1e6a0efc4448055211a517c1c59497190e2eaca9a8921301219fc44b8ca91b764cac0a88a9526a228345118889257a413ca2f8aab2d165e449158bb317f64aa48a28dc520b25fa46b994031f2a4d64590885915ee3cd402a8c37220a31dc449937922ca300c9cb90fd0a1e4274ac3946b24ee512c7ed85f71d593b2681f97791caa097c6d882d91b5a0b5c1688ec921ae434c94892a31e3e404c0d684c90e1247a485151f9a3f2300c87e93bb22b947e6ac493df270649f47ad8e8920a632848fc8c7b1f26303c60b4fa398ee303c8bc93d92d662eac5558af71132224c17e8bfb112257348b2958f190e300c8028c1724a24f7c9c1927d1eb63a248298ca123f231ec7c98c2324320b5416e968325223ce27c7c89911260bf41df889110e23e3cafa9232a50f47e494390531d123e8c7ad5497a41234e4a4b508d924216a44448f35112e2264882889311220ff43118f8f1f4242340739685111222440ac8dbb265659549e882e91ab23abcaf290811d7e09749c7842126ea36d4aab56859112039c02a83bf220a224c7d4829726563a82846cf351122225c8469105112654d45fd88971642222495e8151152a288c2d489212a92283482693a728be35cc44c92a920ea441444988911f1e3b44b4294031f2a2aac3118dbb26564d6479a805530120bf461b83fd18ee32a45d58ee3190e4a84890932704be) (ReplayFast.packedGroup 6 0x597c9b184c9210239447158f152e0d4afe79a85b110a6225c6b0886f28be35cc5558b21220a224c4448fbd00aa0efcb8e8a2325524af43118bfb17564afc44b88951e6a1c2c4489105112621bcb738fbd175616c46b08e0919525c74a2f8d7315562c8457b8f671912222402a83bf14464aa495e862317f631dc0a8954907163ffc54a8a0d1d323b448269497228a41a482c93a72c2a5004bf48bb32b9a303c7ca90fd18063df295fd7c1257e5d9c8a28dc52a8250047ca903f1f162834bea93a72fd22ecc3b98e0910de22247c58a0d0e16224444996e719522aac5908af7239a3984073971d112a214c74c886f26563e2c26490970a6a3f4c8f4870b30025a54b5c8f151f5e3db483c92e2a39b22545d588931ece322444492bd14462fec63b8c37181e461460190fd2b9a5a2454a503f9e6a16c442988971c1251e4882889311225c7444a8fbd2542517c43793590e165b9c4448055077e188c97f8f6b271240fc8e6974f036238ac26491e91b5a394ab38d6710bd56086c009820b0073ffc74c98029b5b13bca29503f80aa0efc81f88951ed64bfc4498891254221bc7868e55292e4a6c6df92a31b5a01d46c14f7d986e46126b0c7730c46222479a8d61220a224c44a8fbd112e16c474c8fff1efa1a9cb8e8fe1074e602c121823f0e1621bc44898011f7201ec7b782db22113ee63118f351ac2441444988951f7a225c2d88e991ffe3df4437945f2e3a132484b91e926565a52884c2d311453ebe7d7907925c55a56385889110de5b9c42983bf11120a5c14a86772d2a442493193db094e1cd2884c8911caa44247dc4d618ee63cd4385889711123ef44489105112616c4b8e889525420154a2f92ff27124d441df8623263a4bdc7288d61203a1864ba092329ac33584448870b263a21bcb738075222a3dec4448f4d28321a6cb8e889525424e2442983bf2ee6498cba793fd2cfe1b0483c82972c261aeabb9c8952cbe401409590c90d025dca6d1c4c927e75ecc9f94fbd9e6a1c2c43793591f7a5ecc26493f29f7b3ef45fd8bbf20ce3cd425e8a0d10de49348b88f95164216c43118da3267a288c9548889257a413c8a287730e161a6c9958891263a441444988972e3a31dc44a8c891ece303c7848c3719523acc6978d351a6e4f0c82b96b522ea402454a93d9243641348c19069231655047ad915720a63284a5993df245e4b448ed97f89d673cd44298eb311223cd444488971b46441444986230b625c74437933d1f7a3c2444a8ca9186e1dcc38583b9181e3d9c6448bfb177e419c25e8a0d249a45c47ca8b21257a288c8278c7720364244418954f200a57c4340873f248a512cb3c95412b3245e49ec918323163d6c8ab9053194252cc9ef922f1846486415987531e4e5114869979907165a0a759cf3510a62c8451192a911124af479a84bd141a413c8a28897112a368c88288930c4616c4b8e886f267a3ef478496e5152a41348349541243632a461b87730e160ee46078f6719122fec5df9067249a45c47ca8c77212220c4aa790052be21a04922944b2ff24b448c28c032eaa2eac5d951dba8d6476a784c895026a0ee43b988890e1621bc34d932b097a224498e95af28aa0f5c78490612bca3d349cc8eb30d020d841388ef11d863864697807b20ae4b1486e804f227d386644a83b9026a4e6470c85332cf53ef679a886f26b21c2c7de909309924fcaaa7c3b91112355caa7509391123cd444b8895220a224c4488da30ee61c2c98e945f2e2e424aaa7c1350b62188c99e877311121c2c34d932b1ce20124ba793430cee5e5c716954f09de4954a294fbd9e6a368c44888972f66366c44a4da39e6a21bc6d185b110a651e4882889314464aa444492bd097a283482791451b8a419c5df8bfb18ee2c84a2f924d26b25504555917119525a2c7ca9791274e4b4461b84c91df622546448f67181e4614601975517562eca95fc8951e6a1c2c4489105112621bcb738853157a5854a259325200a5f046d88da1031643226d1c8911b463cd41eb945510de4afc44b97b3112a222425e8e090e16441444996e70ee64cac98e85b12e3a3ef403e94ed1dda34fc97193fd21c2039480295fd03ba4c126d1cf350e16224488288930ee64c746d1825d2631368e79a84c91122214c9958da323d25d6cb9084a721cd5c8688288930ee63cd43858891263a13246d191e90cee608444b97b3112a38244378f4d257e3ef4b908889097a517cb7385b12e3a3ee49bf8d4305aa0b74bd24da397f6225c79a84bd141a517c555968b11124af4511904f2f2248ac88288932f662254704886f1e9a2eac5d9975518065b9454a92bf1f7a5c8465492a9228a3714be692d1186e5f7438588912dce214c3b9869b26564c742d8971d1ce2188cbcb96011b463a6431e807d26fe350ca0c9591226a514c25384ef2eb638b26a1c3b91122224c03e94ed263239441928d431a7e40fc9fe9306a57f3cd444b870b112244144498773263a056c0ac8eed257e097498c52bf9e6a21bc44b8dbb2c0216c43118fff0c7a2224385932b1e9a32a461b8bfb144612f450692a9257a413c8a28dc52f9a054454a904d24564b440ad889102b23bb4bd9910511265b9c4298e712bca01d4a0c92bf17562eccbaa8c032fb62244776926d11115f6eac8945309de38b4bed9134ab23517c5558b21220a)))) (q (q (ReplayFast.packedGroup 6 0x1314b3c914110de1c2cb6c8da2a2833cd4444910511262244445869b112e054444c9141238a56bcbd35141a28230dcb3c88590b523cd454b931714463b448a28dc515ee4414449916711124af4445889702a20ea4654867f0ee62efc9398bfb10d621b4438869b2e5e42d425e98172e9a2834a46904d2f9a48ac824916926f64b445558f9522ba2ed45e39329180621c42d48af718ee5bdc371863516425cc495291772b1254ca8a0cc372cf221642d48f35152e4c5c5118ed1228a371444b888b220a224c44492bd02a23ccc654867f0ee62efc9398bfb18ee450461b967910b216a479a8a97262e288c76891451b8a225c445888902a244144498f330cfe1dcc9398bfb18ee0ee49408b2124365b7caa0952b26f64e9c7ca92d122ee4f6425e9755220a31dc2d488891e6a222c44b815111263cccb3c885907724a045fd8a97262e288c7688b212dbe45146e2954126f63e54939921b2a564e9c968917727b25bdc31c9594aeab3d84aca5141990e450425e8bfb1e6a2a5c98b8a231da245146e2916711124af4506904d20b245a49bd8f9524564b4461b85a915ee222cb3c9273220a31dc44996f70dce1b9431c957f15563e7c8ae8bb52eaa300c607950ca2832f547b09817097a2aac9408a0d22824134915980d16424b44a9d917727b25652a99d19b27b254cab3cc4c5112a4414449967905ea225a6aec88901ca34dc44983a900aa5ad46ae93db05c60b8411f8243010a591477f5679acf23cd48828893112a222c44b97e3111221bc38587731e6a222c882932b11224c7425e889307525b9c7f357ab9a6a34dcb6456799112225479a888b11224414449889907fa59e41e1889702a20ea488092b52f5634bcabf8039033e43ac15382a9217e3bb497d92a11f4240849c48d7b0862356490a919521994a169429480af57224444a910511263cd44458889113259e444b83a907fa5ba40a884bd2c4a5eac7938db9112a22240a883a91f0a0f0c7f287732d921c3c950870922020b849958e2d1cba35ecb2f8085245a08fc12193db242a0a5c14d90cd07a63a3a6dcd32b2d6959e644c88951e6a222c44b8151220a224c1d48f8511223c9c1dc8773177e589454b8a231da2222495e8f67191249cc5fd8c7720ce1a6c65490b1186e12f45068b21209a4934b3c954122e23e546dc8135083a355c6ce95fd258a359cbf74db9a74e36e4968975518065cd279ac4c51e6a3ef49ac870b10de13249f94fbd9446225c88288931e6a16c4b8e8fbd077e35cc7e68895026a222402a886f0c464cf49a1932b286a590c54a8ed1264a303c7b38c891ce24af45fd889118ee2c84bcb945b2436283492696792ff25504a018f952f0644144498623111216c4b8e83bf00aa22549a1933d265650d47e681352c864d64bcb84c92be257947cd954b1a620d84904838b0ab25fd479c5783af064a4c3208f0b1c1232a45d597e922f230dc9ec918323163d6c8ab9053194252cc9ef922f24aa5aa2785c86f112a04d41df88890c4616c4264910511265c747e68055267a4d0c99594352c865e5cbc1855928a63c7c9498f0b26b257c45908a23257a4c9454a8ed128b62834b3c9541249a486cbfc94031f2a303c7b38c8918ee5f74aa58bab203e3cb4bf49079210a45e48ea922f1ca245fc89c8ca9270a46ca92acd312df54e1661b9384abe3225409a8e5f04d2394caf884ef200a514c2ac9254aa9716c44448895077e4cac88288932e3a3f3499e954b1f36022417482e7275a0d849e884172be203a414990ba9ae73cd48828893112a3d9c644889714464aa444492bd10de2fec63b8b2128be2aac6b996e5278635847048c3726a22834827968b2f2232a48a2906920b24e9ca018f9517565fa48bb93d92306462c7ad915720a63284a5993df181e48ba6b0d6e52786358479a945f1ae62aac5909105112622547b38c89112e3ef42d8971d14464aa444492bd17f6224463b8f8b1ac23cd444b910511124af45118891175655227c5cbab1f1632a497b8fe1181e283461b904f2d165e448a2906920b24e9ca0097e91f2a45dc91793d927be52ccbef91b2adcb3cd4437945f1ae62aac590870b1122441444996e710a62bdc44a8f67191222247de8055112e0efc2d8971d14464aa495e862317f631dc5d596e51c1230dc9a88a0d209e5a2cbc88ca9228a41a482c93a728025fa45d98f952f8230dc5558893112a3d9c644971d17f6224463b815107163ffc54a8e99181e525c8c29615297a300abe0d7c12896303c8c28c0321fa573454a8ecb2fc64a6ab72c897112a3cd44489105112621bc7de8bab1ac2517c6b98aab1642214c57b8f671912222402a83bf0b625c7451192a9257a2fec63b95492f82512cbb391451b8a5504a008f951f1632a497b96e51fc2303c5068a95186e3f74ae697e9176643f460191852fbf0f9477683d72fbd5526437945f1ae62c8442988951ce24aa42d8870b0c46056c0a881591b7655247ff8eed152a5804506863d2122303c768904d186e20c48a2906920b24e9c654930d28022ecca278f2127e13586a2f8f3510a6225444b8fbd220a224c2d8971d1ce22224385886f0c4622449508d611c1251e495f8d2f1a6a34dc072980325fe3a649959097099214d48f48fd31c5638a4c10877f0eea1d6c9ed923d094e59c297fc88900aa1c2c31192ff2712) (ReplayFast.packedGroup 6 0x487cb1c4d57ab365fdabd0c89307520474bd08ffaaea75254b644f8581ce0394b745639ac72222a9aed74d232e4f7ca7194b3182e44fc9ae8f84aad741b4ab59752a5035f24554888d262a4a02747c7730d361d9c3808762a597288caae8aa9111a5a2c940d2812596544a7c2d23f22aa3274a938f5aac731194b1c4db98e1e5fc2720c88d0c8e4a62aacd0672ab1446e5df9278a9035f24a40955cadb3223428888530ee65b64404867f2cee446c77d8e40a903283425d8a22a32b3c7cbf0535f8a2259dcb5e935e9ab34f7c8399588ad7b5b6477d5523a0ce2feca9196bca5431dccb6450bf834e3952b7bcbbf2b625bdaa86cc752a195b9e8339520ac8b44fcaff96b9247d54ee9ef975522ad603664e96b9233d494660b925127be39fc7c98ecd296e3cbabc2d4112f0a5fdaa86d02b227d56569ef9755a96644fab5cd6b918ed5dae745976aa74f5a9cbb5521bac9a5a9aa99ce9f2d4d51ae95e958eae73045477657f79a825fdcb9c9514a6b7303c9ad574da45e3b9c839974ca6b754f47738c1726b545368a691992c2a51acaef919ca9e31dd4a784e419c821f52952d4b328225f1aa32c77328c95bde8339174a91b2efca92948ca6535f5cc0d5289977e4a22be6cf67190e48fa967d4b3230e49f47ad8e89227e57fc64d9275259e48faa10d4211f613cbe89f95c31e5d523683390a4ae9b2feca905817a47e57fa989cc9d20b5537660794dca897456c8279145209a5504bf4922f1dce308c61293c32a421d64a2593132fad5cbe6a097b49f574f247d555c19da64b94bda95c12bb9421e8ad904f228a459c826916b2a825004b258f95184630949e197e90eb2421a8e2c88d155649cc989579195c65e44bdb4f559132372c7aa564da2b65934be44e9faaba4aa474f515999464562a1ecca3287957fe65195fea0b7328c82d4fcf99424562ae1cca1287944fe65095fea04b409489f517998fa3232a27cbb5289d49f6654927ca31732a48c5515599524552ae7d5cf22f15376a6e91789f2b3e548bc5175ab9e45d2834d4dd22e945deae79176a09b4134834552baa5641a2a71d4e3180954f6a9e8c04a05b40b4443577da0461ea4bbe4f699ed2222abc8d7912b855eae69797aa9cd350bc7345017af22405a8aed15d112d5546262888eabdb57b4aa85601ac02223abc8d04f2f2155968278aab262a5e44ab2888c9ed745a49bd52d3a4f64deaab2d56525a64b926aec82f108e20b28e1c8952e2e223474e91c29f573eac7294f459e8a2232827d04f2f914a1644a8c891ece460ca598c0f2509414e8319222a99b223455594cca66322340cf9330aa071a6ca815543836e550a80bd01724e65edaa66d27329993eae2858faaa45722649159098ab1f221c25e888e9be75b548154e059c0a142c6f9515d876e0bd4856522b929642428a4c29d216141668339596aedf5dbc44c5281a09a2bfa9aecf9326ba5b5278ed3091e3956b6ad69084a40b12842fb93aea2870fdc2099142ad734f5463a56d5a3365b52773cee724a1590e0f98af6a50f4bd49434f9ba64a5c0eadb9054af0f2b8c54a8af71dbe222cbc39312a51b1df4388928c9e8b067c7a25551910e12f444750f39ca64f2428595aab03b06bc8624ee98e16214cadd57b795c62a5476d8aeb11164b94769941125ea2b8cbdb9411250f4984a2555cb912e3824ae553b3a76631dc6549287186e3ba2c0cd3df295e5ebc9174f559b9e16ec7aa4f699ed260644524f879f0e2262a49d0672b2d5ed6aee97b529254a269448c02aff746dcbfd4e0198fa3802bddd2fb2f15570eae197bb303a4b2c9724f33a706461c7f88c88ab931e6cae453d59ece4f52981c25f26055eeebfb95c2a96352c4bdd57afad5e5ebaae1caf715fe5044ae197b6af93456cbe456799112288c95e92e4ae1f1c0442c970eac9b593476d54c58e161c3c8be52859942305ca1e8f931dc231ec9425061912a04d420e906127325312b87c67f0ee65c3a8a0d105111d5ee616882d711455af65fd88911f265af46118c252786466416c97b92c514a1e63b928711254416b2d91049e6b177c2f08734a1d73a6484b5105a20a224c87588972e3a0bf4c0850eb898a43ac79a888b220a224c8a096791112225c0a883a9256a368c7998889048243ca799cf332aa22264b8187910f2638b2799d1411e6a222c44b8151220a224c79990eb1f3622241df824100aa590c09790812d7143ae2628f352cf216a4445910511264504875889702a24814704967d0f261e4471650eb9e6a450444480552cf2222c88288931132225c0a883a91e664ad46d195511de232a4b5c9205086243ac99592812abe129c14b8fc4a503224479a888b111234bc44c9105112612f40a88f332d6a0b8461b8c772cf221642d483bf25022fec54b931714463b448a28dc5257a2834826905915ee41d48a491692456500c7ca8bab2fd245dc9ec8bb3220201549398aab22ba563c601958927be414c4488d2f220a224c79a888b097a054479982971ab9414e64394b3230e49f47ad8e8920a632847da823f033a3daa875c897228244144498f35111622641d48889256a5544b5c828502a23ccc77883bf11220ff402a967910b239548e090eb2afe4e241458fc5094e557c7e75551912622441fe888b1a6e55448758eec9b4721c490255519122224c12f9550a283)) (q (ReplayFast.packedGroup 6 0x14fcad78f69112a44c4644888f220a22348548533152e2aa429d853d272e1a6c3b98fef0ed62834a4096a72cb62fec98e9067177e30dc60795af1ed24af459097f32f4e35bc262932b249a38b451191710cee41347b095410dca56645d58f951dd2577c01c8ff29dd348bc9ef8e7f1dd2414463a57a7911e441444690a90a765fcc44a81c32ee144c644991312f4d39c633f853b0a7a4e5cafb57f3afe638b2854d0a91242223a854d5af1ed242a495a9003111e44144468e712fda4cac26484cb28425ecc91f889307fa55b421895630efe40547e694b52936397cc0991ed2f3e5afc835825f2d6a395415b9435040240827e6c88f1f9a4cac882888d2fda405444983a907fa56bc95a90032f2e46ac9ff91cb055a0a1487c825d2dba471ca228ef1234a3e5c0b29148a397224c1d483fd2b5e4ad48019101302647b48e596bf022641ac12f8f39216e420cb5a8e551b6602c492d530391260ea41fe84cb2b5e4ad480193971c5a5eac72f981323da5afc0899302aadb55b44495563911e44144468fcd0992132ca10923f11260ff4bd9932b2fda39c4ad78f6921524ad4801869b101219fcab195671f3e52d42d6949b272e5c6472f981323da5e7cb5f906b1d02097c7548fe31de25d4cb5a8f97116e06f414890bc9f3f42a47b492b5111e44144468fcd0992132ca10923f2cb62eac5fd95af112638f46438c772f665fb47388a0d249a2aa490d8a232656400c61b8c0f257a2c84bcb91ab27fe2a5ca4a904d1f3e577caa094012c964f648c1950f2fd248bc9ef94b32b863b8489f8e88aa1f224ca87825f29a538f671e8e091ff1496e17082bb24b550867b490a9256a508444a50a9911e24844479105111a42a4a328f691f9a39c4264923f11260bf41d494291ed2223c882888d2152519434d84c9247e224c1d483fd05fa5ecc9958e710ee619fc7b086e726ca402490696251e4e3e147cb9225296a53148be96c92ea63f2401c90bd0572059c87a5225911e441444690a91ce21a6c3b98f6928ca132491f962511260bf47938fcd26565e5c9ff97530e1e366aa14c5a9111e4cac34d888d0ee619fc7b086e110125194a78979728664ffc3139429292a212491293970a1a44648868e152a0a398c8ef522590125eac91295052b4942a64478895215221bcb9f50a9912a42a43878d9aa153223c2d487731ed239c4447931d112a42a47e6841d09923bac5df9067220a2234bf68a0d249a45c4554921b14460c1cb2d8bfb186e303cad792bd16425e5c8d590df152e4134aa090511c5a3974829964b26da45f4156938ca6db22547b38c8917f6419c5df940f26d9414e6118c2524321d6473290532e3d414644a8e5f23da44c49c650a9912a42a43878d9aa153223c882888d1f9a1a6c2648f69112a10747388eeb177e419cbf68a0d249a45c49958c892cb62fec3b98c37257a4c748548c75112622348338bbf1552223c3728bab0b525fb45118c0f1642223cbcb91ab21be2a5caef905127e542a67b086771c5a39748548eed006e3fca854cd9b11293bae44784cb112a0c1c3b9869b220a22342d8870b1dd65e5ca19931d2f56437c85483fd07524014b7497f3236e5aac9479392a153223c2d894331dd61c2c26587730d36224cbf98839236e5aac9c98d5d109a13cc7a090a91ec251bc3408e84a47f3dccb78528f89e63574742884d1e824a3a7b4c88f220a2234a2f888aa9c353849dc9596a43f222c6118c25210a1d3c3ab921f08ca1fec7b45769a89e223c882888d20ce1a6c40487730cfe5da4ae7956727b2421491793df2966447493e8ee11d1257fc91f8f93182e2eac99452dfa5be41a2ab6cd4d2ad938f671e82ad1dda47b4898536d9756549aab1c89307520ff417e869b29ae558cab6870f05720adc12f81cb02a641ac9b696c89ff33fe415683e529a93fe620e8ff929424cf2a6ad4d51dd939c625e888ea6870edc1839771294242b271ed17d1c7a4cf69c791caa627570c91f93129f9b223c8828639111935ce5d5935c9c83461c72092ce9eb7570c989d3131eb54d6644788990b624d6426496eea7db223c44c886f26b213249f653f3a4364134aa08c0f293e565c7745527afd249e4917952127be305ca93533b912a32247b38e049dd348bc9ef94b31dd23ccc93c927d26763f72a93cf932a4d390693e96b91c81606ec0d958927be39fc77496b924a13ef691793df15ee3ba4a5997d71e66573493e933ba6763902b9acc1727be4ecaa78c86d29e1549e73f94b71d9a549abf7d3d927be38168c194b32a4f49f47205155a2aa549aa9dd53b1dc1549ea938ee0a9f353e48e54e41a27e3d6e7448ee19dc235bc7ad545da056447493e8ee11d1244fcaff8c9928ba48faa87c88f220a2aa444492bd14462c847ee96152a1e4c92774d22f27be4b3c60b90672a414ae699584bd21ed5af660b8d6f24a23fc49d9567dacfa1324b5e4f2f981e31d44498ee7182e4f7c967d2cf296632647998f2ea1930a5414c90c8a51b1314444571f912a0d84b8f4f51a48e3d42844c88d111242249468531257142263858853111a2224844928d0c8e3ba47208e331c0a4ae2ad6d22f2b5a5d326d7cdaf11453cfe03d91a321ba4ffc79f50a791161fc42c390a6a56319c49584d67898a2222962cc0f243254626cece89227e57fc7f88c89247d487e44584650b0a) (q (ReplayFast.packedGroup 6 0x4e6cc0090e0a2bb361c0ef572f90de223a9a9c89507720c2c9a957cf90061fc4be7528795c6577494397b4aabb2b8c95491812aba5a74554888d11162a5479b959b2e5d354e4458d532afd36be76d92112a262b8c6d79152ad4f2eac59093a71db25a9c4498f6718ee5a74aa094012c964f648c1918b1dc2455c89f94b327be48bcacc97e922ba5fdc54a969aa50301e407290fead13224c20696889f83222495e94a714465e447ee8dafa20a2aa26e0cbab2fd15a6e8a9959b141a5a6c51151559126222c83d938cad230ffcb48580d911e5e5c9ff934aa05336148145141a2825ef44464da9a95236a4a6955ffa2f257fcc069154a17f06bc85f5105a20a223a6dacdb51b8236ba913c2fd2ae14c4ea599312afdf565ca9097eeaa775fa48c5922f2a7538164498c7524ea38126cecc7511262efc968922f27be49e4a908c171f2640ac799927d1b3a3b826a6c3a91a9a420491357cda27e5f34aff50a9911e441444690a90c7216a47e092810a22557cabd95ab1dde225c44795612cb62feaab0c88f220a223485492812ac22224a2f888b2c024ad4abd96e923e2397c7b98893299628349028d6b190e2a5c98b8b2114465574b6f8aa92a663714aa09075257a2bdc965941128063f0429f95cb18ee30dc60797689ddf223444788910ece1c04777853b23e23f4c32e8fef0e5a5262777c8910e021d9c2f9888f111a53c431c85a92f2e189c2e185c51dde43ec7418ec4a40b223c88290a925023dcc44983fd111a558444492bd0c7216a428895ab0bf6288c42c920528be2a5c4458af715522c84ae6906d00f608d408e953903d535ae4479105111a42a4a2f8a97262e2c84940956114465574b6f8aa92a663714aa0907511124af457b96011ee6224c17e96e91ad6532c50692cb2822500c7e0853f111644041d484312a8655ec29d8fd30a7a4e5c6d195cb07fa31dc2d48859240a51a431c85112b5617ecaaf84a7186e58947938f851756391c607917527b25cd45fd95ef265649747f35735986e565cb9a8bab15ee4ca4ae6961525415cd69179734add3223c882888d21524a042d486390a2256ac2e397969fcf3e147f396e911860af48954f73911a3dccac18e2ca503225c4479281111e441455490a920ea2bdc590888d28be222cb009217112a0edc183853f175614f429d9397186e3f0454b85a92472223c4908deea473224cb128f270752368cae592392df63f94a658ff7098a2834b53888914464b2c6e295dd2f56596c5fd57ab95ee22547b38c0f2f554a06b2d88909bdf223c6f7965b17f537be4479105111a42a490b8def16422aa4a2f85a91fee5a9c6e295410a7a14ec2628889257a288ca65888b2202580444a83b7060e14fc5d59397186e3f0454b907515ee4a0463a96b9075235ac7f284312a86303cbd55281911e44144469217098a288c59090a91552517c2d48ff72d4e3714aa0888b2c022eac83a94cb141a222495e8af7250250447238a9720b237bc8af8ed92802322461b8fbd184630949e1875922e655349184fbdadda4f646078fbcaf57283494094111c8e2aa482c915f1db2500464488951f2a494499495cd0ee65854ac397ab2b71550e445973b285e5bec08c9543217148c683695cd1c4937be447853d0a764e5c2d484c91bdd485e44789212152223c882888d0b5218e4bcb91a90992485c38485c721e5485e4479217246222544479105111a16a4183945f111656ccbf68889265656fca4a96251e4e5fc4b5a5217acb62242918c88f246242a444785a9220a22348d48639099237bca2f8a97164256ccbf68889257a288c99597970c4e187c44595bf292a2eac5068c89186e223431c85a90d361dccb2d97ab0ec62fec3b28c0f242e4c5cbe496df1552486c6e2954120ea2bdc940941128065fa47ca888d2ad65734beb981b2e62577c4019128a463596c4484e25a89e565cbeb93292fdf537477397eeac03223c882888d215240daa3ad4751ec140de3b9869b111e18e42d489210992132c81b96012f2e189c712880d100648c43b286e10ec63d849cb87330e625eb2918cfc10c7216a491888a521e6212c33b92052dd540de3b9869b0c7216a48f886771ec240dcad585610abe3cea712c4cb099224843b9869b1f8216a49118e25240a12842fb884b28da3d04a5650a9912e223c85484c511113fdeaae8ff7144542a685488912cb6223a854c773111e441444690a90a7614fca4095af1ed24ad48018e3d1126368c29984c91fa608d49814e3d911e441444690a90a7638f4ac18e2c9c7b3da4a40888f220a2234854853b0a7a4e5c29f88951c7a4d0c6b784c50ee622541db841d2b5e4ad4801888f220a223429d853f265612f42648e2d1fa653e472f981302664cbc98492c927325b24ba9901502e20a4cb604e3da56a56bc44a8e3d2006223c70488392dea3c7478f84c9257552064479105111a42a42998a970a7614f49cb853f186e303c7b49101257a2aa45908bbf20ce1a6c3b9965b263a52047f78bfb2d4e4e9c3b4876b141a44c490694f126ca19fc51190090aaa11cc7b0904d157e1b8c37386a92a823f7489b8bab2b323dac93c8f952a425d3460b93df1cfe39c4a4e8431276639a4aef81bb2bad527644983a907fa0bf463b949d216a0ab4a2e8f931846577c15a82b300725afc9fe5131911e441444690a90a66) (ReplayFast.packedGroup 6 0x31dc7b38bab20ce596c93c90a51122537493293d9181e57cc8c1935caec75d8c88f90632bfa563c8548ae315523a2c437939f141a5f24b4e97b31912131444492bd26561dcc3858fef0eda5a2c511976b186e22345df8bab20ce596cbf9916b22e222445fd8e5d246e3ec49118c0f1baa2c8484297912a825bdc93c92d12e9a54849ef8c171cfe3e4ca5b91872bfe46748cc962923ce57cabb1c86f2f663224afe958f098a222495e8a23273e283485481c315c630dc554888d177e224c63b8f671756419cb2d889117f64994607888b152a5574af997631642512c84395992a4a4c448bf938326b9447eafe958f111a107418387730992132c8db97b326561c2c7f7876d098a222485481c32cb639d4bf988910b7e14ec201911f1d0242bca1f8f1f2af2222a88fcebd223e432c9cc976d0d0240a4778888b1ec2402c278972cabfb10741839105077204d40e195fd1126563c447886f2cb6131425e97f31e9a2244444932b2f6639743b6840304823af4b1693991f6240a47788d5f1ca957f6ac783070d36441498d841d03860ffc3b9870b026a0ee4447910f10de13147f7939f11121db499597b304824e6477892e31d7a57f47a48fb12809497692e8888ae4f222c3159726ab17562c42c94b0adb34a64b6c560bac1622329f1c5d70bb21cd2988d62920ce4d6abb1c88b111a3cdc5548a952ec62c8c26284bd1112288c50692bd26215d8e445888d1e6e2a5498b91b515525584bfb8a232ec6454abfdc8372ff54976073925ca3c3461caff51dd899613248ee91e12bed3e0e42e8f8327c5545e3c69516a02308d40a8901122594f8e42c93e329755d466978d351a6e358abcec89307520474bce8ffaaaf7222451192bd209d444e889957aa847508c6d397509f77369c98c557ba05a1aea881c70b11314766aed8eac9a5b1d9c34d8762a15b13144445627911e589cb2d8890ac4f35bc6938d2b2c4e2264801888f215a34b472f931f240641ec42e94b511e24764bf283b722062234abd8894a3b321746b78d271a56589c44c9003111e42b4831886d10d61dcc34d91d91cbe589c6938d2b1132400c6b7888f215a21747dd9063111e21b44358d6f25461fbc8e991ef111a18e471097972206488c3b984a1275e491c3038e032d0e389c703875d1cd53eee15690631a5a18e4ad38fbb068a4f9c7bd92670c721a6c3b9886d10d6128492393af0eba510a933d22324ce4d1c70b51d9911a0ee444a958b0cfe142436d86e32d0e3be425091d90c6a3d74a52557baaf647c2881d063111a18e471083b7112a440c7a9957b0a2225242509252ac4f21bc44756a185c25a84b1390e4a96359dc284850f29615c3eb878ea69e8f21bc7a64dc38e1e5f6297eceed283135a68768d4f1ad24bf27dbc5050c0a17b26a0cd41250d38467088fb69f4f418c7d357ff901a215cbff4d8d9b1a36dc6e188a2a047408c7a3913d112e21bca9a888d0b6e214c8d48d7710de46a4a2f94ef25aa13249ff91b72c0135de4458d77236e1e149158e5b112a563c85497b1210236fca2b4d77822e224cac7840d00fa3bbc0f58d8b1ff5408e7a3913d112e21bca9a888d0c722aa42db95871a6a34c4811853f1aee4cac9d89797235213244438a0d27fe3bec8db807d2f9222546448dbf1126598cb448361023610344458fa51c16434c868945f02c254e41c68ae3204a438461b8c0f05820aec5fd8c232d4d408e7a390231b7e1e443c98e2ca0473d1c89e889710de54d444685b710a6563c81187910f2638b2811c895076e3e9cafa91a920463bbc86497bd111648ac79350c980fa3d1c89e961d1af243226dfc8530b6e21bc7a388971c1254d444691a92456224c08d9023227a34d469888952b1e01f4777968928ee0e8c1d383611116517caa884bd1af2077c444932b24de08841138dbf258238d2915d1b70e2e48aa777d3ff046a3bba811d023081a4244bfe88929e8f563ca9a888d291e01f443788530b6e3d1c8d48e8d0a6614ec4458235022e5024a0f961d1af2077c11490491e4a55d484c4e8d8b6e21bca9a888d2352523c03e88531e8e18e4bcb93ff264658746bc8e8d2d023c9428594eb1e3e077cb0f97a8a91f21bc2db88532152523c8d4909b0e2a1c5c79285cf23e25a7a746cfd52ae935e66be8d7903bd54d68829535112d55d61f183d924dd4416882958eaa6b563c1df886f098a222402a85b700fa54d42018e09265655d425e97b3112a04ac1838e8d203a4ffc11c823125b246c41ec8d8125f146c644a83070256100c1df91b1265a36146c5836d06ce417cb078fed25824b8c69e9538a03b5874822926eaaeb5e6c7048403111608d408b940902a255d41f1951c9b0336046c38feca5f34dcc97c901d21d554d62db84c909965bbc38588951912214c2db886f186e2b8c2628a232552460444492bd097a2834827969d22ce501cac38d391a6a34c4732922b213242444498c772d1244f4811953502365a641b08a952bd651dcb208c0f2efa529cb3c8bab2c564a8c5fd97b522d62bdca008edf2ade5fa47ca93d92306462c7709157227e52cc9ef922f210a1a6c77b56c59a7234d46988235022e05440ef822920925b12b00c893081a4c8a822c3cd07b24c8a8aecd8122b95996b3282a320895586768888d15523cdc6ab4eefa5b2222aaafc76b276d5a6e5069032a737))))) (q (q (q (ReplayFast.packedGroup 6 0x55446d582872bea0a148408eed2712439ca8884a72bd21a9ca3090b32eee439cafa888f0b6e5544385972f00fa54d42018055077e1dfc1738e7b0196035c3b197b321ba43fca0c8895047208c4777965f2f165eec9a7977b067e3dc41c690c4abd357a47788e551d42398474c87731ea136aeafe90b31c12223c2db94612aa21c2cb97953508060efc4298dab0efe4cacbd984bd0996132444a830723d6584c7ea8e5f28aa43e499b8269271e394c7788f7b112651048db84f11f5a4ddca1890ab1d0220cc1ec8413219e1fa41b491af05d201548828d2f258611947cc8e8101ae4f3c9c093ff1c193e667cc823f21d64b049ff91a2a35f46bc25092470e7618f4b684fd5a1665184704888f2c8236ac1df97b3112a0c1cb0991eb26563f54af3808521cd3f568598e09111e5184bd98895060e579c859888f28c25cbc995877f0e1601f4a9a840310a60abc87384a701961cd439d8fd500fa100c95c86c91cf54ae673084bd265643b495c90ff27fa3f449ff8e1a9fab3954a0c8f4c9ea31c2c4298f50abd350647a64daba166382444794612a6a0efc02a840300fa1c2cb208da51de216dcaa8972f1b560c4caf49351265659549ff93b71e9936ae8598e09111e5184a9a83bf00aa100c03e870b2c82369477885b72aa25cbc9c48ea12f6612f474c889523d65e5c9ff93b71e9936966d297f121e236ac6d0829e9ffb3bc472a8f4921b95186ac7946100fa3ff2a30c88f0ee61c2ca3088909ffb42cc201888f098a288c7fe84bd26561db461b8fd5112a0ee418387730e16563cb978c0f2bfa16dc5908e09201651541f283d7055e5a5c6968bfb1b8e4b8c8828ae3141a456c8c092bd209e5f9caa08bbf1756527c96990672b2e573c644889501ce3bc490c9399245e04c49ef8eed1cfe34fc7f990652f6e3bbc93c8aab2a425e1c60b96291f264782971d2e31a7e3bb472e94ed2fe6224a805d0b3220a100c7fe8fd5112a0c1c644958f2e5e4af4805905f04725064778812b208a5874996500ba1664414201888f098a288c25e8a0d209e2c84571915b230257f4bf392d32a824cac3b68c372b1e2efc95c900b25c6222cbdb94ef20f256c45559787291a5494a6e9333112631dc7b393d92306303c5df90671ae5371e44a9105025640a4996505fab1e3f5444a8ffd2166100c9ab80eb01d20ee41838e0920be371c20c82432f76591c0e480cd219622541dc812b288e4cb46ca8d7ea1975064778505f911e563c7ea88951ffa132485991050806039c072935726561db41dc83070ee61c2cb9785b710a6417c86590cd2b4643b46d38ef1217e04ac99690cf208a1a046ca8eef0e6a4dcc2539652a19b224c1d19476a197225482f80eb01d2100c99092fb219643340958ef11b3e5962999c88b111e13243b684cb0e1616dc42995a3236e445487693331ef6392c9be85351f5a13c484b90a10c7a18d42ed87f11b913ff6b978f4c9fab5ecc44750b3a166223aa8bc4c5111142ce43790b31116545c7ea88951ffa38249cf958f11265a446a650b3aa2e16dc44686392166425c9ff932b27623f54afe888d0c7238247fe958f0e1616dc4298773248e42248a090b32532224c1ff8895076e0bf4747869b1e9a584c77c88910eda46e48dd97a320464a046a783d72cd545067fe88932b1e45041ff86a7050e57d479590890ece46e49db8891264651cc97e8ef0aa2f545c7fe88932bfa16dc44686392166425c9ff932b27623f5444a82fd0d364a64ac78893111a214c38587732112491c95887632c16395c3b68e811cc25134239928120c6401477c8e92aa2f3ff4ac790a9111a18e42db90b3212e4ffc449888b2d224eac8aa8e8f11214eae44983ff05fa4eaca8b50b38b6e3ff444982fd2b1e22347048dbb0a66222c85490b32d220ffc77794d3258e5e846cb93ab1ca1545e44581532f413ff644785b710de46a44298ffd2bfa545c445888f2b1e39d4bf94ffd91223ff46fb97fa9ceb4e7c201888f0b6e223431c886f2486222473a8eef10a614ec28594250bda50240ef932b07ca4964a5c94191e8d545eac7951711222234a208853273e1c2c03e888f0b6e12f443795511dde46a4444932b1c5a1e34416877326aa43fca38889100fa12f4a20870b10de4d54832932b205a16dc71684c90a6618e478f81750f1a1c2cafe944110a61fdc34f963929fe528c9238e56a8e351c41f294231de2408c9075355a6aa6002a8bc88f111a14cc31c85b72f2e2234a20870510a616dc30b95171c5935a69918d68ad4b224c88283ff03860bf4ac78235075236a408e939d2d495e86ac7888b046a5e82afed5fd112a5ecc44754cf952a2aa4a6784bd14194f169e280e5042e0ac47638f3eabfb223c262958f2bfa5a2c4488d9b055e51544448e9d076e10741838889204616dc437939f03863bbc7ea932b2b2607bc0f681f1273253da74ec88d1d3a0904787568bacb6223a9cfd0a92b1d47868cc94b7233a4782afec88f0d3621bcafe8aa92b1e42a45718e8b038630dc4468bbf273e1314506888914465a2cbd997c9257a3224b4e8b212f224b4caa095b126ba1dcc26484cb236e5d8c74c886f26561c2c7f795fd2b1e42a444683071c12596c73a97f30ed21d944488e5d0b7e14ec2018fb11aba425c9ff961f273646ec78f80371a7e34f485391171f4e2134739535d9126) (ReplayFast.packedGroup 6 0x37349f65409a152223c96b9408b023223c96b9811216646dc9158f4ea8135024ac75175a2ea573c839973ca7db38b4447567d911e6044b3e5433a4f2462a7b5d0a9111e13144459105111a223cc088aa9152a4c5c79b9767274e4514b1a952b164255047b586230a662efc96b9103097a5f2cbcb93591d1e50cc9f695f3186e56c43208bfb252631dca4695252dda4c449ec95d598ee224c44a8c891ece3f3aaaccbbf17f62eacaac552d97f6303c7ca5635a2a658d4acd5409a37a3d32bded1052f7a2232a1eca9511163b6c8a9943ca60f224c58592f503a24c1a8a5d2bd2f6d3fd657192491fea452ab10ce7d2df658827cdd3c30ea63e6a927d7b12d22493a6a9c63921e5462611a825d04be39448c48e54aedb2244bd88eed2eda39429d8cd6f27624cac6a751e78eda1dac8f350c396425042b33c1c32ccd4c4e60b8f9326253556446804d1aaa430aadec8592b7940e6ac79101220a08d403e94151ca240e44478bfb02a2100c98c937505c2354ca048d53074a563c98c82e108064dd488094151ca240e48aa900317f6054408b952d03a257546b293eb10ba36341c2838927ce1a046d083491caa3f7c823552d82e6441408b958f00fa2b8c54b931723025e542018b2117563b648aa8ff1161654b40e1940f15ee5d64aa094011756563c03e823520ce3944801888f186e4d2c94f5409a812507c0ef94b51b7a3594aa293571a720884b0290012d8a10c47c1535782a2563caa29105080601f411a81df1b7a507c57b9409281e0e949ab910115c62a5c98b91812f2a400c5908bab1db2419c34d91551fe2394461b9301046a0544218838928264f9c8608da124754c0698f8f831b1a4c04afa8bbf22e24a7c60795410cfe1dcc90c97592f1a5b84a8f5301a0064f9c98086811b420d24a318e551fbe3a047a25545846a067caa2529fafd231d460792192c9648bc9ec93df1b3a4e0c840929f1eb5354e882958f00fa100c95e823515c62a5c98b91812f2a50548018b2117563b648338e51207231d44478bfb02a249cc61b8d53201e303c90c8e8724324dd48338c7516422fec5719317230230dc6b28e55097a368450693e7098a3b6c8408a232ba259e4b4e8bbf25a6405cbda949f25be5d72743cb0b2a5a070ca078af72eb25504a00964b27b236748408e86aebb4f646ce503982a2441420183a9023a097481c958f00fa08d46a9975ca82b4414a0a96912b1d5056a0a958e9eff531ca6d5415a20a100c0e4902110ba01dca968db7111e2fec11a9101014a50549168f7f26462c8460784a715ee19fc3b9976d05c21db434d94cd1a664864bc688090a22559c8ec54cd846a223c72a84bd29295e368828ae3152e4c5c8c0979517563b644498ff118ea30dc76e969d24225504a00964b27b25e34643918327d249f4506913f299a52cca8a97c6af1b0ee41a584192f194fa634d8bab186e4fa493e951f254a44fabb6c1c9245a029403b84031f765db27adcc872ea945e68bc8f5b22ae5ae48cf905aa3172fecbf74fcfa3065d528acd62f15ed5d56baa927ca87b4844bc25595ab2a49f290fcecd222b44fc93e4d699ad24452949d293243d3ff644380a71ff94d669cf9358a7db4e7c9f650a9a152563a926d24d2b1d53069cf98112981455e8ab943d22b1570e8ab95c31f9d49f68ab927d23155cbe925972f2d793e0e8db972f1f053eae2998faaa023404444556a1ad42221a9dad1052769479e8f38886a403480444b5281a502221a8aad1552b1d405e80b93149e9f46dc7a75517aa2e5cdabd9d7b31f9553d60e1972f29e95ad69cf876d046a4a04201807d2f62479ca4a8eed1f625064b5a976d022e58eca9c81df0c72397c11490f29f0b224c1d48f8521ed58f6239963caa7731dc449889519123d9c8c18bab2a7535065718d40aac32a54ab053159552223498a9790a2af455c7704f0790b23c1a7eccaab111a44147ec4e8b955622348828ae31d153a268ad9180a2af455cb978e88a44f5cbc9135023a0462262915d22b1131523ea478898a6275cbc98951b790a62262720d72f1c813816b978e04b0375cbcc0d4f5bae5e3d6a99dd72f26753cbeb978f2e9b3b5cbc6ce5527ae5e549abf7d72f2fdd3896b978e24acfb59f444c535fa6be2262928d72f24a150f6b97943ca4fb5cbc93e55c3ae5e570a967d72f259d4a16b979284a7675cbc9d94f87ae5e3e1a821d72f20855b3eb678898aee35cbcbb8566dae5e59b2810d72f204145beb97916eaae35cbcab855d5ae5e5752a79d72f29e5535eb9794d6a4075cbc90153ebae5e4faa98fd72f263d3e86b978fa09e9b3d3444c5125ae5e4492bd9c791113142ce41c88989e375cbc78d55178f262262913d22711313e2698b91812d3a5f647c45307881a4c1ab97c8972e5e545c447572fab1e223cb97964111215cbeb978e5d2166223c26597b3112a53b444984c9236e5674a3087732166223cb9797b3112a4cac098870b2fe25544b20831500fa54d42018853263243c41eb93530d024bcc14d926f0e6a4a74253925c9f773eec876572fa8c21c2c85991052e5e01f4201888f0b6e57f444592b51dda132cbf88e091cb6072405296912a225db44499423236e4dda704d4612bfa222c95a90b302a23824801951c9bc74ad49c48d7b2a72378aafed46121665cbc03e888f2bfa54d420185b700aa)) (q (ReplayFast.packedGroup 6 0x5b6c9ec918324fa44fca5993df245e3b9c61193c32c064ca43a993252e9656dca539817295e4bdc8ac9528a9e756ec5fd94bf190e303c5d58c77186e53ccb01964b27b2460c93e913f29664f7ca49922eac072c84b0197af2821580e9cf88932b1e225c17e95712b76224415782ad046a2a545908ae32c06288c768956124224bdc8ac54f3986e49e483397eeab77596c44754bf911e596c449958f112e0bf49cf83ff224a52fc42e95710e1e2b8c11a8a95262e46044458b2111220ab415795bb14463b44b4e94f3097a223aa79d54118ee30dc5fd958f16424e7c11a8a95262e2b8c8c0916717563b64a008893112e0bf46078891046253cc8b7957107fe4494a5f83412cde4a44b9d964b27b2222c387885d055a0abcadd8a2304720e8c8f98a0d2f6e5fa444488932b1e225c17e957111220ab45fd83ff224a52fca79916f10ba1c3c6078231047230dc1d1929126420b9cb9d922f27be4d345d588932b1e225c11a8c3729da605ca8c534da0864e24028934d269156ee7c3888f112e0bf4ba595bb1c6618ec3e187c71bfa3bcca7695e52a3959be157889305fa3ce4b37889305fa4b3479c96632e7154669949519223952fe449958f0462225c17e94f322de55c4a5f939f11263e1c607958f164208d454a931715c646048b38bab1db2225c4458c37050e5c4ca05889117f65cec77694ed155246d4b4e95412802592c83a8c372b1e2c849cf8235152a4c5c571918122ce2eac76c94012c962bdc506943d2f995c4eac78897050a0a1c44982fd046208e41ff92912e260454821940b112152fea5f951311224b0415b83a306b64352a5fc8932b1e08c411c889705fa53cc8b7957107fe544c44894bf2b1e223c9cf8235111647ac44b889305fa0edcb0993ff2ae24cac46084c5111203ac86e90a11e3e0b9c63b8c37152a12f45068ae3262e460495e8a23209a5744b3c92871642459c5d58ed92f6e500c9de8e4722ea4f647c38af71dbe1c3c60783ff11222fec156973b29c248bc9ef92852652605ca5794ed00aa4ed4a0390431b4a3ff2a5fc2ad25225c4c96681152cc6410aa89d65b111d41d6be684bb144655828b7c431083245ba6abcaab1d3e222c54b8d56a5d72a5476d888b22a64bac8829075111a504479b9512a5d72b8ca1e56e7a02e49e4b734d57911a2aac9398d56a2f3461c8bc57cd98ee4f645d597c72ba9549e9ef9526a6d74dac6bd5561aac2222a86ed07908ce437288ecc77112640ac88e97cd24f958f6404963ca817596c447578988065e226eccdd9111658e4a0593ff25d54d46bc39351141935c60ef88ef03d15d460e19750addb5fa4b765175981e45d2a0ec11d046a50746b8570581ce5c12a42c8931116563c8828bab15c62a5c98b918122ce2c8476c9485112201f411a94bf15ee225c17a91cf24ca5f8c98397592a8250048f291b72d124ba42068ffb27525e7444796cf17f630dc7b38c7724e612f45068daf28223704a9693d9098a224cac7807d046a52fc57b8a0d1b5e504408e840d03be52e463b8ae3144657447fa93292b124f7c9c195d524fa412489f95551be55216b2d888ea3cb563c882889311160ffc8f29691290945564489155112d52164458893023a563c44b9485271a365c80357e3ab1e5f8c44954abab0238b2ac5d58b112950ee340867f2875605e4468aa92be540de6438895206e2c84447842f086230dc6b78ae3177e605c4438a0d22b64604a55888b152a3b6c969969d2a8247744498c771e6a596c4474f3591222fec6078f352e8e08c49de8bab2b321314a4f952d1112288c95e97b724f242948c5952127be3ed4b9d972e9e6b40dc4489677110e01f41ff81c32bc6216433f8773111e5fc4bec873f0e6a3cd49f188892db6129cad78ef1265643fc9ff8eef212e22348f4931b1f3a397cb4751dda9562254447888b2b0247743848e2ca3bb222c42c867f0ee61cd49f185e323b952aec0b8887112a19fc4479037046a5d1ca55970f111a5a94ac095f6ae1f225481b81c3101214cc31c85112b4e5c2c44996a529521f84932970f112152ae81b9817110e08d4ba38a0d112a216433f81c31f8e2c84447890715c62a5c99584c5111259e4a0894ab042a07b48e295a7112636a408e83a92cce3bc46a59362a38b40dc0e19817110e283454b8fc716422b8c44784c52cf25044a5593bd03de07b410a8bbf22b6460476d969d2a8256c444492bd14464b4c6438c371ade4714998948d2a4a48648bb96291d1e54f49ad88912496499479754ab911e131444492bd14462c8481b8ae322b6460476d969d2a824b4c11a8c372b2652ac4488bf9112631d483992d12b4e5bb48e293d9251235647e7574783861c0492b97471121605e25e888e9f9f321c44a889318ea3fc47e756b9a45e42a2a93d2792a42305c7c9924b296e549c8c396b9302e49f2854d3df215140de81b88912cb6223a854d24b2ba94296852974ca06f441444690372b1e223c8548dcb220a22347b588972486222495e8a23155244ec506945f152e60444499409164253047ee961500fa08d4a47907b081a0474832913d006e5e7480c93a2a9832c84882888d22762834ac7888f2152372c8db94c12486222495e945f152e2aa490d8a23209a55048338bbf25ae49348b88c3717f6604463b92d12a5a4f64b3e95d527be55647734dcb9b96) (q (ReplayFast.packedGroup 6 0x3fae4048feaa97f563c11a888b27fe35bc4478533209a1a6c3b994bf0c7238b4bff87090cee59cc7b087650ed21abc3568ef9203e5d5cb59504dab1e2c849cf8235152a4c5c571918122ce2eac76c888f18ee30dc826956717f64d24aa0949f2802529ca6295bb1112288c76b92bd15ee524ca968ee727b24f7c25e8a0d1dbe5edc93c911d277a465ca5796af280e303cb1053b9af0e4ee2addc4c5111d3b5eac78889257a288ca53904d17562c849cf823520ce223ca629197265612f450698172f6e3b5c93c8c37294e559c4488bfb209a2eacac78b21273e08d454a95bb26925504a4f90672b2e3b9c9ef8c771126225c98b8ae32302459c76c940122ea4f646078c1707fe443c21888c1046208e49d98c23184a5ceca1792191cee3ed4a1c918b217e0aa47b28c86a94f559c5fd904d1756563c9cf8235152a222c590888f15c65ddc50684c51db659e4a53978524f2419ca9054c5aace30dc5fd96d52b1e2c849cf8235152a4c5c571918122ce2eac76c93492a825004826949f18ee524ca968ee727b24f7c88e5349a73e2b8c98b9181111e5a7476884c51445559eb2d888ea7732eac8339196a09b41349dc95bb1ade563c590939f046a2a5498b8ae32302459c5d58ed91126223c44b888b046208e49ff8c77186e12f4b2d84c9141a22445fd8edb2d3a303caa0940126561314265888914464af4bdb8e4722ea4f64ab38c890cfe21649a480af2fe20b8438794c50e125eec57b91e927920e8cbcb8eef20963a6455593d1237e59429a4d5671912216433f888f2b764134262888909964cacb2d88911ade13243b984bd27724d24448958f111e225c1db95bb1ade224c17e8235111623049ff83ff0e1e495c384939727f60d2c8f493c91cba0974bcb8eef1d3237846aa838b2cc63f0a9a4d349248a129c57b90e72b1e225c449966d27c60ab47778e9ca48b216433f8c77186e563c590939f046a2a5498b8ae32302459c5d58ed9111e225c25e8a0d1db65a74aa09401098a222495e8a232f6e391c8ba93d909964cac607965b17f622443b983b71ade224c17e888b11824ffc1ff96b326924914b6d84a721ce46fc5558aa90a6658f477794ed00aa4f248408e5f2bca3944b0890db20f25ca28dfca232b1e4e7c11a8a95141a222495e8ae31dbe2c84bdb888b186e512c8df93df2652447460b96d527663e6c6115567a09a56ec9dc95672b76563c590939f046a2a5498b8ae32302459c5d58ed9111e225c25e8a0d1db65a74aa0940111264134b2d8891181e2fec3b98f67277210c46b7888b046208e463b8c3726561314265888914463e2495e97b7272e391ca70967322ea1d943b493d9230649f489f94b327be48bca258c23184a5ceca178aab0eae228c9488eff29e239b478f9450aacf559c449904d1ece31dc61b939f2b1e223cb2d8891164208d454a931715c646048b38bab1db256ec25e8a0d1db65a74aa094012772131444492bd14465edc2658bfb1ade53149cb85b31dde2aacbc38e24aacf1dccac7888f2cb6224463b8c3716424e7c11a8a95262e2b8c8c0916717563b6444b84bd141a3b6cb4e95412802131444492bd14465edc723917527b2132c6078bfb1ade559c33b957d1dbe2bdcad793e31dde470aabec8931ece2eacac78b21273e08d454a931715c646048b38ed928026062ab3c8932b1e4af49cf823516425edc6b78bab111e2a544458c77186e4f247778aab28964f7c99d58199c8e538463b8c372baa6064712504da772563c44788972b7610c46b78b21273e08d454a931715c646048b38bab1db2222c118823918ee224c61b8895190e4cac25e84c5099628344448a232ba259e495e904d2f6e4a1ca018e470ee6596c4488bfb29c254b47c48e2d272e59cc3b28769181e559c64c90351f6a55f4b9d82e7245e4f7cb979329302e4f6c2538f06aacf30dcb2d8a95262e4e7c571918122ce2eac76c97b72806391c5fd94e12a5a4f6444888950cfe1dcc643869b2772222c8c1927d227e52cc9ef922f2896308c612973b285e2aac3ab88a329e22024ab38e6d28a23f442888e1f2e153e2663b8c372b1e4e7c11a8a95141a2b8c98b918111124af4511904d2ba2222cb3c92871642459c5d58ed92f6e500c7238bfb29c254b49ec95bb1ade3e24ac7888f273e08d44458535152a283457193172302222495e8a23209a5744b3c92871642459c76c97b72806391c5fd94e12a5a224444b84311ade08c411c93ff112630dc64c90351f6a55f4b9d82e7181e48bc9ef972f2652605c2d996549f13460c93e913f29664f7ca5f8c0f289552fe4478aab0b663bbab01d4af1c4956eeadd8bfb2b1e4e7c44983ff164208d454a931715c646048b38bab1db2223c44b82fd2ae21c3c44882ad055e580cb4e9541280252fc44a8f8929e632648148c9b0fc630dc6078c771cfa45d49ec96fb2b2e48bc9ef911d2c42449442e84bd0ee619fc9a490132fe22834922977f26c25f64b3c5361a6c24bc497a831728223f84beb95e5094a605a7c4c70f17564e7c11a8a951642223c57184bd0cfe3e2450695411c8e5d2c4448a232295580e7688edb144612ec50654f3a73e224cac7888f112e0bf4ab895bb11220abc1568bfb297e321c44a83ff224a21743878c0f175608d454a8b21118231dc5718c3729e64ee425e867f20265fc48ba9597141a) (ReplayFast.packedGroup 6 0x484455590332a2a5b549ec8bfb2fd2222495e8a23152a5e1cbeb93291dce4f7cac3911d281a58a492f8d332589497e9cf8bab03862bdc590958f257a28345fd8c3724be377c6079620a9534e7c0e281c911260bf4ac7807d2b760ffca5494d32616462292fcae324be5c0aac3caab273e070c57b8b212b1e4af45fd8ae3186e561ca039055281a447292ccb21097a28348ad958f098a55ec8a29167273e2b8cb4e97652922224c5d5940103862bdca5a8889257a288c490932b112e2fec03e95bb07fe31dc61b85330c72496454a97b71dbe5fa4a9693d91ef6501cb2b94af2b564ca42888ee727be57527bdcc77186e2c8425e8a0d22b6563c262957b228a459c9cf8ae32d3a5d94a488893175650045fd8889257a288c44b932b124214cc0e1863924b25edcbf4952d27b2391c54a95d10d3652d403e95bb1ef64c648718e6120ce3cf4931980d1a9254e472f8e2d0a164f8442c8f531bf6129c9df8fc51cf6303c3958c25245e4f7c88e93831f2649f460b913f2dce52cc5df938f190d4f864498bab112e2fec63b8c37112a32247b393e122365fba871cc77186e2c8425e8a0d22b6563c262957b228a459c9cf8ae32d3a5d94a488bab28022fec44492bd1446225c99589210a66070c31c92592f6e5fa4a9693d915ee2a5476f9219181e48bc9ef8b21186e4474aea8f93182e4ca4a57963d2a3d4e3eafa938e9ef731dc61b8b21097a28348ad958f098a55ec8a29167273e2b8cb4e97652922224c5d5940117f6222495e8a232f6e5fa4a9693d903862bdc54a8edf0d364cac44b807d2b763dec12f825d1de254e487196631e9234fc83c921924921adca578f4326523b9c9ef93b3181e305a92cd39f038a0724a5a889305fa563c03e95bb07fe52a4a699259231358748c452c1a772503281ad58f1126326481a831d25824c62addc88f124256eac07cbab265259045fd55bb98ee30dcac7888f273e08d44458b2115c62a5498b91812b76073c58581c315ee5d64aa093ff228e459c8b48bab28025544c078a231da24844bc296d527b2222495e8aab209a4f7c9a8964117f54d469cf8ae3152a4c5c8c08af72eb255044458ed124225e1472394e126a23b9a826d5bb0386563c11a888b111e2a549ff9551301e2c845118889257a2eac8a38aab223a41349a88e8f17f54136ac78235111656eca5a81c32aa2222495e8a2327fe451c555888d209a07140e48893111e225c17e8b21118208c411c83ff186e513ca068e8f11224f2cafa951d25ee579c9008dbb1dda4c7c12e932b21de4adc6da9654adab2eac723965b17f65384a965351a73e2b8c4458a951da22bdc908978526a24ca29e5d39f177e12f450693b8a89f596c5fd504da09a596c447504dab1e2c849cf8ae3046a2a5498b91812b76073c58581c315ee5d64aa0888b111e4ffc6b79551301e288c76892112f0a451c5558889257a41345069787289e459c8b4940318ee30dc5fd94e1175654b499493d91dce4f7c9e5939f2b1e223cadd8c3715c6070c11a888b152a4ffc6b79551301e2c845118ed115ee4844bc293172302073c58597592a82451c5558889257a41345069787289e2feca708bab26523b9c9ef8c7722ce45a4a01952d27b25f5c88e96d520aa561c93b9672a79758a4b6a911cace7303cb10504d897a223aaddd58f16424e7c11a95bb1112288c95e904d2f6e59cc506504da09a2efc5d5958f16424e7c5718235152a4c5c8c095bb14463b44b4e9541293e4f2cb1491671db2419c8b8888f186e49e4a4694e32cb64d6c5fd952d24965b5488e53cba09a1a6c449958f111e225c17e8b21273e08d41ff93cb086245bcab891251bae2254387885d083619fc3b98fef1fd65d2c3b58aab251a288c50692bd2f0d4f2e449958f112e0bf49cf8235152a222c59083ff15c64f2cac395ed280e578c08d9029254652bc57b90d32a523dec81e905d2ba14f2e9e58dd7280a59ccac7939f046a222c9ff8dd71ade5d8444492bd111e14cc2c0945309d6288c59096af295e2a545718a0d1dbe2bdc7778e2d0bb2175cbad53cba09a2efcac78b21273e08d454a931715c646048b38bab1db2419c8b8869b1126223c44b82fd04720ffc63b8c372796563c11a8edb297e5d84bbb95f29db7563c9cf8235209a2efc5908a95262e2b8c8c0916717563b6483391710d36224c447889705fa0ffc63b8c372ae24494607870f10ba1dccb2d96fb1fde2fec3b5964b141a4f6476d969d2a82566491793df1fd64cea9e5c88d15565014ab89125181e1c3c42e87732cb65bec7f7889117f61dac15682af2c9628349ec8edb2d3a5504acc922f27be4f2c3b995d50cfe4a2a9e5c8891446534495e978727963e1ca7a931b2c5e090444a932127125c4433f93629baf375c4498ddb277e563c9cf8235111649dc8268bbf16422a5498b8ae32302459c5d58ed920ce45c434d888f112e0bf49ff83ff18ee30dcab891250e1e21743b9965b1fde1dac5068edb2d3a5504a4f97f51b86222c2998581241a514c44a8e1d1c263e1c2528eac9b872aac8a997f724f2370c644918aafeb283459096af295e08d44459277152a223c9ff8ae31112288ca6892bd1dbe2aac57b85330b025fd4b155405ab762234b398a0d15564134ac7888f112e4e7c11a8b211126222451192bd2f0e40dc98d97171f625012b39c4bd111d)))) (q (q (ReplayFast.packedGroup 6 0x132c25e97f12de23ff49fa524bab4e4512ba6cbab24f2596c5fd8c37273e303c5718a95262e46045118ed12d3a2c84aa097e92e9a4f7c925574da0ce5d32925d24b2eee605c44584c9228a465c12088972b1e3bdc0e1888b083a0c1cbb883b9026a3af4a1d5197912a560426596f0a4974e7c5d5965b17f64ca45718a95262e46048b38a231da25a748b58b212a825004bf4952d186e492c44584c9228a2eac8339197281a132c6ec543b912e4e7c0e192570c72563c03e8533228a1dccbf8943b27c63bbc9d8959320c2560ca554dd9a96e3224aefd5812de1606e607958f00fa070c8a2888b0fee14ccc0d8c23184a4864aef8759042a3762c0dcc3717564514c0d8c892b0656047164ef7acb622427a0d1450fee1a6c7a08ef72f9d52dea5b91872c8a49f28f8d65b112247c45908897112a32249cf8ae3097a28348ad918122ce2eacac784c52af65a748b58af72422222495e8a230992132c9958c172cb6224403e8403186e5504a008e41046a5ec4a4a96b51f2a3b4c77393df2cad39069cf8ae3097a28348ad918122ce2eacac784c52af65a748b595412802222495e8a2312421324265932b182e596c448807d228a30dc44597b70a661fdcbf4952d1dce4f7c73f869b1c823cbca5b94d31f263bdcaef90852e0a3c5ca7f93ff27ad47c69cf8ae3097a28348ad918122ce2eacac784c52af65a748b58af72422222495e8a2312421324265932b182e01f42018639112e451461b8ff12b06144442c96f12792354c8f88dfb2b023b3c6e98eef11162a5c78f94952b8257447808d7116425004b0a82291f2a5fa4b7d8ee71f2649449ef8e7f1d9a321c93e95b92a193b4e9cf8ae322b64604b4e954115ee48445d591452fd25854a088ed32a3e1a6c3728a970fee3de2b2bd58f273e08d449084c90996225c8a28c37249639049679657296e31d46a98f932d22397c32f869f2bbe4e343fb8df09f2b592c7ca92192fd2501ca085657a28a4e7c61b8e41259e52dc63a8f932cae4862b0acae32422430cbfb8b0b161a585493595daa14b2efc5d5906724f24292808c88b23824042a69c65f0f363eaa8a2d39f228a222c449889705fa534cac796912b764eac9c68d972c4e3a3c8aa5145911e4514b2d8890a28b4514b2d888ea28b223c25e8a0d22b6563c262957b228a459c9cf8ae32d3a222495e8a231126225c03e95bb07fe524483b9265152a5744b3c928722d251cc8108b211756590cbdb94011dbe3d9c63b8c37097a28348ad958f098a55ec8a29167273e2b8cb4e88932922499454a95d12cf24a1c8b49473175650045fd8889257a288c1ff889716425edcbf4952d27b256ec03e90772042590c9918f571b6e132ca48939f11260ffcadd932b2b1e01f425e94731ad22834262957b24ca2a54ae88889257a288c44b8b212f6e2b8c83b90212c863b7c8ad91452d3a59e49438bfb17565fa463b8c3722ce45a4a00952d27b21dcc98e93970a1e1c24170885d244e10bc218932309924474590958f098a222495e8a23097a2834add8893273e5e1cc0b94af15560efcb57926129925994b1e88090746547c72b934b1aa248d47b29150a23b5f5c9948ee727be4474607940d2c425abc93b860520aa354c5554f57977e49e4b738ee727be44746079523182e5abc7ab4f67912622546078f67191231dc61b8bfb17565fa4a9693d91642419cc0c4db7897a28342628a231126563c9cf949124ca2a5444492bd15c656ec03e9077112e0ffca3990212c863b7c8ad957b228a459cb4e95d12cf24a1c8b48bab28022c84bdb8db7244e10c40f08bfb18ee30dc7e382132cda52bc81a93bd190e3892a39d5bb2b1e4e7c03e889307fe524499194731dda3cf490c8c37181e598c60b8f9318ee12f4506915b098a55ec8a2916715c65a749328a952ba259e4943916911122eaca008bfb2c964f6495e8a2316425edcbf4922f27be4472b31cb21098a222444984bd2b1e4e7c03e82af2b762eaca398eed1e7a225cb319265152a57441ff81e11e3e4c8c83b92bd1446283499582fd17f62b8cbdb9329224a10c421783d1302e013c80692f51ac65edc9948fc72f0e547cb1e8aaa9ac73c345df96e6a01b52bc76f8af7042640340f88d631f3a097c07596612522435a892d39f2f6e4ca454a8ae3224a590c76f96e7295e2efcb5792611f8e492484097871cce3d0cbf08aaaa92312f4506915b2b1e1314abd914522ce4e7c571969d11124af4511932b1126225c17e8bfb00fa56ec63b8c37038a5d94590949129522a54bdb95d124b2500c1ee8eed181e3cf45d597e92a5a4f648de8c0f07ba4e7c0e18af72b1e4af45718edf164252d4449889705fa2fec03e95bb07fe31dc61b8e65280e046cb0e9657295e434cbeb9329056656b461193df250a561c42c9048a37b486491793df237a4ca4b73981725ee2efa8decc37182e3e4c88e5259897a28342628a23273e070c57b958f11124af45718897265652a454a8edf16425edc8ad957b228a459cb4e9765292252d444982fd17f601f4add83ff18ee30dc5d5940124b25fa48de9419276e54b46a780eb01d23bc49ec924902365874b2b94af2c363ce49949291074e0e8c773843127be3e84959958725f65ada92ccc77186e563c25e8a0d098a55ec9cf8ae322b64514b4e976524b22234590916729222eaca0081c315ee) (ReplayFast.packedGroup 6 0x22449cf807d07fe413c4468fed1b22409c6de8d8707725b8c44a82d510b2404a6c3d179112e22448278d871caa5ee42188fa8ab17413c446914520c60ee49f2958aae1b45e444b82fd273e2244ac7888f00fa3d2469f904f111a056c72c94db11160ffc8a2970d086235f438783dd07a24dd49278329064e3fb46c890f1204e36f478692912bbe0b543b9867f2b79493e44b904f111a056c69f82fd077e42c29bac3dd209e22348bc8897077e563c448939f00fa0bf41ff91450166078419490b09afb45e444b970d0862413c446815b273e2244ac783bf1a7634fc1ff91452aa222246be82e126ea225c17e9145064e42c29bad375249e0ca4b188dbd25225e946c9938aa49f413c4468897077e0bf48584d7da2f2225c827888d02b634fc17e88912b1e0efc03e9145298642c26c3cd871afa4362b86d04f111a225c1df82fd02b63494691970ca9b7536c9279179273e22441ff939d055a3bb4a9c968d2b1d493e01b958ea73b45e444b83a9273e047417e889107fe413c446958f00fa08d49ce924f26ea3dfc0ef54dba2f2225c1d4939f023a413c446815105fa22441ff958f00fa08d40ef939d0312223ca6d958f046a223cafc84c51111536e8e0825f29b6531c6d88db921e157e699584bd2bf145e6b20888e9c034514700917919123fc490f552faa5e221a827d04f111d5ddea0694b6a09f248425e904f2eee596c448974715ee2c845fd958f273e2eac5718a0d22b6460426497592cb62244bbb958f273e5ec444b94751ace4ad4776938906260a1487c8e5f2e8e08d499584cb292a52e2baccb0b2eb2550489997e92af64e92a5cd4b91aa54e26b2d88912eee563c9cf97b1112e51d46b392b5209e4af4ba38b2117f608d49c4976d0eda12f42628a0d292a288cabd8ed29acf413cbbb965b11225d1c57b8b2117f64e7c57195991ace12f4aa08b0b141a3a24bac504fa8ea5ddcb2d88912e8e2bdc590958f273e5ec403e82351756225c8a28ae3186e413c58595931ae24584a5a81c91e3e047476c91a918ea35ecbbb939f2b1e596c448807d046a413c6b8811d18ea2eac590974715ee2b8c58591611db2045ca3a8bfb186e5d94b2d8891055a225c1898e5f273e5ddcac7807d046a413c6b881171e3e564ca5a9475228a57d487c8ef12736373c6e9955b265622548d28ee5076e05cca43539b9cbe38b2bb2cbbf20ce12f48b88a0d2a5a44cc8ad957b27b24cac8c0969d24225d94a4a94112432303c6ce4d7b9af64e247288bbf006e419c34d8773097a45c49cd95f9141a52549cb953f098a456cabd8dd323025a74908976519125044a4f9432a09f1324b2d88912eee563c9cf97b1112e359ca3a92b51dda4af4ba38b21046a2eac571932b097a13142659495141a288c8ad904f23025a7493d9541280254b472988912b1e4e7cbd88897256a3bb411a9145186e397cac18d7b2a7249b464496912f1254fc63a8c0f24324f64917918327be5d52729cd531ca64f24a5c850b1bc60c4c14290f89bc74e7cbd88897256a3bb42018de32a72129c810885d2ebd51d626288889acf5ddcb2d88912e8e563c25e84c91ace1a6c26487732b1e5fc438484cb1c5a4f246a9850b0c12181477c94749acf359c9cf88912f6201f4201823520ca5ac401b8eed2eda3eec72f94b92352354aba3d58f273e5ec403e8403046a225c0e197472b2613140f9888920420ab47769389006e1a6c3b9939aa05732248158ff11e664452aefd5df22895dde4459777098a2a548b38af7273e2b8c5118ed1242218e4299869b0ee65ffc3b187690eca41c48618b21111614ccbbb86392ffe459c3b9869b0ec61da43b290712cb62fec54a8af72b1e131444492bd14464e7c57184bd141a3b7c5d594af2652303c8f85071a28a222c3fb8b0b161a498483893950c165a1c2c388031e825f3c88887a12c71459e9cf8ae3152a4c5c8c091671756222cbbb84c514463b44b4e916b2b1e222495e863915ee13248a287f70a66225c61b87010e122fec7089257296a5d948a38eef16425fdc84791a928024cac3b08e2d0c5a28348798fab09e2560476f96391912419cbff968728361e6c332879518ea4e4464d96029c23132c42e870117f61c249cf8ae3152a4c5c8c091671756222cbbb84c514463b44b4e916b2b1e222495e863915ee13248a287f70a663cdc61b93971f564f24278850b2b023844b9396391bf632243958a0d2ba24b9c59097f7181e309476f8d412fd21d7c3b094012a5a494499494af2d5e4a5abbbd777098a225cac78ef72fee492cba684bd228a222c9cf8ae3152a4c5c8c091671756288c768969d22d62c84aa094012cb62fecbf4952d177e100c0e187f72b4e1074183978b2ee20edc99593c52876605cbeb981aaeef131444457f796422a545118ed111163cdc9cf8ae32fee5ddcae8524ba496563c0738d331a6234bc77b95af00fa070c44b8895083a0c1cbc59257055a45d45df84bd2fe2012c9958ffd1f2e394414d8133259145d644b939f0386225420e92571912563c07390671cc22b8c54a93172302459c5d58a231da25a748b58ef716425504a008c0f00fa451444587f70a663cdc61b949f22ea596c25e97f117f64cac50690dd2b2e3f04a7f92792b5a4214a93524b9dee070c44b958f2b5e492c20e978b055a495c6998d311a5e563c03e84c9228a)) (q (ReplayFast.packedGroup 6 0x503481592cea187492486155f5a2e2224444b95f5050e0e249015249a4f64924699958f2a82222c11a8039111e49ec924958f2e0a45c4448807d1cc24984b57914520de1a6c872876d252d550682796af22e255047ec8e8b1f8e2bdc93491691a6659dc5908c0f19124bd48a2926122e6501cb7d8bfb2c6a31d461b8bab2802592c9ec9183228a49ecadb86651756223c924958f2e0a45c4448807d1f8e2bdc97a926122e6501cb5796fb17f658d463a904f155630dc83786df0d36283491e86bb0eda41e4872823525d65fa491793df296644fcae15677acee4514447958124f656dc90c8dcd0f0e196cb805219a28a223cac08e2c9a67563c44b92a3209e49ec97a888d228a1fdc8085541a09e3a2c7e38af724d22c84aa0527b964249ec262888ea4f7563c9cf8ae3209e3a2c5558a231d3e5a74aa0927b111234e46999219228a34dca9f917111222fecb1a8c75186e4af46918af71aae5e1c5df937b2f0a5ec4acc952d27b2460c77680a723ce303c5d5904f1556288c74f939f15c64844745969d2a82451469b8d332a7e45c45fd963518ea30dc9f44eed9756413c5558a231d3e4e7c571921111124af48b8889100fa3a2cb4e9541228a34dc699953f08062fecb1a8c75186e3bb4a0c8c0f27d15e16bc38d231aae288c8a28d371a6654fcb1a8c75186e45c49cf8ae3209e3a2c5558e9f24f65a74aa0937b17f6222c57b9211152a566cbc28bbf2b62419c5d592792fdd4fa69f4922f141a54bc9ef96e726255e1e6918d5711124af45119787209e222469c8d332432348c6ab8aab14463a7c9cf8ae315ee484444b92bd22e2224403e8e8b2d3a550493d91451a6e54fc2018bfb2c6a31d461b92b52f623bb45d594192802303cb2593d9230649f49f4913f141a54bca5990172f8d5e1e9cf8ae3209e3a2c5558e9f2d3a550493d888b15ee484454a959b2f0a500c8a28d371a6654fc833917117f6223cb1a8c75186e2eac25e8a0d2f0e38926abcc891112355c81c888f112e322472c92b511161324aef5039a2e222449cf807d0806225c827888d207259dc44784cb2bbd40e644597b11dda505481c825b26d5355e9cf8ae3209e3a2c5558a231d3e49ecb4e954126f6348c57b921122e234e4699921920ce2fecb1a8c75228a30dc607964b27b22eac6ce94111aae5e14b5792610fee540ca974d23a2e2224403e88890806223c44b904f228a348c6438c891b365c5c42c870f1f623974bf8901305b238b48fd90f09a4745c4447939f181e22247e392bd15c6413c7458aab14463a7cb4e954124f634e46999219228a34dca9f8bfb2c6a31d461b8bab2802592c9ec918324fa44fca5993df245e5fa4a089565097a2832a0ad17111220abc44b904f111a50544455171acb6223ab1ad58f2c6a419c5df904f1fb22c845d58ed922e2223c69194db152a45e45fd8891155630dca768eed2cda2bdc25e9349141a550497595992daa49e4a908ee727be39fcac18c892aa2222451192bd27965034a5b5583911e536c44591452b02560aa76d04f112e223472e94ed112a560e44791452b0638b2b1ad6351242223ab1ac88f29b6222c827888d1fb22eac5908ed9152a2aacb1a939f15c63a2c98b94df2d3a131425e8a0d2cf24a1ca008a2311124af4bdb96d5186e45e45fd97e9112e348c4488d251dda132c2648e512ae65e1cc078ee727be39fcaef8c89112a0bf46959043086210bc9959135094e2bdc60781c9245a0efc03e83ff228a450c193825f06560c7c9928d9127aa607492490552eed4f568bc8891112e536c44595df112a32248a293d5186e5eecb9d9250a28745e4448889722860bf49cf83ff1e362174827888d00aa0efc03e914526320b8490a811b06420ca4be18d33303a5eecb3a95e1047e50ac75657c3981e45149ea8c372432494290acd91242a5f0a728cd2322f2224477694db1116225c728908104ba4f74aef88949a4b223c44b9145209e223472e94ed1c5a560c44a4d23912e413c4468d231a4a056c69d8f492102014cac7964f2aa222227a4ce59112e413c4478f491ba25c5c8564dd1a9b6222c81b88949e93419c5df904f1fb245145908bab1db245c4a6d888b0fee563c4478e59152a45e45fd8e8b15564e7c5718c3715ee3d244448a23257a3a7cacd969d24225504bc295992daa49e4a908ee727be39fc6e887090e1a4e5c8f495df09e23224b9392c1296d40deb3b95deacdb225c17e83ff2cda40dca6b52c1941a4b026e8c88f29b6222c8279067177e3f645908bab1db245c49cf8ae315562a547a48a232b363a7c57b92112f0a3a2cb4e95412daa30dc8bc8bfb2b3249e4a908ee727be39fcac78889257a22446e88d3b1a4e349425e8c0f141a5fc49dc93fd281a4664700919d229a501c90c4f49898a223a69dd179112e0bf49cf88912b1e223c83c807d29b6222c8a287f71a763d24827888d02b639641ff869b1a7e1db417182e101665fc4b9186b72b923d7c384870d272e1e8cb8d91e9215e225c827888d20c60ee49f28f80a15f16ccaef90af112a3a0428090d91df245740d681b31cc656a472a4d3f912e223c827888d1cb2536c4458d3f0772225426495de9a7f225c827888d02b634fc7a48d3b2b1e0bf4b8690b122f2224403e889707fe451419394c321e21c3c7f683dd2b163ea27f6d179112e0e8c1d391450652) (q (ReplayFast.packedGroup 6 0x563c882888d26be14cc262888911224b5c44b91032d9e54cc8db8f230c723bbc25e92ef27de5c74b6c88950ee64a64923958f22065fc43b9840d00fa4414446869b26564a046a78ef928ee401495191131c5e4654bbe56d9a206441444686390a665b62a99d2292b1e2244206807d25ae54cc69a951726b24bb4a5a97b31c5934d6ac78891220a223444a840d26be01f4a99811b1a6a34c496b8d39218e563c79197bd1dde4572a99d58f220a2aa42628a232a6622349af8f371d3e5b3c54a959b2a564e9c44492bd17f64b5cbde955d299e45a4a01945f2a5a2eacbf4545fab1e30dca2f92d72d9e4414446935f1e6e131444492bd14465ef4a67955d18ee4f64882888d0c72303c2998bfb25325bec93d545fa20a22349af91030c7214ccb6c56cfab1e4414446935f1122103403e96cf28be5072b67d58f112e2244b67971d023a08d461b9103181e4414446935f1e6e2aa42628a231d3e4e9ca99840d00fa2fec96b97e7236e5ef431c84bd25de077ca978ffb1f6e2eac6a08d8b2df645aca00964b22064b5c9778c0f220a2234be58f551c8e5384b5c535fab1e13144448891081a225c44596cf2e3a563c88188971116224403e9105111a4b5c977935f097a5fc49958f84a20b2c84ac78bab220a2b8c2628a2325524604bca84bd141a55ecb4e916b290a225cb2d889111124b5c7a691b909963c8c26496ef112a48a4449971d265646dc748876d1f0a2a54ae892bd25ca4a1ca008bfb20ce30dc60797b71c8e5fa4b6a922f2152308c61290a528960b648118aab1de23bbcaaf5485a45213242658f23290a5bbc44a522fa45e42a4b20952c9eab3c8c7aa84c923525dba93dd27b2a75408e93d9022adb349ecb6c8898a36f49ec8db535fa4f64d7c44a576fa4f65dba7aad27b1ea95b3e93d96ceaa2f49eca8b56efa4f65bba914d27b24514bbe93d92eeaf6749ecbd953efa4f64fba7a6d27b1e99440e93d91029e4749ec79152d7a5ae49eeac7927b111e413c9cf8ae3097a1314506888914464af4ab2527ba4f6223c8e884cb206d49ee6078c3724f64f0c8b88bfb17564924ac7888f209e22349928889164250449cf8ae31d162aac5118e9f2d3a5774bf4922f27be58d463a8fd91db25004b7693d91cc647448a287f71912225470294b728d23e4c6ce8c1700aa603cb1f9503295e2bdcb4d5325898a223a93dc88f24f61314444527ba4f64c945d58c89112a49248b88bfb111e225cb1a8c75209e3f647458aab111a45149cf8ae3186e2c84a088ed91caa3994698979b2c7654fc54a93172ece5a74aee94012fd25b549ec91832e2e2bdc8a98a0d2b2a45143b58c0f245e607c8425153991258d463a8c37111e49249cf8ae3209e3a2c55593172ece5a74aee8b2128223f645d58ed928025b549ec918322e22fecbf491532a5252bcc078ee727be52cc89f95c29cab413c7ec8bab2b1e22345908ed92492504493d9325112a32248e88e8b15564e7c5718e5520ce0124b1f8af72c9a49a4aee94011c4a52bca9484bb1446566c54a957f228a1fdc34d86e723593896b1a8c75186e223cb6a93d922e22fec5d597e9228a603c7128ee724ea4f7cb7d94b71f26303c60b564d912a413c446927b1caa0124b1f8af71fb22eac4478b211db24924a08932522e24e7c5fd963518ea3a2c5558ae3186e2834b26969d2bba5004bf496d527b251acbeb8897209e223444a83b92b1e054482380d529295f5e54a91532a5252bcc0797d71dce4f7c5908c8924924e7c8b88bfb2c6a2b8c61b94b71c0a303cb10546ba09e3f645d5958f112e22345908ed924924e7c5718e8b15562834b26969d2bba500444a927b1caa0124b1f8af720ce50448b8889100fa0ee46448bfb2c6a31d461b946b20662a54a578151220208d401c90472d42090c11f90311c4951ae511963518ea30dc4479249273e2b8c8278e8b15562834b26969d2bba223459094111fb22eac76c94012daa4f648b88bfb2fd2225493d8e55009258fc57b946b264a3224a68980f1dce4f7c82a940d296d5c5e8b88891112e413cb8b5621ac42548ab1fc897209e22341dc9171112258fcb8b5495a2e2224411a9494ae2f5c5c7d851d1911e4744445958f21863ccc8e08c87228a3fc48b8939f209e3f645718e8b1dba5a7492495dd22d22eaca00906717f6225cb1a8c75186e505459094112fd2391ca9697ef27b249e47e78bbf27be4ad48019010a38349ec827888d23824e7c11a9171112201f4447889702a2100c1dc93731af2395401c934aa6e7223c827937323a13cce8278fd9273e2b8c7458edd2d3a4924aee9169175650048b88bfb112e58d463a8c37112a0c1c590941120225fa49ef952d27b2223c644888b2b1e430c11a9171112201f4b1a8c75228a52cc799927d227e54fc01c934aa023563c447889724f6413c44690c3202245c4448888b273e5ec48338bab24922b8c7458edd2d3a57745fd94112fd23b9ca90932924f252bc5df95f52fca35bc25e9747141a2bdcaec50c391164e7c8278fd915c63a2c76e969d249257748b48bab28022a5c8b88bfb2c6a31d461b93c321865bb49ec9751111e13145115751964230dc8b88bfb17565fa49cf88910806563c11a975115ee2b8c827888d24e62aacacd9529295e4ca477393df25d2223cb1a8c75228a466c490888ea33712f450690552336) (ReplayFast.packedGroup 0 0x88f2cb648a4449565bacb6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000880a000008000000800000000000000044010000420000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000880a000008000000800000000000000044010000420000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000880a000008000000800000000000000044010000420000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 58, 76, 86, 90, 155, 183, 205, 207, 215, 219, 234] 0x4000880a000008000000800000000000000044010000420000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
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
  · change Q7.OrbitH7.ext p d 77 ≠ false
    have hv : Q7.OrbitH7.ext p d 77 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
