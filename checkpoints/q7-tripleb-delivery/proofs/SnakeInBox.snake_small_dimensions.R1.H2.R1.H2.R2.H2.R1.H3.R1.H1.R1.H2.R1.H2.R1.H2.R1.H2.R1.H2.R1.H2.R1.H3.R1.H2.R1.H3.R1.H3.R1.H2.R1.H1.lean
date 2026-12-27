import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1e61ec39833) (leaf 0x1338b6))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2023e440879)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1422644a889) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xdbdb024a)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x13623445883) (leaf 0x125643274))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xbdd742e6)) (leaf 0x17e2f45d8ab))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12c8a8)) (leaf 0x1b635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e6394718a3)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1368bc))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1e62ec59893) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17a2844e88d) (leaf 0x14968b514))) (.fork (.fork (leaf 0x10aa13) (leaf 0xe5dc4250)) (leaf 0x1de33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1d632c5586b)) (.fork (leaf 0x1a22c448889) (leaf 0x133e604be))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x121892)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x1005f93f0)) (leaf 0x3786c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 12 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 3 7 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 15 3 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 22 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1ea1d439835) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17627c4d88b) (leaf 0x144e82286))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xe05b9370)) (leaf 0x1d636c6588b)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1d239464869)) (.fork (leaf 0x13e2444788b) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x11f80e)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x640a813024043084)) (.fork (leaf 0x1c22844e891) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0xfb5ef25c)) (leaf 0x1b235462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x2022043e841) (leaf 0x1388c0))) (.fork (.fork (leaf 0xa21342580d) (leaf 0xb4d62234)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1fe3ec798db)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x107163) (leaf 0x12a824)) (leaf 0x3a03c0700d119832048050)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1aa2744a815) (leaf 0x1408d0))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xd45a1246)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1622b41882d)) (.fork (leaf 0x1722c454889) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x105e04406)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 13 6 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 21 4 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(inc h 1 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(bitC h 48 0 3 (by decide)),(pinD h 17 0 (by decide))⟩,(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 10 3 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(prev h 24 4 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10e615266))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1be35c4f897)) (.fork (leaf 0x1622b454831) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1b627c4e89b) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x12681c)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1d239c728a9)) (.fork (leaf 0x13a2444688b) (leaf 0x128649276))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x11e80c)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x5b036)) (.fork (leaf 0x14227c4c821) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xf75e725a)) (leaf 0x1aa34c62895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e63ac718a3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13783e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xb0d5a2b2)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x2023e47a8e9)) (.fork (leaf 0x17a2744681d) (leaf 0x14c691520))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xe7dc838e)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x16a2744a893) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd0d9a244)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ce2dc53827) (leaf 0x168eca592))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x1035ff260)) (leaf 0x1c23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 20 3 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 0 2 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 15 7 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 9 3 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 23 6 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1d639c728e3)) (.fork (leaf 0x10a177) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1e62d459893) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1f23dc798e7)) (.fork (leaf 0x13a26c4a88d) (leaf 0x144858))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xe35bf24e)) (leaf 0x1a233c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1de3ac7186b)) (.fork (leaf 0x12223c46889) (leaf 0x13065927a))) (.fork (.fork (leaf 0xb615429813) (leaf 0x120810)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1322240c809)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x12f8ae)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x18628c41803) (leaf 0x12163b272))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xb8d6a236)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x110a1f)) (.fork (leaf 0x17e27c4b88f) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xee1bc33847) (leaf 0x12b826)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x2023c4778d1)) (.fork (leaf 0x16e27c4b893) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xd7da8248)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1d62b45588b) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x10960b414)) (leaf 0x1f636c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 14 5 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 11 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(prev h 25 4 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ba3544e85d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1be33c4f88f)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1f63cc69873)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xdcdb224a)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x19623c45883) (leaf 0x126645274))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xbfd782ee)) (leaf 0x17a2ec5589b))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x4e01c)) (.fork (leaf 0x1822844f89d) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xf55e3258)) (leaf 0x1e636c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1d639c71863)) (.fork (leaf 0x2f43e83f07c0f61c83503a) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1da3ac728e3)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17a2844e81d) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xe6dc638a)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1a626c49883) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xced96242)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x4207c0e81b)) (.fork (leaf 0x16e2a4538a3) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x1025fd260)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 12 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 19 6 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 29, 125] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 15 5 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 8 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 23 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x2023846c8d1)) (.fork (leaf 0xfe1dc39867) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x104147) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1762d4598a3) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x145e84286))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x12789e)) (leaf 0x1a233c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1f63b47586b)) (.fork (leaf 0x19e27c4780f) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xc758723e)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x12620c09803)) (.fork (leaf 0x14e29451883) (leaf 0x14b866))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0xfc5f13e0)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x14622c41803) (leaf 0x11f637270))) (.fork (.fork (leaf 0xda14426845) (leaf 0xb6d66234)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f63cc758bb)) (.fork (leaf 0x13e26c4b88f) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xee1a433847) (leaf 0xeddd4254)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1ae2644b893) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x109159) (leaf 0xd5da4346)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xde19c27847)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x10760740c)) (leaf 0x1be36c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(prev h 21 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(inc h 17 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(prev h 10 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 24 7 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xf21d439835) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x103145) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1622b448831) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xdf5b736c)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1e23a472869)) (.fork (leaf 0x15a2744680d) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xc357f2fc)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x79072)) (.fork (leaf 0x1822844e899) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xf95eb25a)) (leaf 0x1ba3646a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1021fc3b85f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xb2d5e2ba)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14d693524))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xe9dcc252)) (leaf 0x1c234467851)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1e23b4728ad)) (.fork (leaf 0x16a2744c895) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xd259d338)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x15a29416825)) (.fork (leaf 0x1722a453889) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x131832)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 13 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 5 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 20 7 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 0 6 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 16 4 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 9 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e63ac728e3)) (.fork (leaf 0xfa1ec3986b) (leaf 0x114e22442))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1762dc59833) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x148689510))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xe45c124e)) (leaf 0x1de33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1f63ac7186b)) (.fork (leaf 0x14224446889) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xcad8e240)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0xba1340e80d)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0xff5f725e)) (leaf 0x3d86f0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1d239c638a7)) (.fork (leaf 0x15226444809) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xbbd702de)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x2023fc7d8df)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x148860))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0xf15db256)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x2023c4748b1)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xd9dac248)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x1021041e831) (leaf 0xf61cc2d853)) (.fork (leaf 0x17a2b45288d) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0x10a60d418)) (leaf 0x1c23746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 14 7 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 7 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(inc h 22 5 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(inc h 18 5 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 11 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(prev h 25 6 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1c23746a89d)) (.fork (leaf 0x1e61cc31833) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xa611421803) (leaf 0x2023fc4087f)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1b22844c889) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xdc5b124a)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x13623c45883) (leaf 0x125e44274))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x11d88a)) (leaf 0x17a2ec5989b))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x7)) (.fork (leaf 0x14227c4e899) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xf45e1258)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1d639c718c3)) (.fork (leaf 0x1f61ec3985b) (leaf 0x11762726c))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ee3cc6b8d3)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1422744681d) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xe65c5388)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x13625449883) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xcdd94242)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xea1541a815)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x1308b0)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 12 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 19 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(prev h 15 4 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 8 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x2023846e8d9)) (.fork (leaf 0xfa1d42a835) (leaf 0x11161b434))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x16e2d459893) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x145683286))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xe0dba372)) (leaf 0x1a233c6588f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1de3b47586b)) (.fork (leaf 0x19e27c4888f) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xc658523e)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1822844e821) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0xfbdf025c)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1da394628a5)) (.fork (leaf 0x2022043c841) (leaf 0x11e635270))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xb5d64234)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1be2844f88f) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xde1a433863) (leaf 0xecdd2254)) (leaf 0x1101d1)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1de3ac738cf)) (.fork (leaf 0x13e2644b893) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xd55a3246)) (leaf 0x10e1c5))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x20230440841)) (.fork (leaf 0x1d22e454889) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1021c437851) (leaf 0x106e06262)) (leaf 0x1ba36c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 13 7 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(inc h 21 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(inc h 1 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 17 3 (by decide))⟩,(bitC h 39 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 10 5 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(inc h 24 6 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x134838))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x14227c4e89b)) (.fork (leaf 0x1822c456831) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1b62744d893) (leaf 0x14267d284))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xdedb624c)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e23a4728c9)) (.fork (leaf 0x15a2744688b) (leaf 0x12964b276))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xc2d7e23c)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x72064)) (.fork (leaf 0x1822844f821) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xf85e925a)) (leaf 0x1ea35469895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1021fc3d86f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xb1d5c2b6)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x2023e47a8b9)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1298a2)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xd1d9c244)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x14227c1081f)) (.fork (leaf 0x1101a7) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x103e00260)) (leaf 0x1c23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 13 3 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(inc h 5 3 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 20 5 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 0 4 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 9 5 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 23 7 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ce394718c3)) (.fork (leaf 0x1021e43b859) (leaf 0x114621440))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1be35c678c7)) (.fork (leaf 0x1762dc59893) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ba2744d88d) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xe3dc024e)) (leaf 0x1be33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1de3ac658ab)) (.fork (leaf 0x16224447889) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xe615429843) (leaf 0xc9d8c240)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x19222424809)) (.fork (leaf 0x16a2a4528a3) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0xfedf625e)) (leaf 0x1b235c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1de3a4738c7)) (.fork (leaf 0x15224444809) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xb9d6c236)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x2023f4768dd)) (.fork (leaf 0x17e27c4781f) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xf05d9256)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x2023c4768d1)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x141852))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xd8daa248)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x1021041f831) (leaf 0xba16c2a853)) (.fork (leaf 0x1d62ec5588b) (leaf 0x151872))) (.fork (.fork (leaf 0xee1cc29833) (leaf 0x109e0c416)) (leaf 0x1f636c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 14 6 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 7 3 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 22 4 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 18 3 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 11 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 57 [59, 41, 25] (by decide)),(prev h 25 5 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10de14266))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ba3544e895)) (.fork (leaf 0x1822c4568a9) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x13e2744d88b) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xdd5b324a)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f23a4738e5)) (.fork (leaf 0x19626c45883) (leaf 0x13b846))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xc0d7a2f2)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x5602c)) (.fork (leaf 0x14227c4e821) (leaf 0x159eac292))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x12d82a)) (leaf 0x1ba354698c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1e639c718a3)) (.fork (leaf 0x104a07) (leaf 0x11862926c))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1de3ac738e3)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ee35c5b877)) (.fork (leaf 0x13a2544681d) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xe75c738c)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x122814)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x102dfe260)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 12 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 15 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 23 5 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x202384688a1)) (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1422744d895) (leaf 0x146685286))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xe2dbe24e)) (leaf 0x1be3446784f)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1da3ac6586b)) (.fork (leaf 0x10d18f) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xb615429843) (leaf 0xc7d8830e)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x18620c21803)) (.fork (leaf 0x16629c51883) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xfcdf23e2)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x14624c41803) (leaf 0x139842))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xb7d68236)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x13e26c4781f) (leaf 0x1478de))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xee5d53a8)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1de39c6786f)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x124818)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xba16c2684b)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0x108e0a264)) (leaf 0x1b634c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 14 4 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(prev h 21 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(prev h 17 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(inc h 25 3 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1be35c6785f)) (.fork (leaf 0xfa1d439835) (leaf 0x110619430))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x17627c4d893) (leaf 0x143856))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xdfdb836e)) (leaf 0x1d633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1f23a4728a9)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xc4581300)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x610a212422843084)) (.fork (leaf 0x1422744c821) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x10a169) (leaf 0x12e8ac)) (leaf 0x1ba3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1021fc2f83f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xa213425845) (leaf 0x11a804)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1468dc))) (.fork (.fork (leaf 0x2c43883906a0c818c21022) (leaf 0xeadce252)) (leaf 0x1e234467851)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x123816)) (leaf 0x1ca31461845))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0x620bc1682b)) (.fork (leaf 0x1622a452889) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x105603262)) (leaf 0x1f23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 13 5 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 5 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(bitC h 51 0 4 (by decide)),(pinD h 21 1 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 49 [50, 53, 57, 33, 17, 113] (by decide)),(inc h 16 6 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(inc h 24 3 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1d6394718a3)) (.fork (leaf 0xfa1ec3585b) (leaf 0x115623444))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1de3ac678cb)) (.fork (leaf 0x1e62dc59893) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x17a2844e895) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x128820)) (leaf 0x19e31c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1f63ac6586b)) (.fork (leaf 0x16228448889) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xcbd9031e)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0xda1341680d)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xffdf825e)) (leaf 0x3d86c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1922a444809) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xbcd722e2)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xf25dd256)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ee3d479873)) (.fork (leaf 0x1722644b889) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x12589a)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0x10210418821) (leaf 0xee1cc33863)) (.fork (leaf 0x1da2b44682d) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0x10ae0e41a)) (leaf 0x1fa3746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 7 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 22 6 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 18 7 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(prev h 25 7 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1e61cc31853) (leaf 0x10c611266))) (.fork (.fork (leaf 0x9611421803) (leaf 0x2023f44087d)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1722844c889) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xdbdb035e)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x19623445883) (leaf 0x125643484))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x11d80a)) (leaf 0x17a2ec598ab))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x85)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xf3de0258)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e63ac738e3)) (.fork (leaf 0xf61cc3585b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ba2844e88d) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xe65c5250)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x340580a012223846010) (leaf 0x13466127c))) (.fork (.fork (leaf 0xb215422815) (leaf 0xcd593242)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x13a2540e815)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x130830)) (leaf 0x3d86f0d81ae34863056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 12 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 19 3 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 15 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 8 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x2023846f8a1)) (.fork (leaf 0xf21d42a835) (leaf 0x11161b268))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1da3ac568ab)) (.fork (leaf 0x16e2d4598a3) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x144e82502))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xe0dba24c)) (leaf 0x1a233c658c7)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1d239454869)) (.fork (leaf 0x19e2444788b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x11f88e)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x14227448821) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0xfb5ef3dc)) (leaf 0x1ea3746a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x2022043c861) (leaf 0x11de34270))) (.fork (.fork (leaf 0xda13425845) (leaf 0xb5563234)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x14227c4d897) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x10a163) (leaf 0x12a8a4)) (leaf 0x10e1d1)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xd4da2246)) (leaf 0x3883906a0cc19031442044))) (.fork (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xea1cc1a833)) (.fork (leaf 0x1d22c454889) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x108a0f) (leaf 0x106605262)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 13 7 (by decide))⟩,(up h 103 [104, 101, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(prev h 21 4 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(inc h 1 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(bitC h 48 0 4 (by decide)),(pinD h 17 1 (by decide))⟩,(bitC h 39 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 10 4 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 24 5 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10e615428))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1822c456891) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1762744d893) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x12689c)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1d239c72869)) (.fork (leaf 0x15a2444688b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x11e88c)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x6a054)) (.fork (leaf 0x14227c48821) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xf7de825a)) (leaf 0x1aa34c62855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1e63ac71863)) (.fork (leaf 0x1021fc3d877) (leaf 0x1378be))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xb155b2b4)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1ba2744681d) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x129822)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1aa2744a893) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd159b244)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1422741081d)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x1035ff3fc)) (leaf 0x1c23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 20 4 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 0 3 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 9 4 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(prev h 23 6 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e639c728e3)) (.fork (leaf 0x1021e43b869) (leaf 0x11462126a))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1762dc598a3) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f23dc798d7)) (.fork (leaf 0x17a2744d895) (leaf 0x1448d8))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xe35bf37c)) (leaf 0x19e32c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1f63bc7586b)) (.fork (leaf 0x14224447889) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x120890)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x15222414809)) (.fork (leaf 0x15a2a4528a3) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0xfe5f525e)) (leaf 0x1b235c698c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x13224444809) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xda1742680d) (leaf 0xb956b236)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x2023f47a8dd)) (.fork (leaf 0x17e27c4b81f) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x12b8a6)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x2023c4768e9)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xd85a9248)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1a233c2884f)) (.fork (leaf 0x1d62ec558a3) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xf61dc39833) (leaf 0x109e0c264)) (leaf 0x1b632c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 14 5 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(inc h 22 3 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 11 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 57 [59, 61, 25] (by decide)),(inc h 25 5 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10d613424))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x17a2d44e895)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e638c69873)) (.fork (leaf 0x13e2744d893) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xdcdb2362)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e23a4738e5)) (.fork (leaf 0x15626c45883) (leaf 0x126e46274))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xc05792f0)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x4f01e)) (.fork (leaf 0x1c22844f89d) (leaf 0x1596ab292))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xf5de4258)) (leaf 0x1e636c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e639c718c3)) (.fork (leaf 0x102a03) (leaf 0x117e2844e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ea3cc728e3)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x10218428821) (leaf 0xe75c7250)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1a62cc49883) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xcf597242)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xba16c0e81b)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x1025fd3f8)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 12 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(prev h 4 5 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 19 7 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 15 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 8 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(prev h 23 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x2023846c8a1)) (.fork (leaf 0x1ee1dc39867) (leaf 0x13583a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1762d459893) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x10d19b) (leaf 0x145e84506))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xe25bd24e)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1da3ac658ab)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xc758730c)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x14620c11803)) (.fork (leaf 0x15629c51883) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0xfcdf225c)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x18622c41803) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x11b806)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1be27c4d897) (leaf 0x14785e))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0xee5d5254)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x16e27c4c897) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xd65a5348)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xa213c2684b)) (.fork (leaf 0x1762b45588b) (leaf 0x150870))) (.fork (.fork (leaf 0xee1d439853) (leaf 0x1328b4)) (leaf 0x1b634c6589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 14 3 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 21 7 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 17 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(prev h 10 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 41] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1be35c6789f)) (.fork (leaf 0xfa1d439855) (leaf 0x110619268))) (.fork (.fork (leaf 0x109145) (leaf 0x1da394568a5)) (.fork (leaf 0x1e22c456831) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1762744d81b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xdfdb824c)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1f23a4728c9)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x13c848))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xc3d802fe)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x2102202402803004)) (.fork (leaf 0x1c22844e899) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x12e82c)) (leaf 0x1ea3746c8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1021fc3785f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xb355f2bc)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14685c))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xea5cd252)) (leaf 0x1e234467891)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1da3945686d)) (.fork (leaf 0x1aa2744c895) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xd2d9e33a)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0xde19c17827)) (.fork (leaf 0x1d22a453889) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x1318b2)) (leaf 0x1f23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 13 5 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 5 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 0 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 16 5 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 9 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1d6394718c3)) (.fork (leaf 0xfa1ec3985b) (leaf 0x11562326a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1be36c678cb)) (.fork (leaf 0x1e62dc598a3) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1422744a88d) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xe45c1380)) (leaf 0x1de33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1d638c6586b)) (.fork (leaf 0x16224446889) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xcb58f240)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14c868))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xff5f73ec)) (leaf 0x3d86f0d81ae3184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1d239c53867)) (.fork (leaf 0x19226444809) (leaf 0x13a844))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xbc5712e0)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x2023fc7b8df)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0xf1ddc256)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x2023c4688b1)) (.fork (leaf 0x1422644b889) (leaf 0x13de74282))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x12581a)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0x1021041c821) (leaf 0x20238440861)) (.fork (leaf 0x1da2f45688d) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xf61cc31833) (leaf 0x10ae0e264)) (leaf 0x1c23746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 14 7 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 7 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 22 5 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(inc h 18 6 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 57 [61, 49, 25] (by decide)),(inc h 25 7 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1e61cc29833) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xc611421803) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1b22e44c889) (leaf 0x142854))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xdc5b1360)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x15623c45883) (leaf 0x125e44486))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xbf57723a)) (leaf 0x1f62f45d8b3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x87)) (.fork (leaf 0x14227c4e891) (leaf 0x149862))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xf4de2258)) (leaf 0x1e635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1d639c718a3)) (.fork (leaf 0x1f61ec3585b) (leaf 0x11762744c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1d239c728e3)) (leaf 0x17a2e45a835))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1458da))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xe6dc6250)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x16625449883) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xce595242)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ca2b452825) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x101dfc260)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 12 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 19 5 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 15 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 8 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(inc h 23 3 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x2023846e8d1)) (.fork (leaf 0xf21dc39867) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x101147) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x145683504))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x12781e)) (leaf 0x1a233c6584f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1f63b4758cb)) (.fork (leaf 0x19e27c4788b) (leaf 0x12de54278))) (.fork (.fork (leaf 0xe214426811) (leaf 0xc6d8623e)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x11620c05803)) (.fork (leaf 0x1c22844e821) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0xfbdf03de)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x12622c41803) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xba14426845) (leaf 0xb6565234)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f63cc758db)) (.fork (leaf 0x1be2844f81f) (leaf 0x15069928c))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xed5d3254)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1de3ac7386f)) (.fork (leaf 0x16e2644b893) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xd5da4246)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xba15426845)) (.fork (leaf 0x1762b4558a3) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1021c434831) (leaf 0x107607262)) (leaf 0x1be36c6985b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 103 [104, 101, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(prev h 21 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 1 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 17 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(inc h 10 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 56 [52, 64, 24] (by decide)),(inc h 24 7 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1be36c6789f)) (.fork (leaf 0xf21d439855) (leaf 0x1348b8))) (.fork (.fork (leaf 0x102145) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1e22c456891) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1762744d88b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xdf5b724c)) (leaf 0x1d636c678cb)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e23a4728a9)) (.fork (leaf 0x15a2744888d) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xc357f23c)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x73066)) (.fork (leaf 0x1c22844f821) (leaf 0x14a864))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xf8dea25a)) (leaf 0x1ea35469855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1d2394718a5)) (.fork (leaf 0x1021fc3b86f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xb255d2b8)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x2023e46c8b9)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xe95cb252)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1aa25449815) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xd1d9c336)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x7a0d416825)) (.fork (leaf 0x1622a453889) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x103e003fe)) (leaf 0x1f23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 13 4 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 5 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 20 6 (by decide))⟩,(up h 106 [105, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 0 5 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 16 3 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 9 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(prev h 23 7 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ce394718a3)) (.fork (leaf 0x1021e42c839) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1de39c678c7)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x13a26c4681d) (leaf 0x148689288))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xe3dc037e)) (leaf 0x19e32c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1a224447889) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xe615429813) (leaf 0xca58d240)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1d61ec3582b) (leaf 0xfedf63ea)) (leaf 0x1ae34c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x19224444809) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xba56d236)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xee19c23827) (leaf 0xf0dda256)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x2023c4748d1)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1418d2))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xd95ab248)) (leaf 0x1ae31c61847))) (.fork (.fork (.fork (leaf 0x1021041f821) (leaf 0xea1cc2a853)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x10a60d264)) (leaf 0x3e86f0dc1b63486509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 14 6 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 7 4 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 53 [61, 21, 117] (by decide)),(prev h 22 4 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 19] (by decide)),(inc h 18 4 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 11 6 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(inc h 25 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10de14426))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1e22c4568a9) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x17627c4e89b) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xdd5b3364)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1d239c728c9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xc157b2f4)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x5702e)) (.fork (leaf 0x1c22844f899) (leaf 0x159eac556))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x12d8aa)) (leaf 0x1ea3746a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1e63ac718c3)) (.fork (leaf 0x10817b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1f63cc758e3)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ba2744a81d) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xe7dc8250)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1aa2644a893) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x122894)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x102dfe3fa)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 12 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 15 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(prev h 23 5 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x108177) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1e62d4598a3) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1422744d88d) (leaf 0x146685508))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xe2dbe37a)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1de3ac718cb)) (.fork (leaf 0x11018f) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xc8589310)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x12222408809)) (.fork (leaf 0x1c629c51883) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x12f82e)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x18624c41803) (leaf 0x1398c2))) (.fork (.fork (leaf 0xda17426845) (leaf 0xb8569236)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x10ea1b)) (.fork (leaf 0x1be27c4d81f) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xeedd63aa)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x2023c4778e9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x124898)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0xbe16c2784b)) (.fork (leaf 0x1762b45582b) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x10960b264)) (leaf 0x1b634c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 14 4 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 17 7 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(inc h 25 4 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xea1cc2a835) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1101b1) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1b627c4d893) (leaf 0x144681286))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xe05b924c)) (leaf 0x1d636c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1f23a472869)) (.fork (leaf 0x10f18d) (leaf 0x12be50278))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc4d82302)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x2402803004003004)) (.fork (leaf 0x1822844e891) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xfadee25c)) (leaf 0x1ba3646a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x138840))) (.fork (.fork (leaf 0xda1442684b) (leaf 0xb4561234)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xeb5cf252)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1aa2d44e895) (leaf 0x140850))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x123896)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xde1ac1782b)) (.fork (leaf 0x1722a452889) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x105e04262)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 13 6 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 5 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 21 3 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(inc h 1 2 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 16 7 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 24 4 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1e6394718c3)) (.fork (leaf 0xfe1ec3985b) (leaf 0x13683c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1f63ac6d8cb)) (.fork (leaf 0x1e62ec598a3) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1422744a81d) (leaf 0x14968b288))) (.fork (.fork (leaf 0x10915f) (leaf 0x1288a0)) (leaf 0x1be33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1a228448889) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x121812)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x16a2b4548a5) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0xffdf83ee)) (leaf 0x3d86f0d81ae3484b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x11e23445883) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xbd5732e4)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x12c828)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1f63d479873)) (.fork (leaf 0x1b22644b889) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xdb5af24a)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023c440871)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x133836)) (leaf 0x1ba36c6a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(pinD h 15 1 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(prev h 22 6 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 12 3 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2a9c7f08fcb1531403e7f08a94a01b260c371500b930e12aa804c9830939401e4c1849aa00b2614112500393020852800c4e309be3fe27ffc6e113293ff637c887c9ff70c4c1814ff9931200ec0604ff78092263a7facfa709aa1dd42664ff381e6262a7f8cc6d1f5631ba7f7c179131d3fb642788511f3d3fae4b388c29fd309dc733827e9f8f26343038a070c093f065668acf1f87138403f89929fa32d4c7d48b549f9b2dc45b98fc9931e04dc4c885d1132d3f165b089d916c53f4e5bf8fb117013f9659f8b3d1622274c5894fdf964e03445944fe79fce2ce45938b291fb23f9c7ee8fcf16723f7c5738af716123f9c7e78fdb16723f7c59d8b1f16422c445898b0515ea3f945724fd995f6274457e4fdf96522c9c56e89c715bd3f9e7f38fdf1f9e2be47ee8aeb1fb22b6c7ea8acb1fa63f147e48fcd1fa23f0c7e08e411c7e296a7e0cfc114d13f0e7e18a769fa33f445404fcd9f9a2a3a7e4cfc9153d3f167e28aae9fa73f4c55e4fdf9f9e3f747ed8fd51fae2c345878afb15fa2bdc5738ae915ba2b7c56b8ac5156e3f7c7e58fc7152e2a645498a871e0a2a127efcaa715422a8c0708fde9fcf3f3c7ee8fdb16462c945888b131fc62c2457b8ae91fcb2b5456689c3159d3f8e5898b1115f6273457e4fe19fc22a0c7d28a849fc33f1c5434fdf8ad2262a7e7caed1f5e2bba7eecfdb1fb22b627edcfdb1fba3f3c7e58fc715522aac5518a9715322a4c5438f0315093f767eb8ab89fb73f545634fd99fb23f5c7e98aba9fb33f545644fd795623eb45594fd5957e3e9c5604fd39f8a3f3c5564fc59f923f1454e4fc99f9a3f245464fcd9fa23f3453f4fd19fa23f4c71f8e3d14b13f4e7e08a669fa33f0c53a4fcf9f8a3f2c54d4fc59f923f145454fc99f9a3f2453e4fcd9f9a3f3c71e8e3b14ad3f3e7e08a649f9b3f0c5394fcb9f8a3f1c5444fc59f923f1453d4fc99f923f2c71d8e3914a93f2e7e08a629f933f0c5384fc79f8a29e47e38fc91c6e38d45284fc99f82297a7e3cfc314d93f167e28fc71c7238dc5294fc79f8229827e2ca6f1f8726145354fc1930229727dfc009140a002a7dec0091406002a7ddc0091402002a7dcc00913fe002a7dbc00913f6002a7dac00913ca002a7d9c005136a001a7d8c0051366001a7d7c0051362001a7d6c005135e001a7d5c001135a000a7d4c0011356000a7d3c0011352000a7d2c001134e000a7d1c987130626827d0c9851302267a7cfc983130e26727cec981130a266a7cdc97d00153e664bd800a9f2f25e40054f9592ea002a7c9c97300153e464ab800a9f1f25540054f8d92a6002a7c5c95100153e264a7800a9f0f23ec0054f8591f2002a7c1c8f700153e0647a800a9eff23cc0054f7d91e2002a7bdc8ef00153de6416800a9eef20ac0054f759052002a7b9c82700153dc6412800a9edf208c0054f6d8e1e001a7b5c70d000d3da638580069ecf1c240034f658e0e001a7b1c705000d3d8638180069ebf1c040034f5d8dfe001a7adc6d500053d6636980029eaf1b440014f558d9e000a7a9c6cb00153d462f280069e9f178c0034f4d8bc2001a7a5c5df000d3d262ee80069e8f176c0034f458bb2001a7a1c5d7000d3d062d780029e7f16b40014f3d8b56000a79dc5a900053ce628380069e6f14140034f358a06001a799c501000d3cc627f80069e5f13f40034f2d89f6001a795c4cb00053ca626480029e4f131c0014f25898a000a791c4c1000d3c8625f80069e3f12f40034f1d8976001a78dc4b9000d3c6625b80069e2f12d40034f158966001a789c4b1000d3c4624680029e1f122c0014f0d8912000a785c48700053c2624280029e0f120c0014f058902000a781c47f00053c06003847d00093bfe003847b00093bf6003847900093bee003847700093be6003847500093bde003847300093bd6001847100013bce001846f00013bc6001846d00013bbe001846b00013bb6001846900013bae001846700013ba6004846500153b9e004846300153b96004846100153b8e22e80089dc3116c0044edf88b2002276ec45700113b6e22a80089db3114c0044ed7886e002276ac43500113b4e21980089da30f9c0044ecf87ca0022766c34b00113b2e1a480089d930d1c0044ec7868a0022762c34300113b0e11d80049d8308e40024ebf846e001275ec23500093aee11980049d7308c40024eb7845e001275ac22d00093ace11580049d63081c0004eaf840a0002756c20300013aae10080009d5307f40044ea783f60022752c1f900113a8e0fb80089d4307d40044e9f8296001274ec14900093a6e0a380049d3305140024e978286001274ac14100093a4e09f80049d2304f40024e8f82760012746c13900093a2e09080009d13047c0004e87823a0002742c09300093a0e04880049d03023c0024e7f811a001273ec08b000939ee04480049cf3021c0024e77810a001273ac083000939ce03180009ce301840004e6f80be0002736c05b000939ae02c80049cd3015c0024e6780aa0012732c0530009398e02880049cc3013c0024e5f804e000272ec0250001396e0028023000d39660028021000d395e002801f000d3956002801d000d394e002801b000d39460028019000d393e00080170005393600080150005392e00080130005392600080110005391e000800f00053916000800d0005) (ReplayFast.packedGroup 6 0x3e7a8d3d1a71f8a3f4c7e6902516de3f4480d90191fce3f6c7ee8fcf169e2cf45a88afb1fc6407457e8afb167e2cf45668acf015214b44c4501d95aa2ba480e8afd15f62cfc59e8add15be03342b1898aa03b2bdc5728af516162c7c7ef8b34a0334064582901d1fca2c6a80dd01d1fca406c58f8b371fce2d427e2d1951731469e5d68bab234e2e6c7e28b9ca34f40945b5902d206a3f5e8ca8b96a04b40947eb8fd5166e469c80d8b209faf2d347ea8b31164e2ca45a58b3f13aa2cf27ead1a7163a2c6c7f191a9a02e2c028d3d01720322c1a80bd017234e46a47ea8fd7234a3f828d4cfc115a5469e8c58ae2a34b46944c58aa109522a8a8d2caa1226a2a8a8d1cc5f1f6a31828d0cc9b1f6632728cfcca9049a32aa8ced19d131635ac19c8d6ca33b35ac4108d6ca337466c4ca8dd711b637628cdc98d1bae0f2c6ec5199932a380c8aa8e00a027388c7de8e24a32f38ac7df8e2ca0374064585901b23163f745735019a032465c7e09012a32f462c5724fc1959a3f044c4807b159d46565c685f7171d464e64686fb191d464609981870301463e4c7818b008241d28c6cc1503b6305a8c5cadd211a2b7a8c4cb3d167e168c2ce8fa2a30f33646768cef19be338466989f31995461603880649d1f263c0bc8e8f02f9460e7d18faf1f4146064cc89210c4e24528bfd15f11fa104a8bec75b134945ee3a1874d094a45d47d18753134945d63a89174a2f3232c51e88c4a2ef1364324510393120c74189910320d545d63ab8fa2a2e7235c4645171863645b28b7c50d092a123a8b6c7170e3a0c0a8b5cdbb071e36f28b4c99510da28cc43751678f4a264a8b2c2ab05463e828b1c3cb1fd145864cc890d148624528afd155132945762078998a2b7266449f88431219456641d883d1f3d455e301898ca2ab248c2108998a2a7262c2bd912f22a3161c7d1514fa0ae00d4061514d923e20cc48b514b8d6e07944c64eb59d6a3e828a4c3bd077e268a8a3c6ad0d561ac44c4898d0072030a8a2c6f90f85450e2ae8988a28326340a9913f931a04ac0c3816ea27b031406586b30072263289dd0571f4200d406551398e2a1c6c7cf51378136262a89ac04d131d44ce1ad83591f3944c64c987ab14661eb2897c98b0af63cb42bb512d8f4e264a895c8691329425e3e190970f7144a635986b713120c94893c079018144960f48698a247167c2d089a4a2432244446888b111e3e8c2cc859b1349447e6dd88931b7944763f087e31f45446e0e389c10395446640588151349445e7d99056a22b16942d389a4a227134c2ab51118c2e184c4d2510f8c2a186c4d250938f16424a886c5e70c7e1a62885c6c30c6e1a72884c6b30d31441e3ef87d91f45441642388451f3d440e26d8992a2032f245ef50ff9412160287ec7c314221ef287dc7af132543e63e18a130f8143de37a8f9ea1eb263c85089db20e943ce4408a371109429679e90a4a1e3179c877c5bb0b6143b66f58fb91bd943ae2dd8f9ea12f3cc484b50c58df224fc86250e981ea262a873c81320f143964888a31122d438e18289f5060143866818d18a1bf35e47db8d7aa1af383486b50dd93ee104286dc6651321436628c896b0d3942fe85f8e16a1af42fc70a50d5911a222c4d250d3927224c44d250d18826278c20450cf9106265a866c5330a7a15f2865c98d0c063d2430050c98a161332863c5c11f45431685187b8a187107c20750c1926e269285fce111f76384a85ec9f9061142c6858898aa177190431f8f9ea1471e1485150b9931614e42a3857ca16f257c4bf50b58d3628c435050b393221df48408943210619847a28fa2a16315dc50a8578a15f3ce47d150ad8c7a18ec7cf509fa13e2622855c9890d66143c2ab50a98bda232a853cf291f3d429679d8600a1471e0c7cf50a18306263a7a5cf351e963e8a84fc557142a1552802d0050dfa265a84ecf371f45422e8458990a13724cc49d89a4a1331f0452287baa12f3db47d1509592d217b434f5061a0c2264a849c7891f3d424631b8998a11f171c4ca508d89f22642845c637210142262068998a10f090c11e8f9ca10b01f42718992a0b7093c82d50838f723d7c3df50819322250c32d507f8c1a184c82f507d9f5216e42f485b0a0f71bd43dc50798f8228e43df5077927e1dac3dc507582fa263a839cfbf12c223ac49c897ea0e3212c4268f9ea0df1c744728742a0db24fc4cc506b8ab62622834c94d1321417e3e4905ea0cf1ff43fc89a4a0cb0c6c181906385720aec7ce5061a0a21eac82fc7cd1f4541762af8988a0b7091c7ce50598856198282bc0f701f23e8282ac7690eda3e7a800c4df2002414e18d8988a0a3264c3d38f650f55413e4c49049064a3e741078276a09b4114825c2b1055a3e72824c989064a411e03780c0a08b09247fd5043856e0ad47ce504185320a7c7d0503f9c66390a7f8cff118f140f67f88c76a0773fc463a50399fe231ca81bcff118e13f4e7e98b8aa06b3f4c5c450339fa62e1a818cfd3170940be7e98b829f9b3f345be502d9f9a2dea815cfcd16f140a67e68b76a04f3f345ba4fd19fa22d7a812cfd116b9408e7e88b5aa0433f445ac501f9fa22d5a80ecfe7169d406e7e78af6a0333f3c57a50179f9e2bca80acfcf15e1404e7ed8ad49fab3f5456250119faa2b0a7ebcfd7156d3f2e7eb8ab49fc3)) (q (ReplayFast.packedGroup 6 0x4b368188ba6a07f387481f50bf9c1e42fa8cccdff23314b2e6fe9198a3bb37ec8ee52c99bf24772876cdd521d94b1e6e990eca34b37448d252c59b9e4692807cdcd201d46769618d8a9f9735a47e550119ace404286fcd6521be46746b950dfa1be3602961d2c12586357c8ce8d6ea587437c6be52c19a924afe69a92bd9a3e4aee68592b999f24ade67192b5999a4ace8cf8cb8a043322c8105029991240a2815cc872055464e642902aa3433204819519fa06e467c8d08c7f232632428d0d1a1193d467e8cf8cac9fe3313c7f8503d989a40f281dcc4b20754716624903aa347311481c5037a56240dc8d18c43238a31528d1d1a318c54ac661692af98324ab660192ab97da4aa65ee92a7978e407e5d99027a32a2e7a817cb43231546568cd9195205e409c5b28b41203d46568ca8b90a3372cac809caff162940565499014a32f2a4480a503fa07e465c8098e28a32f465c718503fa07e466c8098e26a337465c71750eda1da37a48cd8ddea1db43b46f951a5a34a379c8cd8ddca34b43b46f8500fa01e37948cd8ddaa01f43b46f74fcb9f9646746bb4fcba1be3612808d011233a35d2808d0df1b053f067e0919d1ae13f0686f8d7ea04340847e0919319313f068d08ca6a043467c65a5029a05240848c98c96a04346846525029a33e32ca815d02b2052464c64a5029a342328a815d19f196140ce819902b2326324a815d1a1194140ce8cf8cae9fe33fc481991c518b940ce8d18c6aa07b40f481991c518b540ce8d18c68a07740ec81991c518b140ce8d18c66a07340e481991c518ad40ce8d18c64a06340c4819902316d240aa818d1951729462e8c59031205240845b3518ba32a2e4a80ad01523163f048088fcb201e4692952c49900762622951c8410b7a18bc90e517d9aba0c746ad517b8cd219b4337866b22f61bb47d184a50e8e45d48be4eb59f5609fc7f48eb5041145be7e791391f3e129c8b752a19f561c4c37986d6a53f3e9c26784cca53b3e9c26b84cca537265c327864b10f94a667d3806d00c94a5e18d9102a52b263446b85c70c0d44867d2916ea1df3ea4877514da29a2662891c88b111a448c89050b79022207440d913706113efe7df90b6a22726242899112a5273e9c86450cda19a262a7fac5250c563fd2731c98b1cd2398c07a529193121564506905ca51f26340b589d702d94a364cc841113f21032852d0a513194a2e7d78094a51310444cc528788122662942c41313314a0e1bf8996a503198c4c8527f8cbe264293ec661132149ee32e8990a4f33ed436652778c12263293ac2cb132549ce7d586d6a4e321ac4ca526f90fe265a936c887132d49ae44089969f773eec4ac52699f661c42933c87d132d499644289969f7b3ef42285263818a2622930c5571311497e2ac8988a4bb3ebc284525b8f5a264a92cc7a9132541ce40a9072a4af3eac10452558f56264a929cfad098549467db882ea49f3ea4091524d859a264a925c2cf132549261698992a48f0b444c952459f4e0192921c0bf131149060608988a47f030c4c4523d818e262291dcfa5005148e60bf898ea46f0e044cb52358712265a919c387132d48c61c28996a45f3ec40a64fb99f720fa2916c17b131d48ae0b8898ca45305ac4c652279f5a0172912c1671319488e0b6898ca44305bc4c6521f9f92261c2e9521d9f5216c290dcfb503fd48664368994a42f21bc4ca52158c0a2632909c5ff13194846303898ca41f18044c6520d90e22652905cfbd12ed48264888998a40f24544cc52059f7e25fa901c90d133148064338994a3ff245c4cc51fd922626628fdc90f133147e6078898aa3ef03bc4c551f5881626628f9c57d131547c67d384cca3df16044c551eb8aee262a8f6c57f13153f662bc898aa35315ec4c54fd59f7e117a8edc38b0722268a811d02323b62d1c5a48b3f167a3f947ea91db168e3f9459e8b3f169216345948b2d162e46a457d851b15f93f564c480ff164e2cb458b91a915f6028c57e51dba3b63f545948b271fb23f5459391ed23b647ac8d48b1915fe40548c58fc120223f2c8d2900f152226ec54951ed9faa2c9c8ed898916262c5c8f591a89fb32c4458b8fd9235147ae57d809d15f947a669891071a654436359910ca3cf05a44c651e5814e02947ce51e393121ab426f906aa0ef1be483b51e19312026c07e80c2a3bf39ac7d051a5a34a2a927eacfd5166146668cc8e06a3bb466470251db9faa2cca7e0cfc115a1462e8c58ae0a3b3237446551d7806e39b413c51d59bc2239c6f151d399be0a8467051859f4e0ac48c251d1982a19c460b51cf9a621f3c69951cd982a19d460b51cb84ee3aec13c51c9a0960c5c18451c79f663e828e2cc531fba31428e1c65b1321470618089cb061546fe4c480c1139202fa8dec5230d2d46ee3558698a37323b41eb8996a36f09fc4dc827aa26b44d4254898aa36b235c8bc51b38302263a8d8cfdd0d86263c4c583df00963fba8d7c135131d46b618389ed060146ae3e587c713493f864c480c91372031280ec30f065a0c2a840c99109ee42027f1c3d902a60eea7e7c5e90be23e7a7eecfdd03e6263a7eec6c913153f6e199833513163f9e27b8576a1a343444cc501985be1f3c4c9501b8be617d47cf4fd18706265a7e6cfa5091d423e096908f13193f4e4c885cd0cd6197a7e2c7750ee2) (q (ReplayFast.packedGroup 6 0x19dc60b518b97624b027f2c133245d40968128fe52315506603a9338a82f32fc6695415978618445e254139b76228c6de4e65a4c6399492054119786063c5e253f3a7e626427e8c9971fa227a4919540f931a16fc3089210a81b1f3427687bea81736746d75409920223fc4625407a06a408aa02c81f101e2692a01cc0928032fac5f953ff9f9e4fba9fecc150cf2305a88ecd31223a34ca9fdc10f1f413d1693e8f4523853efe4748fbea7f30f844c753f784ae09447ce53f58e8e28d43a453f389de1efc79c927ca7e31f0c79887b8a7df16cc90e53ed928613dc8408f4524f94fae8fe8a4f24114f8e33493e2a10b421426f9240a7d32cfc59e93e7821a044c7d053e5a43a3e7a9f1c66f13494f866948d3ea7bf019c92253dd9a7e354a9edc33313154f6663d8fff18f94f5e024934aa7ab088c92b53d39e363c4c7ec53d18dd61f0c7b4874ca74f4e9c9e7d05f0f7d4e9e50984ef274d4f3618b83029e3b483c78e9210a79736849e4cdb31b854f1e27b898aa78b0ccc8e053c38df223943a653c1a0323e829dfcde107c2378a9ded301258a42fc964903521ae408a9ddcf191e423f629dcc28f052647029dbc66d1f454ed618389ef06054ece5f98c08a76313548f84f6d9eda1f029d7c98b09ee1efc841909d23e54eb6336927ca7571bac7d153a98cda13bc93e53a7a0be3e8c37587c2a74b13448f853a39316161427691f2a743107c8fa539f89e647c29ceced11345440e3ae875913494d869b08990a0a7414c18d858522054e6e04f80a11f393ffe7ff8213132546e68dc83d90e854e6646f88d111994e5e36e92a0a72b0f0c01c8276a727027c050933ca72323a4902538f931200cc089923e9f133e244d2538d931a472c99c9228a717045c08a89a2a7131a5c510869ca70f13ac2c28582a70b452c34e538382ae3e729c0c98922464d7424b9290a6ff1b643739272a6fb1b0436390d4a25f44bc8d48f2126b943ce8798996a6f717ec2fc9168a6f317ac2f38f9ea6ef13ac339927aa6eb00b4893537390a626641ab8849132d4dc6094936f826a493a9a1c989013e4d0a8b1c129029e493a7f4cfe922c6236c4c64f2f9e5e3cd48f9536d8bce43ba9b5c98909b6161483553698b863e8a7b3d2171ece44aa9b3c835106e3e7a9b2c6ab26c717b4351536189d619b49afd0db143e49f29a8c83526a14d7644788911f454d6e272929ea6b3054c4c685ef22113f0e7e18988a6af26340c58037251d455620f915523f54d562f688d7119d4d4e12480a126614d4636d92a0a24f26240f09126a69f1b0435390b4a69b083c92b534b805a02840a8923aa693266420f81a722b94d1e4c9841f00e249d29a2c6c313214d0e4c481e100da49029a0c1550d2d4cfe0f6869ca67b0d541a98f9ca44b48944ee91e6a67748ac99cc18703163e828aad15513294cde0f2910aa36b17b48da5335931a078409491e6a667266448f883923f54cc6017815d24754cbe28e91f0a65b096412d8f9ca65720fc4208f9ea65320fc993c6f124e5468e4008327132540ee81992d918424ac47f88c332076468496e8c0d2346330495492e5184640ac675931921c230dc67f8d13207a40a46618cd719da340468a92ed1a564bcc69f92f51aa64be480893011b2642fc6d0902d1b6640fc6e190d7258a4b22992c989021a01d493153239b3236c2990cd991b593f066c68d611f814c7e69b8d4aa63b3434693531b9a1a348298ccce519f54c5e8cf8ccea55332ec667502b997633528d1d1a3205546868d191a0a563306c6175037983630d2953d2a7180940ce5f78c04a0732fbc605501fa03e2f7a8cad19517754ae65d08bbaa58746545da52c197422ed28ced19d25824b0c6c7519da33a366a960d2bf1f824b046b152bfa57a4afc6a652bda5764af469c52bba56e4aec69152b7a56e4ae468752b7a56a4adc67e52b5a5664ad467352b3a33e4acc668519fa33e40e481990371905467e8cf8cbca0734abc81c92b1188d4abe95692af18614ab695592ad18394aae95392ab180d4a9e95392a917e14a9e80f92a717c1407e813901f1795409e8ca9027176d46568179195174546ee0a9815f237626328a7ce551ca6262404d914ea10f391c7228fa5008e421c0145315903a0cf28c1c2ab0eaa1d7c1519182a1931e142688fa70c6213cc86450f19f52210431f90f0a62725c430f531192e21752987c971095d4c364b88764a61725bc372530992de1d8a983c341067d4c161a082e8a6070d0410d51998682046a809c3e306c1466e2268228a02f112c10b5025a04a405a8c5d025165a462c8cd8b44a05f40948179013165d43b68769198a58f4b1c8cc52cba1da4b2a980d2c725954bfe6dc8dc8a5fb36dc6e452fb9b72371a97ccdb71b8d4bde6ca8da6a5eb36546d252f39aae3f2a978cd2f1a894bbe6968d44a5db34bc6a152eb9a5a350a974cd031a354b9e6828d18a5cb336c67852e399ba33c2970ccdb19e54b7e66e8cf2a5bb40846634ff198763fc296dcc3d1fe14b666088c26a5af304c61452d597ce2fea969cbe917f9469e8d38bd6a5a3469c5ea5017965a40ba812d025202e2c0a812caff163140fe70d903ea047386481f502d9c36387a81ace191c3d4b3e9678bbe9faf4b3c5de51a7a59e469c5e05031a0622e92967d2cf1fae40d48169023204a2db2967d0311751) (ReplayFast.packedGroup 6 0x3b047d0556193222ffc8e88c09183d531e4c48b13298d557e96293cba96e4f2a8c8d191131d55764c4803903c2490a75cd2831d7248ca9bac989062e26240509374aab726542e0912aaab32644a208f45275d555e3bd877f1f3d55563bf955389ea47c28d7d1af2361554660a8c17239a19ec4d2554f856a083c11e942ea3b703ec07e91db20ad553605c80bb2396415aaa5cc2517fe3022aa4c4951f99551ea0d93fd1f4555161ca89a2a95f3054a578c16aa8709ec4f38278a15f3d1493e90af0f79399e7338e6b248555060cf81a3134554fe04b80991f39475e8e591d71f4154f669f8dc31aa636cc808953ba96e3682a9cc98d02ae5452a9bc3d91fdd54d648f951caa67279c925553189b63e8aa97c99707aa4a0aa96c99707aa48caa95c3971126265aa94c5270a4a3e7a8fcd1f7139247e2a93d08d0f714dbe0ad936eaa23149ca885525a11e4802a91c8110f71548631b951f92862462a8ec993064a01e4925551ba6f24422a88ceef1dd65442a8cc6c3238549c69388994aa2f1acc094898c9f8701ec7e15515931a0f0ca855513a8b63eb47d055118d564de434c550f8c5a249448c5271a4e2286c906550d8c6e250448c550b8072479aa84c03528f5541e37a9272aa0b248448c54fb8dea53eaa81c98f247226fc8d95501825207840e254ffa9ee3e82a7ec989006a0c9491e54fb8dee4a0aa7cc1e9038953de1538325006a09e2a7acfdd29224e228a2c811228953ce8c7898aa9e3250c4c854ef906624fc48c54df9066537aa76c69d1fba428286cd0d929d73f7483a54e9a496492403894e7841e3e72a72c0772495538e7f98e7723ed53862219044a14f3c447ab90a6a9bf24fc8518918a9bb332c6758cb72551536e01c83c704ed536618b82b32769535e28f939ea9ab250490154d3a48239ec91f51518b0a4542a68d1e71d2a48a2a67c98b2352283c8f64e97838a3a5c0e454cd842209faa65c0fb01fa268aa64c1270262493a9a4c98d0b8a235c907528593324a141ad934922654a164cc841f25124a140d29042a693410c9a454c7a04a40bca2a8b26a98b412c9e654c3883e49d2a60c98f0266061c91c54bf9f623e8a7e0c4450d3d4ef604d89890a361a82a1cc993287249628eac99523aa36d497f9487277940c69df8bb1131e26345ce941120622ee45e652f3a3aa4ef2963d1d5258d45f68be92f2a02b40548be8fc0a01f4754807519da77e40548be946727b246746d850dfa2fa437a966d3bf259946869ec91a0a33f4efc9ec9467233e33528c9d3d923254ab69df9467255a30d2814d3d920514b769ec92dc9faf4efc7eb54bda77e40c28cad467277e4652967d3bf259d4adea3393d9277e4adc69052b3a77e4f64a3392b2a62f519c9df93d9262d4a9e9df9467254d4aae9df946725554aeea3393d9277e4aea95ad467277e4f6495a8cfaa587519c9df92c2a55f4efca3392aea977519c9df92ad185d407e9df9467203d409e9df9467204d40be9df9467205d40969df9467204940ee80a93d923aa45f481d52d5a5a24b52969d2d125a54c068ea9300a1db475487652cba3aa4b2a8d2d1d523494b168ea92c4a5ef405497b52f5a02a4bd2808d17d20213f2e8be8d591f9552e680a8d90a96f40546c954b58a26145c7cf54b38a26145c7f654b191a223544d254af8cfe19f47d154ad8772372aa55c9971f464d7437690cea95348f44db9262a94f1ddc3bc8f9ea94b0f5409a8feea84b247ca1254a39d7a3e8293bc98d24ee286c8ab54a1a45a277c850549f99be460c670549d93120c6c0179240a93730540ec8c16a93318dc84a5497853e00d413e5495848a092c7ce5493933218dc4a19202a92318dc4c8548f89de1ef2a46cb3f0b1a2cf2a45c10b02124522a44c63722161b0c5108696a8c34caca308f9ea90f370c6e2911f1b5636baa42c98d092a1aec90754839b76516c6de5481a8ce4efc5d8901ea8ff0a6c14e89a2a8fb20443fb547b931248fc4e0923ca8f312842498fcca8ef262401c8325224d51d685f92c921ae518aa39d27b144e470aa38c4450d2d51be80d88c2a8db11144b48998a8d7224c1cc8996a34f1acc03c8988a8c3265448f94698db644aa968d3bf25a251a45d7919728c2469aa34cfd7234d465ea088b9aa02b361c9b98d88a77f2d848478b62a3ab47544cb93bf131d519ea339015254a465aa33c98d232e00f480a5465a85a2622a31ce21207d518681892cea8bf0f4c1dd545d87a64a0aa2dc8a311423e8aa2cc3210652268aa2bc3e107aa2332a2acb3f01fe2cf2a29c31706193c967928f051f3d3d767b48f5d0f7551467cf91050b9e41f29d4d3a91321513e4b38839123151364a1894d2509512e7b48f5d0f8551264c68f9f1f9e16e478e5447805a48eaa22cf171e3e3f62a21cf051e0647aaa20d1f31e2a47aa7b6cf611ed950fe4cc894327d550f6505925ea75b264427593aca87716242c589a4a873283487d515393163e8c2529152a86f262c2c284eb23e550d6015803f247550ce1ea83baa52713c49494fbf927a3efaa18c6f911113e0e4cb88dd1f0649b2a17c22124ad50b61938809132550ae4c584a5216150a6018923aa163262c27b90b0a84f1bcc7cf542590664822a11c4f70ccd3cc649d8fbea7a31ee49e887c31e623e8aa10c943283f13dc3dc541d9786066c5e2541b982a)))) (q (q (ReplayFast.packedGroup 6 0x308c96e8c3725ca40f487094b925d6335cad98ced25f23404b0c92f2a343592c8d0569dac9640f296dd64b25b55a6eb258ff0a567592c9595317ac964c5a95ad64b256940eeb25903aad33246ca1d556f8a2255bab4bc32513255a56421969391ca2332886c969221945b6157831322d95a46053804524755066924924b04225062b47c4170836589ab46c41b1f795a2e2e78fc92a5e263a9e5c999124a1dac90452e7997e33648c392df1a024b9c68a92eb1a5256cc69f92f92baa4f2c9795689933225ac3be9202ad0f143c35686a2ad0b20f4ae154019846552c8e89400ad0720f48da5681aa5651ac7d0567f929213d4b10567d878a45a2b3dcbc30c322f12b3cc6eb0f9243e2b3bccdf0ebe3382b3acd971b39544ea359512ab1f3c74ac79210ace710747de526f932e499c523926eace3247ca77566f8d4e1ad44d25531aa62264ab36c4951f3d59ae7d98fa2aa2754aca8956699cf656a2b33c073019541867499234abff417caff84ef20f154c6a989060ac03264c3e49600a8bb51744cb5665908243bab31c96b2a1959867278e4920c5597e274929eacbb513c4ca565b931203dcad456598b9e4872b2bc5252035595605780ad04f9594e9fc839f119559464cc87872405593e1e5899511ae2632b26c9692ad1592e62095ed187d4b3e9678bb117714fe69fc88e5132d4f9699593e4ac93110cb23c2af27995916448899326ba136c83056439e3e3e8ab20d15f123e492ab1fc5910b263e8a8aad1552c7b20e44ca563b8de2129c7cf563989ee5102b1bceb31d6e491ab1acec31d7e491ab19cebd24e9411e4c48f9d2736411ab18c21d24ad58be3108990ac5b26343559348ac5726241928039237d58a628e85211f3d589e0c681891345589641c90bb1231588e26991f0ac431ee452087baac3f2074408830aac3b1fc41268302ac37233451188c2ac3334546e196179a5236cc69f95d52a75585618e9254abf308fcafc56138d86143c8f9536392d21b0c2879362ac2325a480d86c32c1f143c351560d8f0641eab05c78720895826ad09607a39e34ea888d11124ed57f64c684972bf9581601e8fccac0701e40e256018dbe50e2affd05f1f461bbc3e155fd9e2e49daafdc91d123626927e7ceef1f9d57e6189830aa94f529cabf55f79316206c8584fcf9f9e4482afacc1503aa305a97bc993248e271492451ff923e47fa7c4c6c30d2d4b5e96b8bff18193cce39088c4a4bf497c79992609f333e647c45193a16a1a6c2228998a3ff26648fd8a2f23fd52de28e85211fd944beada86989e433c8478c91eca6fb262c9be912ea6ef21dc4c890d526ba21e49bb517da2fa52da7e5cfcb296d4bd67e592f4a38b47148c94fd79fae2f42967d2cf17a552dea5b92f6abe752dc6d15021a1be34dc6a852bfa02a4f64a3393bf257d40a681493d920423322af8d029198952e68148cc2a1bf437ca5c50119aaa4042af7c94d132157b60f2898d03d21af44c455cd9c9a5732ac0c6e92b0155fe779957eaaef28fcabb55eb9dea213c89c8fff24e55186a308994ab833bccae0551f8ed6547a7fecffd132d54768af951caa6b457ca9a54a582b652929f6d3ed13214e5e41a9396a6531e0c99455e98c5613549975371829e4dc2998c24f2661575e12995d6a8a33bd4a2855af808a56baaa7c3532a9d535e3bf94d6a97f1d548b2875f297d55166dd8dbd22d655129b7c35126dd5286a50898e9e63206479853518ee24d42801cfff200540367ff900ca5734b3495c55b98c4a56e2a39d4731321579e390871f1f3d579649f91feabc724948fe55e1928647f2767cecf1345577e4cc913323e957768999256abb7247c4cc55d9869a265aa12c9990ed624fca1255d7869e50ba9eed3dd1b4157566a99010aba71db42799078aba30f247de55cf9fda480aae6d33d285d572e41c891f23fd56fe3b595beab934a9413b55c78ed62662ae2c98d092a4d22ae1c5bd2439570677787690dea55fa9f5d3eb133156fe7f6951f924a189ca8f55bda8a23e7aaddc4911f9956e626a9554ab6f0ccc18654519de23bb43119450ab6b028c28d8988ab6745f497a55b1996e32faad7c09902a2511aad6d57d2b06268aad5d027203e4404a088baeab1b56348e789929cf31ffc4c94e759cea39e40e455a9931201cc7f055a78e261c64ac855a5906223949aa54639b2e26549918dc5259642fca3190d7259246946df8dc1223e36ac99055a39a765686a5c8d4f21bd567e3599584ab3b1acc4c4559b913236f2acccbc3221e2f12acbcbc3033a2f12740ce7f1d0a072273dce7b1d020722acac98920d6281c8a155938bda1acc35195918c6a18cc7cf558f9e9e3e8aac6cd3105ca34caac5ce591cae2cfc59e93e902022624a46898aa90f26546cb8d9d1b6a4bfc98090bf28c6435c964948725895626361898aab0f24ac905514ba296561634d8a2d0d314f76a5b8d2927ba4042ac1ccdf05523382ac0d3670db249caabfd1590db649caabecce1054a337aabdccdf13e6338298fd31f202955e6a0a949eaaef1c7c39095751f3e18cc34c55758e3e406aab9c6bf0d521a72ab8c5f3108e230aab7c8170ffe1fda837c6f920dd55b64c6922b137a4882ab5c313132555a634b8a170d3d559e07f859d13114e9631284f527493ff64728ffcaacb145426886252aa952a6a548988aac7) (q (ReplayFast.packedGroup 6 0x56d49fc84db1e5546e61d583a92dc64e844ca8999277e0af4ba391b9250d3cae4cb88311e561da483486f91ffa49b479f935d20aa44e4add57219dfe3bf48a891ef141250da8dcc99710623cac15e95b5073e0eb41d593f90ece1da452090690df23ff480d926d1e7e415489c91b91316026cb91942d22ce216c467896312b61a1c8919720ae8f0f544c756a5982a5bac60b53bfa77e263a763d5e71e4f204c3fb53bf87560ea4b7193bf2742283479389992b6a26541cf83ad075e4fe4a198ec72e970e7c1d483ad2dc62654176974b1cba09daba5d06322c63f24ba54ec7adc64a1c4cb88311d8e41a47fe8f3f227257047cf95bb8946406cadd8f9ea1e7265c9ae926d21e61bb42e68fa2a80f34a4ba08d3f1a22501a92ac129249d4efe1d689992dc626541d483af07564efc4c589cf014e4954a1687ff0616418c094924f1f925d2c4c75255931e0eac1d496e3274249548969051014e0eb49ca8999132a0e7c1d793f92866265c41896a5025247948319257250e1becba386870d06264431a8633129644e4ba256a5932a0e7c1d483ad075e0eaca1989971062029c9ca89992dc656d49fc96a51e6e3b7493095ed0d661a1c341922102ea493c4c891e520c618d43199257250e44e437d894b2e895d2e1d4839f075a0ebc1d59433132e2644418974992923ff2ba3d5b52e42498479b8edcae8b233c42d926c9dbb2654b6a8f1b1dba3e8c9ae85fd2d4d4af62e690f29d8f265c37c90692c8a49b276ec277251e0c640c48edca77f4efc4c74edd933209dc17691f5250e106476e8ec6a743266415793a0a77f0eb41d4839f075e0eaca19899723aa2642a33cfaf1f4555be38b956eae434a44b6a972120d5499e4cb92671f3d4f663a48a090e9940563aa8fa2ab5750ccb8e89971316475637c96f2a5cf19b433593e30ea63e8ab79c81b1d9f13dc4a49620a80f3494aea8d3b2a7656846d98d9d1b8636bc9658dbf217e4694a0392c9a592435a763c27704f63b1c76754c7a2724ca2b5ed6bd298d5bc6b7896f325cd59d6b7995f32cea4752b72d6e52d7a56aaa31d6f328c5437eb7896e52d7a437a95fd6f12d7a5b9495f564bade25af4b72964b202a4f64a3393bf257a352a7f8d6f12de63fc2a43d6f3290d5d0eb7991d4a9035b94b5e9480a5e75bcc979519dade25b94b5e964b23394c66b789318a33f5b94b5e964b233d4ab6b5e96e525594ba6b7892e8a1c35bc48705195ad7a465295bd6f12d7a5b94b2592b6a62f5af4b729316a54f5af4b7292a6a5575af4b7292aaa5775bc4b7296bd2c964aea95ad6bd2de25b9495a52c3ad7a4b0a957d6bd2dca4abaa5dd6bd2dca52ea80fd6bd2dca407a813d6bd204d4096b5e9024a0775bccb78903aa2035b9488052d5adca4b52968d6e525a22f9c5fe50bfade642fa86bd6f321ad5d06b788cfeae7f5b945f2573dadca2f8ab9dd6f11a01479eb0291e6ae7324fc8a68994ae6f25a431f86412272406c467547d8e2e51f2b9ac98b0d864544b99d0ff23e55cc635088bf0d39499e88285cf24cd5cbe40d84a70e855c7eb8f88bf27795cb64cb894910625cae37c926cae534d2c83157278a1e45442b0572593160ccc18057238606273c18551b9894e206c8dc53b78cd64eda8f1c4df0d5a143c8a8905d23c65b54b90d42d04ed421e01880a7210d5c7eada869cae3b00c4b48571ba3ca0c02a3ec7ff12da1464a3e571992da146435157179316143c40d93a322a54e5618d9394a5675b94b7896bd25664c64b7a92b4a8eb5bcc9659474ae2b2634095956d1d36072a9a2d3450d2d5c4eb408faf28b55c46b798d97263a3504aea953b2c12521ab87cfb513455c366108beb20655c2e46b85ed1189542eb2788d72a162632b84c91f00f2264ab83c9990ee64ccab82d6e52d7a4b0c8809197203d5c0e0e889a2a06f40dc8e25701a11e4dbab7fd64f11895bf64f58274a6cb1b0c3109364adf7398473490f4adf33a0c7359562adef04c4092924eadeb55ec66556f39c1257bc70556f199ea5bc467a876f19ed5bc64c982b319ed4b4eb728be525a55bbe607954aaddb3f7434e50e3933225a44219206a7b756d428793db21c55bae0ec81d51f415ba62228698adcf05544c756e597b22f6cb71c639132158666d78d3b2c315b8618d96c8adbf00dc14f9542aabf34fcaaf56ddaa7636cab6dc7130e323e7ab6cc995111e48329c1c15927055b5e95891a0adab4a9401e898cada74c6c98f56d1861227c418356cf825605cab66cb3f167a165c2ca89a4ad970ccc04d8304ad930ccc04d8308ad8f5af44c58b2928aa409ab5dc7172d755ac628c96b0ad8b3e7caab9272ad8744e49fa56c1857a0c02ab5c7870efa1dacab583089f733ee44d156bfad7a262c593948d204d40beb5e902f298d5af657d95b515f95aee40b874ead7352e466b555fabaa557ab5bc31701360c1ab5ac6290c563e7ab59d041039e51fa817d02f204a523459453c7903a0ccc9e39098ad631acc34d56af8be64872932d0cf14724992b56d08f22555aae0ad815d20c55aa60ac815720c55a9e2e09168ad4b450c8359595007a57b48f356a399be459467056a1a38a307c619569f99be52fc6705619ab42367281ec28f051a09ea73fd2751cfe492286fd64b21be4efc9ec9467257a35428e2d64b23894afeb2592be9fe3592c96b8c0f1fe2) (ReplayFast.packedGroup 6 0x231c52488c2ac7b593cb1e88caafc30a64a6651ff933220e48ff57dfabaa34eca9d95a1290d5f76126977cafb733a4ba057d99f6258fabebc4e7253d5f56126964f2ef94a4ea5e92cf2e7e2fe44c896ef2b222fd494997d3a5824402be8c1a5034e3e72949d0252d7a4a4c59457cf986652e48e296f0af9b344469257cb8c6a4a4abe4c8c9144a2332be3c6372c99488e4c68cdf293e097c1308187244554f697c8d292a795f160e389d703915f0e8808bf4aef317ccbbc901aaf834404819572189d65c82bdfd00f2f7b477486b57bba5525a7c98c57b99982334abdbcce92e823442bdac3c913455eceb528fb32a8d5ec60959040af5f2fd4b86553daa7a4bcabd6cfb323115e76a9d8df72f395c365ff956118125c32bd5cd252b455ea648f8918af4f30cc8e257a5a2022fd460457a380d24912bd0cb111312262c593948d254d5e7ea9d979d9b66370cbcdd2c528e95e6608389a2ace7078cb39579784fe26f413e52afa55e46829e4d2f92a764f2497957959b765c4c6de5739ae720f544c7579392d220e49aa579183be48a2ae1c5cf2b855ce69df8989075a5ce44cb871727f225b49ca898d2ed62652998c04501324cc2bc2d6291f3e129c7e6578d906225a4bc653fb82124feab79d5af20c546de2da85cb2d5d4c3e987849eae73263c1ec83ad277e26241cf973907564fe44c889970df20c6c8db96f31292262ca47809b2f0a0c147d48995103a20c4879967f0ebe44e43a6578f926a49b2bc6c91f2a195e2e0f3832b2ce55e26bbf931aaf0f5b8c34b5785aefa00bc83257839f3e57a627995e8a62f4c5c8e99318aa1f210c4b4893f2a1d5e0620c9288aeff4aa498c50e79dee417c27690e6aefb0c6c13b575d8dbe21ca8fcd1f913155ce64cb899912d25ce2b97d1392e5d4efe9df839f07520eb41d783ab131e50cc9fc89952eba2642bbdc5bb2969501e68e91cf280d5de689c974aaeef25a42f6862d0d31455e4c5881b09ee47ca9dfd3bf131a455c88689690bda1acc34c86412eee265c89c95a513295dde1ea898eaeeb337c8818ce0aee7125cbb8c587252145be8b78f9ea6c718dc9b1516f9f4a45bababd08d2c413cde40e88132381455e9df898d0d66455ab98c6ef21f9455e9df898d07520e7c1d683af07564fe48ab96e32e62264436286bf0bda1a644c79433132a256c4cb972d1292435489188051e6d5dbe8a89290a2af51f44cc93bf131a26448ab976f057a1da43b68995131e265c4188949075a0eac9fc83d923aa1be4ba4898b24ce173cb91871b092a56ecbab942d21e602dc26d9260aedf263c4c89157132e25241d583a927424efc4c693f907b21be42f695ab291e5dbc4ca548f8f9a523a8abc3d5131d56ae31a95aaaed324d44d2576f932e1be44c688d710625dbcbb495fd092e3c748ab85bb1e465b0abb4c9971f464d74b00976924d95dbe4cb898d112217049328f431f8d5db64b685ed0d315dae4189354aed341a4bb3d15f25115d9650f8f3ea77f4efc3b597649e373c6c8355765a77e264431b8995123e20e44b4894312315d8e197831106095d8682f87c0aebf3ea489c975b8a2e5d6ca5a575d932e20c428b851312925d2437c85cf24ce44e4badd0552e995d26ba48996aeab1ffc93053bf93324efcbaa8994aeb344e499355ab89ea588abaac3a9073e0eb41d783ab131e50cc4cb8831132225247fe8fc92eaa0e7c1d483ad075e0eacad55755ae3e418ababc99712925d5a9dfc99107560ea486893bf2eaa26541cf83ad075e4fe44c79433132e252cbabc997106251f47fe86f90602173c40e967f2c4244e427793c30e863c648795755875a0eac149947d06015d4e82f84db22615c9628785192e495d463b393a69cbb18cc31a91392b224564ba654f1a85a1ffc18253278db620ec993574d8db64c9a795d1a528e94efe4ca93bf1e565d3441c891f0f0e25a4a788918ae9b5d344c75407a5d6501cad992f8ae9b5d344c580a71e56266483181a51cb95d3e7e4908f249d5d364c783a9073e0eb41d783ab2866265c8ea89909cbb3cac4cc83a9073e0eb41d783ab286639744cb894913213cae795899707aa263a795c9951e564efc4b496709dbb3a0c7d0571f834a4952b38c76b2ce15d1640f9204a37344d48504f2b9e56262c1d591b9075243441b9899510624efcada83ad27f241a437c8ffd24da51f4b91942d13225d144b1895b22463cdc35f86a92e3d5d1637c95690d3255cc36286550d725d1486a4f379116224437c90d523562034928962109de45d2ba2c80d2c4151f63b3947c9e7f3bec77f90f2a2a750dc8a95407999633048c38cd32e76537468a94069e5747544c851b9932a4efcada88c12371446688c87f6a37317cc2fa95c120aa406cb1184f51321591677c8efd21e54a4e2699292adb3265436f96d8ae971b6c3799272a77f4efc4c75747ac0254c2896c6db22594efe9df863f0c820f6489c8a312e8e265c4ca891f107256d41d683ab27f21daca3e86f9127e57048a6926d21765d2cb97898b2e4650b418995bb2c89529e31f8641227242ec37994a6ae8f0f544c753bf87525b8c4cc83ab277e457c94491f52e8e41a472e898eae2b57b435997149cbb26544cb883105da0ea41cf83ad1ffa3f248b190631cba09daba3c3d5131d4efe4c78995277e5d1c8dc96e307520eac4cc82bd250e))) (q (ReplayFast.packedGroup 6 0x5cfc588970325da5b5cad992a92e824ad4b88588f8c42137c35695ab132a24bcc4487152272406cc46c5bd2d0a55a4c45c64b0c9156ae28995aab113602c2f99327203652d4ad557119a2234acb885887923e250cb1258858f9e0b52b81cc15182e4634b815619ac3236fac41cdbb2a2636f2c40c943289d5f7e68897deb0ff57cca43587d86664ba683191aca85f0ae4a1750299f46417c92e4f4b9e9645a2addc5171dd656eaa0cc993064a506285ec7ff21794d16ada96e326895c86b90898aa6c71acc9b151b7908e18a48db55819dde3bccac052dba5b640a2b4dd69b20514b7696d92dca05b5a6c96e50bfa17e40b281ad0bf20695ceeb9d92e8af375cec68b573fae7634527ebcfd72e7d4b3e967973ead3b30e4b4e573d979e5cf281dd2d5207543fe87f898aac4b25a4b125725ab6a5c92bc3c5ed2f0d44f6af6913caee75dcc4c4574b906a5d2aba6c7692e994f6e28c93daac27584c4c54fcf9dd63f3aabfceef2afd573672495ccabd73bccaf55779a6e60d7ac28d37306b9570e41b95c2ace70f24b3956edab6a5bb2932d265132d594eb279652a94b52944c758678c6620dc2e7936cae1b34a4bef555f9a52557a8e2d49520c95ade15796b6a5a7173ca8c5031834e01b40e253e985060a1c8e0581d967e2cf4c0e93e8ad7b0abc18b93b4b0d7026cac49822aa33264427b9518b0e334fc68e8d28afaf265cbeb88311329453682b8ff2afaf265cbeb8999127e25a48a68994afaf5f5c4b69871185625a46fb844530d65af4be9898d2b6a40c4b9e94771a0e265c4ca911f1b2e32dc5ce94bd259e5cfc5fc8bf52dde30dcb4e94b91a8e4b4c96b92db25ba36a48e78dcb1a3a5bc48e2970d18655f5e65b8b9d297a4b3c969973f20625cf45fc92d730d65af4be98bf52dde4b6c96e9871131a265cbeb803927f2619c18d9851185630dcb4e94b91996335c96f85f52b6a36a48e78dcb28ee26546cb8d07223e5de48708ef30a4a351cbd78c33238a32fc8c3973b1a2a4bb4ad992f92f3636cca9d95d51a7e3474694586bb0e261ac4ca975b30ba2642b8ec24b2e395f5ec38898930d62644c2e975b132961ae2899139132261764cb85cf2e913cfe40e93c2b0e361c44c793f9132226544c681e1063600e44cb89492e923cfc2e685cf30ba1c6c72e89970df21c6c38a913930d613d4beb929d1f4646fc4c5881b30f561764ca898d0072265cbe4964f2efa61e4a4a97f31f4e61744b19778b0f71b0ca205879931a053c99a587789ea4ec2c38d871132961d605297a381025e8ac38c989132e4fe4c388989132e1be49fc871b0e2a61ac4c85871b0e24fe4be4896330ba2642c38d8712b562642c2ec8d511a2265cae086f912925d24b9695ab30d659142e7888d10b2216c89195bb21e6617482f84db09de49744028673134961ce4039586b0d7265c4a4986ab0c7341cc3151a182a2053c7ce54bba9764682befcd3f1a4a5f7ab70c23f06365b844fc96cab0e3230cc37d5c120355c760a8971cb0db1ae435490d4b0d756ac933579ba23e42ec6e18df72f3561a64b687171185619e147828d06365e5aa53c969294e59c2c32c6210d4542f618e90bd29e1618e6cb96f0a02b4054c1f5861983e40dac2fc2af3065617682f935d09b61ec2c2dd5a11a76616668e8d24b07f417c9ae983f1f4542ee85d9670aa7b3474a9e5857a11e07127fdc2af1ff54ab695691c4b04b1884c125855a6ba49b2c29c81127855cbe37c972eb0a34fe44619843049a09dac27c98b09ee265c4a4943723e651049ae926524da17343779150b09b3c2c7cf53d5a7aa588292dc7cd24b5612e8809038a1cf3bf4873579f9b52265c88f92f91b2e5e7ac24c2af1a0d611e15795f89d8f1ffc2888ec6b08b58fca3d5843ac9e594cc20c831132960fe37786df24d160f6818973cae8333acba0583b8a1e1b0cbf85147a28e1a7ac1cc5252bcd603665f980cb06f0c6c1405835931e2ec4a0892b2b0670c4c184583196524092a14d495285160bea2d9216a1af2cfc0818b3cafb32cfc59e97d927d14776876900f217e477481690d7207d4ad695a9319167e2cf4ac58cdf19c21674a5f582d8c4260a2c15c6ad296a5ba2c14d6291f11609e0c59226af332cf40829798b047608c34e58258d5a5fc4c11ca250d41588eb118f9eb04325a4a86581fa3a23002958d2b1234160767d9963ea62f462498b581babda55b2c0ccb1113122e744c6898b164e5234b725817932e223c376926caef320c4bbc97d4a6d34da48b454ab9e023bec77f94aa9cdf39bc92057d591965f54bf1581592da1c5cbf151bd8d8646f2bc8c1892f21604eaf98db2a01744d480552b1af824ac2ae1c6232b85604666f8ce12cee4052c07c4a5299d3c6e78d9260a9bb263c5d8941125555f4e5ce898d131e2ec4a0897d2aaf75d04abd94dcb01b334cbed580bafc62652c04d80701365622c03d5b50d2d601620083ef0389600eada8696b00352e4b7857ff9f623e82bfec1d5245d48ae019922aaff734fc68895d51a4a3f2cad19674afe7262401c831b2fe65fa2bfccc372d395fde99e90d0afeb36ecb408dbcafe74d0ca4a57f18c421ab434e50ffa2a6454487f567388760c64b3957efaf965fb680d97ebab221b0cab457e980725df2bf3c177036248aaab1d01b22b2232a736ce6d2ac55f965e6973cafc7) (q (ReplayFast.packedGroup 6 0x30acc1297a72c7a501abeaccb7173a52f49678b11205e4ae44c48ff52d7e5cf45fc981917ea303caa5898b2f5e5a74a5c84f725a24b5c96e881b30c6473c6e5980b12da25a428786c31a8e37dc9d094412e42341c6cb8d1d23aa520c6d596f118565e9ac21cd1d2cf25bc4aa390369feb618cbeb980b1fea26446e583651b76365c1b68dab13fa25b44b48df71a3a430c6838c2b1a8e26345ce8b11205e4ae465b91cf297a4b3c9688bff131e5044bf28bf925ae303481694012ff252e4b7897a72fa65eba7fad8632fae372cc058d9712d24e846838d1d1bee25b46a38b9d162240bc95c8cb7239e52f496792d1131a2ffc4c797d328224dc4b8e97e520c630ac5fc8bf52f5e4a1c96b8c0d2a965a74bd3836706e640b47fa50c3855e430a7fad4b91b7636acb7853b1afae0f7c4c7532f925e5d1abfdccd719da5cec97597faade7026cb798302a1ff41a4aac588980720c6c9205863b0c6247c41c95211321618e4c893f930c6263401c98891dd643fc8e797d73016397427a932f276256d47fa96e7131e0f3c1ee89db30853fd64c690ff27f2618c01c988930165f5c8e78eeb1cba13d499795e913163fd418d93b12b6a5f8cbea824d2fba4dcca6d830507923b8494e532f9f4e263499796e7131e0f3c1ee89db308602849c9971f2736418ca4a900ea65f2e74a5e92cf25a22fac5fb92d7131a07846fb831b162640bc95c8039196e4fe46e597e3302a5f54c04824d22da351c418923f29a64904bcb8d071a3a36ac7e18e6b1b2e4cbcbfa898b16525b1ca2a973d2dca2fccbd78c0f2a965f3a807d25706e24342c21c98d2ce607847d3831b007248fc92098431f864cbc4c594cb2e3a109c20c9063267a069494457cfad3a30ac96e97ceaf7b107c03c81c8a1ff2634c31803927f26224ad58990b1135d64bff5781884e5e02c31d863123e20e4a908990a4a345d492858639312618c9fc89911316206c28795ab31121b0c27b9679227243fcc00c83d0c6616dc2e496aead0f1884b4354afafb65d04b3b92a9295e5b5ac47d0111f95618ec31898927f2623c4c85863afae618c1a9835523ca0d946dd8d9706da36ac6fb8cb7173a2c4481792b91312473c9fc8dcb301652f496792d1131a2fac5fb92d7185640b44c797d328222644bf2947d311245b45f997af1a8e341c607954b2d3a5e9c68e9800b0c7618c4c493f9311e2642c31c991196e2634c0597d718562e74a5e92cf25a22fac5fb92d7205a34744c4947d1a8e37dc588902f2572473c9fc8dcb2b5662244c797d3049a44e4a08971d1f525f948318bf32f5e4344b918c0f2a965a74bd3836706e60c4ca5c8dbb1b56618abfdccd32e7e5f6c69497fab0170eacc0550ed9b3e36bc6e292c521da42fc81f97bd201e3704c48cd972641582698e96089eb3265c4a486f924dd621e6958d3eae23251cba24ecd978606845e251dd9b7e4772b1ecbeb17fe52ea928c5a124a14e464a39390b017602cb1e8ecd132a264476d97d72e22602cb1e85f5131a263c1e7975913125c747d3933d1de60c6c21d8039310e4a72766c98b2bd25d644ca563db0162634b88898900724fe4222963d132a5c444c4898d2fae602c18d843b00724fe476d84452fc65f5412693731072536c94e563d931657a44ca97ffafc65f5438d91589ccf365cba0979b1a5234fcaea953b1b66521c97f95a1260234ec85f8d25207e344c9649319258a3384b3b8dc305565e5294ec98901360784a3d9241299606ccbf7580b93225c444c4980b2fae263c4c689952eb23bcc18d89f908760f3c4ed96e70bea078401c8edb1cba13d4c43984305f6026c9c995b530d65e5c85b898b2e3e4a74340939b2486399c8f996792c620434bff963eb087262418d8fa7131a078401c94d3248251ec7e1932f1316532cb8e933d2e3e5fbca4a8f9d036258c499d580b93224fe4222980b2e222624c2198090c6a18cc89c5843a7f2263422297d7301609345ce94bd259e2fac5fb9711131207844ca8b13205e4ae401c8cb7239e372c76d94771a0e10ec4fc831b2fd230acbcb94d329b651ecc21963d2ca639ac7668dab1b2e37dc9b98f59107a5fd4b8198912fde5b8c5ff982913162ca4b6394552dca5cf45f990393126332cc0a90b72272351c27a903b19c252fc39198958f9a1f02c49c3df131d6246a65938b13161b0c27b9629305247bc95acf0d2b215fbe213841925195c464ca97112eb256ac4c85711932227e49fc84452fae602c12689952e2256d4ad5871b0e2a44e472e91592fde558c7d498032ae6262c46a88d10d8a47948d5835324ae1bec87c880d2962249c49b87bd0caa1934b57885d1f755aceb5981cd28fd5d662f9975920355c46b888990ae1b417c8985711a7f21114c4793f92fae372c76d844517d62654a3e898f07be0f3c665988917fe365c5ce94bd17622ee44c6898f28225f945f98cb718564b3c5fb8c0f2a965fe4a5c92d125ae40b466b92df1a8e27e421d91cf088a093438d87152fde262c59490252fa65ebc81997a7197e461c669973b310e37dcb888cb7185652f49678bf717725f945f98c0f2a965fe4a5c92d125ae40b466b92df2e76365c4fc843b239e111440e82eb065e3474b8192eb2dae56cc95497412f365c3465b8d111a26341c98c92b5083e3384588872300f2621487c5711b0be0c24683831b0622) (ReplayFast.packedGroup 6 0x5f74588902f25725f944c88bff297a4b3c5fc8c0d28024b4496b8989319a0af46e597e312c6256c65b92dd30da6394be488d118565fe4a5c98e9196e26344c79411173a5f74588902f25725f944c88bff297a4b3c5fc8c0d28024fe4c6698d11b96636415e8995239e1dac3b38d471a3a26243b4876d20365f8cc368c2b2ff252e496892d725ba143c4c5971d201e365cb7897a72fa65ebac74d8e92e3a403c6cb96f12f4e5f4cbd758e9948226444c598e90d8613dc40d863322ae5c84a20943b126e3d149d55899afa65eba9d5d3ab0f755bc6c498d072fae36ac6658cd725be37dc65f96f1313236ec6de941328d6527ac72c98d28222e7495c97e5297a4b3c5fc8c0d28024b4496b92dd1bee4dcc418915921a236ac7d28367201e30ac6dd98932ff2365c68394b92de25e9cbe997aeb0db256c4b1876d0ed226244c88997318e3d64b9698c9238620c44a486f91dda56ec2e6912326ba635427784db0e8640a4406867321a963564c4899731aa5cb48798f032246136c9489143100a61b29f2c5c90b6e4f92bf4cef90b8652aac64c99710625d92c70d7231315470e4c889971292145ca5a86930d1e499c2e787b723854fa640e9620afbb6334c6c82bd131a5f749f4876731b15f764ca98cd31b263449fc898f131a637cbee98e131924a744c698d92fd209143b4876d203663844c8898b0d8613dc40d98e531d23ea4bf4949513160c6c01c81e12fe601b4b09858d019563ae2879824b1d31db43b498e320a9639e80d883d31c64562c72c98b103656d49cd91eb1f52129c82a58e393161b0cbf34f059e523c148ac58e1849a5fa2beed8df057a26444c6899700725f74bf4831b04ea4754b9689490df2262c448809b235a20749e1906f2c423c642779014b1bf1dc43ba98dda0366052c6dc039063648fa9afd35f132163263bc877720366322c6cd8cd2e722652c6bc4f724f956fe4b495beb1ab265c7ac85cf20a9634e4c586c322a563469df898cb19f3a047d058cd93321dac8ffc99912d226448ff8994b197266431b894121c55b1e4c48b132d8d632648589091185631e4cb87690eda252437c9266b18b33b4b9d58afb15e262abd0cb111312262c59397a1291a630eb6b91d12c7942b68568f3d21016306b1e92a723a25b5ac1bc1872ad94ad67ab92b4a3c7478c4c452e78ea24b9a9dfd3bf272a26229f4c23f00724fa4c1b58bf86365c8ac5ed4b5304962ee7d993b6b1733bdc88e57df9b2e5cfc69492ef2b665f7ac5bc4f70f7d4ec682593b0a85f0944a1758b5aa8e40fe7d696a4a17f42fc81f58b38f7e28d43de57198d5a5c62c58d0712cc562be40d984eb15b4cc4832581f89e247aabccd799167d40de81b981f255962ae69d9010a837506c8c455b7813656dac54d5f119ad5a360f5968c9edf3dbc8f550db9426436ac53c52522b162968f295b6a4b7136c92d5115967e445459e4e6b9f3e4d9c2de912aae735ce473558a38a4e1494a94936731431b6ca83539584924e52c4fd5b50a46596c4c554ab8c424edc3245023a2be247c8fa572b932e24fcb955035a06a408ac3ed1e5210e61f2bb2c9972eca52aac4ec03122654a76b8e900f2539626e65f9561aac25e9a87fcb3f2c7e2cf2bf3c98b09ee206ca219784a4bb1374277925cb13337dcbfd8d0731274e844fe90c2afaf0dcc1b692869feb27f48fa5863847e56da735c9911cd6618c4b48ff52fae602cc4980a1201d624ec0598632fae39ac4b498930496403ac49c98d1fea624cc059863131e39ac4b48a2500725f5c0f0900f313252740a897e7269539ae4c8989313165f5c4c7881b0d8613dcc3189691fea602c4c68e6b2b6a02849c991eb26e2129c8318e5d21fe4a1a735c98d2fae618c4b48d971fea078465b8b9d297a4b3c9689893164e409495c898f28225f945fc92d717fe3034a0092dd131637dc512896d063600e48e78dcb30165f4cbd7969d297262649a1947728f6534c6838e6b0496626ca4a4e6b931a351c65b97971cd634748ea97f51b565bc461597a6b1374cf49b858999316206c36184f70a1e57dcb0984a70a9239743505897a6964192a5fc83b2e99624ec49980b30c626344b497d7131e5c74807503b83c206cc8df5893b016618c4b68ff5131a5f5c94e898eaf9f4094960529da53a0d549b8529dae3a078404d831b00725bcc831929cadcb1534898529d860e5254770c06d2532536e06a80caa80f335cc21cced2e7d3fd67fa8990b093347498d4ff5b0c625a46fb896d1a8e3fd4b718b9d162240bc95c8989196e473cbeb8dcb301652f496792d1131a263c1ef941119965f945fc92d713c630ac5ff900f205a3034b8e940113162c9cc0c97f9291a206c27b850f0d865ebc5d894b928824e8cc1297a7254e335ca418beb2c7a32fc8c392df1b2e4aa4669973b2e825e6c97695b330920db46d592f925e6370c6d9953b2baa34fc6958d1326324acca0d9810b093262c27b881b288237dc8e791d52ab236aca2698493085403e0d3933d034e0694a4a8f9d20c6403abeac2af27630c4cb914ff5932226347fa89892762263ca088b1130322e7481792b92d7e5cf45fa898b291a2c9c5d897d7196e52f496792d117f24b5c607954b25ba332cc31980b2f5e5a74a5c8cd725be5f544fe836d06ca36ac6cb8dbb12da25a428786c31a8e37dc8618d0721c2))))) (q (q (q (ReplayFast.packedGroup 6 0x541ac79c9950b82224490c5017a00a405c11357019f4a12548319701241d4e1e3e693870e7a43e2981c9951eda49c48b4915f0b824a347d195ef21053db67b68fa30b82563a890c9890a1e1accac093791f3e1254890856525213afe4b695e70fed470e4c891c3069a47544cb5201adc6608a8e1d18d088643444ca88d72756262428786b32ee63ffc2f695ef13221b0c27b98ed2386408c900905f28721da440d84f72c421b0c4c4850f0d663ffc350869b2b22125494891511ec222e49385201a4022652c76d6e30d4163a61988304a757206c1ec93ab132e0d34c74844304aa63b4b5583bb057a0ae4157899511ae17b44c884f70d8646347ff96532dc24bcc1de9063034a04d49b794c92fde423c9e998f120d258843df86fb20be48c47a88ebf0736400c981839cb1e32654944952f2a5a457c37d952521f21f34a2d53d3a7a6511490a58efab2260a2c76d3ab132e0d34c7482550886264427b918d21a24704834881d0666588418d93b52b6a1cf4a1552018b823d4490057f3a8823cbca2d53aba3aa2642bf3cf2f1f455a9e27b944112922654a0696a6a8773a548d94edb86b63b6ab53d35d2d4e4ebac74d8e9069a265c1ad8eb12736110c12a831b2ca644cc83181a700da4914186908d103a26444a486f92c4163a64b6899508860954c7489970bda235c4c886c30a465e1cb29831b102613dcc6a8767231a3ffc1ec91bd0d3618cc31a86b32bce1fdca1d96ab05e20be483194331d665324138947b1cba4c9c82b97e6a877110c12a90d12b6e41a4a2087bf20be552c7a8cf471ea249eac74d1d513215fee38b95a4a53b26542f695e72ed61a6c3fb88e30ff24a72b02d06921f9635689a804b23d540f6af686b32481631ea459242a3870b2415f91f4aa9726543cd905f0b82480294ec6b50d4e435446b88312bce233c93888dd124e59ba979c3c31fc55e2e1df978aa3174ae48c5973ca8571b0c7f34ebba0e2541a8a6c98b1d1e4532759ceb31d760a5ab78ceab1f3962669988f9cae370cccb8d4e67a872556c82f57df82b63e728c6c9690ed6265448f88392a422642b29c04926a5403e41c95209db74e6c83258cd8c5a1aac8ff58e5888a25a44cc51ff8d32286434f4f578d5a146434c4f5b9eb63d5cbe4580bb01647fc3b58998a5c3332c97292e119be3384b3b8cd70eaa52e4aa398d9983e5a728ffd80b23fe4fe44c7899131b20f7cc7258d9b01647fc38d98d90be64152c6ccb9d297a4b3c96898d917d62fdc96b98cd1856110c8ff8cb7205a4fe4c058f5713221c6cac88ccb1b9610ec22287ed1a8e2ffc606824d1db626344c79411201e262458897eb205e2ec4be9898b16524ae481997e528025ebcbfc97a7297232fc66b918719a64b7cb9d89951b2e34748e7876b0eda639482a92eb1bee4564ab183cf2b66594c8c692a92e825f7c683831304fe399c6d589490df260662e7965910ba2222c6cd8d9319a26444c684450886602c8ff86211eae606480789890d5a137cc159569132a622e49785bd31165a12807d3f9007226543b697feb03347fc38d980b0be64152c6cd80b0ed62662c68d033205e5f4ac20d64f30825f228ffd80b23fe633422293f907562654bf185f30bea4152b9cc66d22ed5f76812902f165260ec589518dadae4634c6150cfa4da287c86751ffb0161dac4cc580bb19a602c8ff58cda7f2263c4c898cd2fba5ce4c6883df31c963464c798cd31a26364bee97390ece351c3b687690ed60af48e7964f1b964fe44c6941117fe26445ce94bd259e4b44665871b31ca44e465b95911f5226546cb883d303209348b8939b2726495c1b890d0b0332c4481792b92fca2fe460692d728024b74c0c971d1856403cbfc94b931325e9c68e96f0b0332e74a5e92cf25a22c4481792b92fca2fe496b899117fe3034a0092dd1312365c4ca87671a8e1dac6fb91cf13162c9cc0c86c31036143ca4697af176257dca1597212d3a1c94a4194b919c2335c9718ced2e764bcc4ca892f0b7a1ab426f8f6729554bce5f592ad197e334cbed979b25da56cc9698dab25f24bcc6e18db32a76575469f8d1d1a5161b679d912aa5a726444a492d2ae735ce44ca57ddb1a26364b2793f9131e5f24bee83df132e20c44ca57dda7f26344c6c964f2f92473c6e598cd131a263ca088bff173a52f496792d12fba0af43b587670eda351c4ca8d97106245644cb8fa51a3a30acc3693f931a26364b2797c9132a20c44cb98cd2fba1dac4c7898d0ece26443b4876d253a639ac36cb11205e403c95c97e517f261b460692d72a965fe496d8cb729725bc4bd397d32f5d5f76c6697391329501ea5c9406a61f4c3c805518da31a5e62c36d7d317e963669fc898f13226364c3683df31ca2654c68898f30da0f7c9fc98d90ed21db480d898d2fba26444c497e312c6256c8e18997129220c43b4876d203626249fc98c730ba40f4add98d52c09639638d98c6b0db3474c6c87671a8e1dac6fb91cf132a26344c79411173a5f74588902f25725f944c88bff297a4b3c5fc8c0d28024b4496b8989319a0af4c688dcb27f2332cc36824d0e3632dcc6392dd31325a74a5c8cd725be30acbd38cbf31ca403cb8e8031131609dc36183132bee341c3928ce12ff563966cb96f0b0db34749fc98d90ed263443b6901b0ece351c3b591cf132a26344c79411173a) (q (ReplayFast.packedGroup 6 0x399e4ca89890d6617b4ae092f331ee399c4c85437adc2262ab36d69120c5523e4a4948ea36326548d8991f131663949e2898904aa0ccc18095b52e4650b4b3689909ccf1acc4a498f9291e1254865983f0e5a57fa7f1c98931ee0f0c7f1566d932e2624359895b1166258c9c0972ca363647c4c598e5278a2624359825506660c0405295b50bda6414a17971b2fbe22e44548fa9026a26448d886a12dc618d48b191f526de26548af908f2256483c36d966cb23f25a4c8f834d132e399c1ad9437057a5aac831937313121acc2879773132a235c0248255320a0e84c799291254a5724176923aa86f647c9b9834d1cce0d6c1ac825531ca5c6c4cb89890d66143cbb9899531ca26444a49867286e50349ae97cab1e726542c290c71466206cc795731a0be5cc47d157cb93125f2c4cb98670d86143c45e88b32b82613c9328f9f2242173424a976ea86f2624359850f2ee6265482a8495252216149ae943724e21e443c690aaa86f1e543c790aa9ccf647c1ad835931ca4e6caadc2552ca64192c8fd91f31ca556c45c88b304aa265446b89890d66143cbb992f30bda264436198ed2742399cb55943720c663c440d84f70d86265428786b3270e3db2733c9890a1e1acc4c886c331da4e844ca97732046399cb0086db29f61254ac886a0aecf2644ac89518a81b414ca06881d061550de12a96ab2b5613dc361899511ae143c35992f30bda206c7d28995286e17042dd905f1f3e1efc36d90692ece399aa1bc995241e45a49528f6d2d2250daa7dc9890a1e1acc865976eb23f647cb55965320c60ae4be883d931ca095445c88b3115263c44ca896312b622f41dd831b2dc24bccaad85ed320a2644a7d899109ee1b0c1ec98e52ca60954b5589950572258c45488b912b60eecbe8906306366414353868b0d0e525c835880f2f02252486a95192e9e45a2bc0c6ab2bda0f644cb936f026a5e04847967d322a4daaa7dc6c329f6525c9819605103a203cae09377060a51e4ac8986aa607264427b86c3132a17b48ea906b2606265c36d936f2b22423ca21920eb1e345a4847936f249e3f249325377932225249ae9377291d58164cb936f026a423c94a967d1e3a3d3cb89905f246248cc37d9604a60713dc36185ed23aa51044cb930326de04d4c78940ca9f73ea4ada9629060a55fcae0881d0df6265c9b78135211e53ec918967d1e3a41a4a06945aa6d7265c918923332420fac21490591cea522c0398e8103b24a2a835c99109ee1b0c4ca91d5288255644cb906926de04d4847952d2e2659f2c90d4c9043e3e82c8fd6e1323e264284fc50f162563c683498f0a18f26549ae92172db2431aaadd55b13215216a428f9ea40351fc8a4827eaab722e427b86c304aa639497982bd21a241a43b4899511ae17b4aad96e106665c8c4c496c1063a1acc28793bd2402564481184952522432c84f85672ede1e44c909620aab71b0c12a98e525e60af486890690eda1da44ca88d70bda647c4c486b30a1e4804811955b0dbe1e443c6906b26d645442e0958eaab7262428786b309ee2654938912b2ab616ec7cf8495252249dcbb785890b163e147b0889b2c423e5c4ad89a4a7ab4704832881d27aa4e6ac90cf6124e1563eac79216b23f13dcc7290d120d2095418d91c106062074ada96210e7a50aa750c135294a3a8491c576f93121accbb7573791ca5cda7ecd1ed14323f62c8ec6b33231583e359960eb2372624a5a951aabc3266431b95e0b23352d434c5917832a3e82c8ac89f113259bac89c10b02223e82c88d1e50611578e4cc862d2bc5643e0c98191134564369cd8308ab97572c4cc53eb9d32070ac82c991320a26643b58943320a266431b8995123e4faa85ac6b30a1e42d2c85c6fb2461397640e83332ab1517e7d0904100860a5a802d39b06360c32adcc5252b71466e7dd89a4af074154bc157df82ba5f7a801ce931d3a540a759cfc91fdd64262e796aeaba71aac7e051c383ae074c7d0590584aa110cc82947d23863abc15f83d92ba6262c02599091d66400c10c919b320a0aecb559005132a470cb5588d70d660af475795d313160d342f6945f25e609bc18291e5034a5c048d78990a00b401414b826b04d25a4489983baa35f46bc72e93bcb213574c199898ab20b470c4ca95d3320a110c1ec898b00963acc4c496e1321226244c596e1069a17b446b92f3320d6426bfd8996b20f0d344c493312d560be41779063034a53249b7908f31f96416ae983331315640e1a69780a6e306949b85901a316465cbf251c38886470ac7fc6bf0d3d63f64c4905728f64a9401a920f1f4201cc89e58fb81aa44f280bc1332461470e12a95d31316470c758835b069a012c1ec9016b1f3619cad58f9eb1ef125c9488f1f24ed4e069c0912309b6565280bc333314a3acc16382672006405c14b51c384aa470cae9898b28fa012c1ec9723066609bc1338301052e0eec05380a51d565f7a8e1d1c3131149ee93d927f145a2642bfdc96d2ff5566eacd8dbab1eb069c94c518d8ece619cc5153ab8852109c8a451c3aba6262c12a831b2b6d4f1612a93c4aba72644ae991c3057a4eac4c497cb0d86110c4ca88d704aa143c3599773231a3ffc1a685ed24024bccb809159103613dc9c39302aba747544cb58f3b1e6417c7d2899520f2574c276935d307e45a42dd8f9f0e4e) (ReplayFast.packedGroup 6 0x54a29eacb131312262c59494552c795a9e6cf9462ab0f1ff4ac352ada05e4b345dc97e525824404bd78beb17fe4ab29d1c81d06664e8ac48d8911b816416afa981ca7074e0c1e183baaca73d149e7502384aa408aae0c52330c950b6a1697229e4f1d9c79357a3af463e72749ce9d1d260612bc6c2dd05a9641e8389658af475f44a9f97a2aaef16fca5550819f9242028fcc51926b13ace7ee8eb2aab7418cb8d58658d866192c8fc52326c95c36409970ca04726548118999123e647c3b595e11321583e36186372c1d46c66de885523615d7e4c481e1311163e64ca88d7106243aa993d0e125d55a4631b9670a047408c4c8559589a65652811d0231312265422196910d66647c2f69327145a1a62993c5ed2d221accc8f869aad230f64ada850f0a32262cb928333057a5aac15d82b9060a5a449b9834d2266265c993871531f15a46287898b0a2e144c1dd915904e65a44baf8f9caf1710e4bc5518d932a16ec41b912aa0472644811898b2dc220448c6955b12922654c33902313165b843b386f92cfe43e4b1096db211a47e294ec31b20c656da8fcc98b2dc2012cc8f87f706661e648fc8fdd25394636811898b2dc22654aad98670a4a579c8c6555b9322408c4c596e11022556ab59c299053e5acaaadd55b132e408c4c596e1132a55dc3ff9906aaef5b843b3991f0fee641c35995ab2aed556e811898b2dc226544cb8519320d3a860f88fd4b20f0d34b70804b07b2110c18d83332b6e235c2f692f31e1a641a8d7c6c3235d408e811834d132e47544c85023a046647c2f689911de63bc431a9828a047408c4ca97fb1d41408e7509023132a556cbc68990aab72644aad8ea1132a20c4811991f088617b4ae096e111ae594cc8286c330ce13dcb5393d5103e203ca02815b0d361ad435390d526f663c445b98a11f3e129c7e6555b9d4226544189023088656d4aad8fa92c5244e4c505023b23e110c2f695c12dc2265446b99052f160c6c15e876b0606408c8e090d123ea2074196833120d210649008fb51322265441895b514821b0c27b942b30123b3ca20869b23e64ad486386b52ed63cbc2c788dd11c621d48cd4ea1b20a26544cb8ea12cd250bc48f89910c6e6202a17d6691026148cc8289971d42594ca1797d107b217b44ca88d7272a647ca3094971f52056c09a936f299222ec8ac88b11d8e3afc84794790ff21ff44c8831b0d8613dcb8898d531fa13dc3619443242a48e48878611126e4ebaa4bc991132e594cc82942f2fa2647cb34946126de423c1ec844302b60eec75088130a463ea475f8ec7299217b44ca88d70636525c9ca86c309ee63547bd915f0f364a549464f7b9ef663f6199809b31fa3c3610f8299052d51862219653285e5f44c8188130a463a84bc5831b2736418c7ce900530c6434403698f5065a0cc48348991211a480436191f32ab2077408a86331d8e498ab34d905132e3a84b29942f2fa20f6422185ed132a235c18d9497272a647cb7094051f52056c9b783bb211e59a448f883928c214847bd5669b20a4e54b7089972ca650bcbe8940507b2110c0ad83bb1d4217b44ca88d70636525cc8f99032cd23c34c8293950636525c1ec89950886235c2f689971d4250bca02815b0776594cbe899032cd25b848af892712564a344c89069085259f441d88bb31cd59f64c884f70d86265c9b7908f026a056c1ec967d2c0a3d44af686b30d4e5c3440f880f134a22647c29231242a64849528073318d3c367bd88bb132a20ecc7389909ef7265c9b7908f026a3ea44ca960522561ad435386db1f3e59f44c886c309ee3dec7838f0d242a50ac8f78f4f1f0a203c7cc8f1f20be5c4cc8590fc9ef759f4a3c9713246248cc37d906921fa1f2c7bd5669932e594cc82942f2fa250149b7908f026a056c7d4831b088626541ec95b50a1e148450c9629276a456436d967d2c0a44acaf686ab0d0a457cb3489912d0213dc9b54ea1aca650bcbe884432f160c6c1ec82bd0ed61d9c18191c1320650144c895b5103a0cb4198920102b61b0c27b98d51d414f5672782b927aa41a486855c1888606949a2955aa80b110c9cd955a9ef7264427b86c326aa59f47bd8f51280a5c36a2093aea52b41a43df51af8c6a4e22b80d39b06055d6e37d90f89fc75054b3d8fa29ccf1aac2e29210a1d726542e0889122d14c9ec5098f8ad67470cb59587d89ba52aac7ccfa5266263e44c456a793161b0cb5351138d7e46aaba9d4132ea6520aa78c83531414a660749298a86f2cfc2ca8b3ca36336f4bca88571e39647ec8f89691331647e4b68969323e262c199825531ca46c41ac835b132a4794b8d96c12d56418c46b8fa52d224a94a1b89890d6653c4889987d0bda22f499390eb241d46c6c8f898b04aa639445491b1057a22f4733991f2dc2262a733c9891cce647c4c58fe313120954c7288b9117a0f64b5583bb323e262c19995b5060a2654139969120c63ea4bad4fe39fc626544c4825531ca22a42f692f313220ae48f280a70d665aac15e97d12e0246ba7f1c98904aa6394c8f898b06660c14a78899513121acc12a98e5057222cc45c88bd07b25aac1dd82af057a22a42f68fe325e609ccb489063264e3ea4be8936f2e0263c494a8f9f1e9e134cb864e67932e1be473383d904aa265cb5583bb066656d418289952b8252d41398fa92cd9))) (q (ReplayFast.packedGroup 6 0x36746da92ff28c64c7c98d9775263152a63c28783248e26246e599430efa1dac4c98787295265241e18eb4a95318dc4b4901b131255a4361898b1b962634a8d991d2b6a3ea40388077265a650495283b72089652603b89929d6b01c46e5898f07aa054c31b8969203655a47ee86c31316463cb3691911d6a3ea4a5281291f3e6474a5a91350e36452c8f34eb59b964cb4189971d276208447ce83b31d696506ada8dcb07464112952c98d0d66372c4c783d5132a235c2dd90f11f8e483c7e492a52a060c4cc9091cb3281491eca187850f061df43b58993148a1e1c03c8969203618dcc048dcb13260c5cb68881d248e525c8ff898b0666652419b832f0d3e52b4ca592532952263480d899312d218dcc04994b295a372c18b96d1065e0cdc19992530d7e1b1440e898f07aa58cc9818e63249648f401d8995325a49dc90790cb0b763e7c89c8f091b961d0c3a588df1e46441c3dd84ef22ea5384afd9206b293372c45888bb32923fb2a54c9690c6e60246e58993062e5b44a56898f07aa52a4b198e62a4a73f744c983171b96263c1ea863712d252d4a59853724a6463c8c89099211e5abc7e4950302ca653a84ccdcb131e0f548c7919103c24262929c98d24a616ec4ca5253931a483c46b8994a133264c18b8dcb131e0f544b4994f2442540c7e490f11329653e4c98dcb2c664c0c7d094e52c4e3ef621e8fbca48f264c4b4901b0c6e6024a568dcb062e5b444c783d5248e55a4361898b00f258cc731913ca48f264c4b48637301252b46e583172da258dc03c95ed1b96263c1ea863712d239949209263248e58cc73152478076423c40e863712d2264c4c584f70d8660a4428921d1f921724923994f05be4262ca7c98b103a3a0c84c8fa1220e3a542c993bb288a653c9295247a496491c8af89951ffe64b4895594fa26a48e2b1bd5ed132625a431b9809295a372c18b96d1131e0f54b1b86ab234e399493196331cc6262c27b86c33052214498181c32dd649f2731c0f701ae037c06d80d51cc558ce4c9899510724c0cb19924aa95b372c1db94ad279958de4c989690c6e6024b1b594d93260c5c03799472952492c74194a2b297372c1d283a3279965267848742ac6f372c82283b72a2958d6b1a96372461651e4c9831700de49d29ffc5c927fd58c61069630b28b06240cb8fc6b2833e8499c819b1f8d53964c9842305c25392871c18f2a0564fe406874cb1c3083caeb572f91ca5cbaca1c77d1b9609243b5899306261e143c3878312d2406c31b99431dda63846e583b7075618dc3c28783203625a43be8249132e210c3b58993148a1e1c7769829131664fc3c186370f0a406c4b48eed3052262c4cb8a451b96110c87183b70756210cab485170d7e1b1434c86b93282263c4cb884300963accba459418e3623947fe926d119e3acc7c58f7f226a6502c9fc989227264fac70d82931c1650e4cb884330ba428aca0c9a5101a1d0ac9fc9971b960c5cc04992f2da220744728ffd0e8644d47848eb30d2d64f64c9841f055e49d2c9dc6ad2d6a47fac88c333322164e634d8a290d2d493692688c6b26f3accc9ac9dd245964ce4a484ef2c4164c6ada8519061164be18b96c8b24b64944cc592d91ae00e44c6592bab6a1464a3b51eba3d603fc2c15929a73652747ce524990725c2a736ce7f1cda4922c93c99912d61df4c92d5e11496524ac91d32b13314826316892124115776aee8f9c9ebf3d7c7b487449f2f4104b5980772f893d864c893e30c424d7aa2dcd2b25e256cc97c9301217e4b249628dc31b6654ecaea9377b0b23502981d15f083e481aa48cfdd292255a2830d06125053fce2f6898ca1d343a47f9908d103a250c3be87b8af975f2c0e18e9b1d225282731ce8f20ea398c7d059158faa1f744d2574f9b5657cc6d996a6af0341a44a19286a8376304a0d96d6a0d720cc4ca54fba56e4c7cb258f6da39e34229c3c20b2c6148fe4c4803501f248fa855d7112f4d5dbe40890f8a2434f54b6b9265a9365072c27cd3d2b4154163169504af973a3474a94a0a81b546c4c4523b902641eac79c989064a00bc8df509d9e364272bb9c98f1f424ce474895029d0b01dc74297c4ac070784b01566d931e4ce47d081332a054dae8388f9f21264a8287ed3571f4139f673e8e84aa83550491353df81024f7ab89c92126562462839c6c520e5631e99c9502a49b29344625533932654cc9264e8593263a14a9998c6b2034b344c78bb11772640278fcbf31322303ca004f9990221c5c37c8742b18f3a1473e924cb24306544c74f85ab6a0c02b02c81d10260c1ab3ec98b1f3a479402394e2a52b44e4bc253e59dda4f927bdc98d131200e4a69938ca21f265c09995031d3a48c2c7ed66532395c4681792cd17725f94bd7547986a20d3c9cd5791af222632a64cdc328eb4b14a3a549792d2406cac25461862e56daa17c8d711894fb64c886c327d940de9559036a9773004a5d5669866e0cbcb13519b93162ca4a2a92c2a53f3cb494f5475a59651d496498e52069519618f94649e5f18849b293411319645e722904300e24912c5bc813316d50765e18bc5131e5074c8b51f7a11a15cc8fb54d5933218dca6a576b9d1a3a54a814fb58c6e480a900c99912ce1df48ad5689933224fcb4458a18df2206c3a158f1855e59429bdc98900f20784b1554058e26) (q (ReplayFast.packedGroup 6 0x42aab9bc8432e6d5d4eba98992afd33c04bf44ebb9de63aea81dd03b131162063be9880b0d756d4c3555bb9dde56ea894c81122515cbe775972eb22f069cc8b5903b2062662c6dd8db131150aea15898aa5e70904979584187866102b46c3292d196226c448988b0ef1db4c3b50c3a1862662c49d8931331627e28c989ea4b7496c4c956878d865a1abf7d7ef1331543e3b5950ea1bb266486e9286a3f726649038a4523f543968728998a7bf025c9ef50db9322436c94051f79fba47da7eccfd913154f5e12b93d6a4a763948975803b1ca600aad5c76d2b5557a63b695e8a7834f0469855e5abca266280bc44304925f52a56ce551ca25072880ce5b1cae5072752c62d0d5a47fac71d8e31f3d3b4e01c9334ae9f00ec920543ba2be2484b849500a44b48944c6517fadc6457c48291f4a0d341a48bf5011a02234ec69e91cf1a124c6aa54d4a913254c66b719069120e4a1a7dacfb51331507e4a4941ead4f581c80854fd9f6247a2b4cc91d2d31461e493892b13495ebe9fc88caa7034e044c450c791ae431ab1bc93f0f85615e7ff82c130ae44aa749c9992fa24e82b3ec3332cf93cae6df8df51e554cb69969648ac670954c974eb5932601e493a9665932a20e4981584d9dfe43f279ecf3d3099460618a830f2c4d44a640e881b226e5b42b82cfff24e93b4676e9262a35315048d453c19a6656349e051e788820cc41855247a48e264287ec98b22a23e8c27691ecae2b1accb8a90fcaa2f18b44909206a21f5b5413c54cd93260844a66994b9d824bdab40ce812275491e4c792470df218dc3c28783203625a4b40877d1b9609243b589930626491c37d8787132e652c361898b2e460ecc1d183b7221e44bc04d95b52bda2624a8d898d269a47947d494a52a2e3e7c89c913523cd443e65b8c2b32961b0c5949025259a4b3c968990117f24b5c81692470df6372c3be82490f0e1dac4c9831313165c8c1db899707aa0ecc88784431bea1bac21e8441176236ac31b89692d021ecc6998d1d0f6e351c6848785148a1e0cab5832f0666332c7688fc924fe2ffc60694012ff252e466b92df21c24bacb82833319960cbc6e5824913260c4cb9184431bea4094c8083b707460ecc21e84411762265c1ea901b12d230ac65b8d471a1244a431b91812cca2652894c98d231e44a431b89691326562c75a96332cd944a68948b111d2601d475a4e93a72a00e41088e932c6d5c164c48b1328aa5c1489497af2f4e32fc8c38cd32e7e34a469f95d51f9653f433593b7293e59ecbed8d111a4a34ecad095f31b664bfcb53931f26364c64954943b318153f65898b2913162624a2a97051b96265c1ea8dab1a12264c5f5937b00f258cc8198b9b1d264484a7e926325523e840ee974129ca551468895ad2e9d3b46361898b0666332c1978c2b1652409496692cf25a264045fc92d7205a372c1db899707aa0ecc88784431bea0e8c21e8441176236ac31b901b12d2264c1898d0923663fbca9792311da2035c7698b3d2c4e268c4c68b9b1d4a065c9608bc522022fd460794012ff252e466b92df21c24baca5691812a3621449ff949f19da5cfc6948d3f2baa3f2c80b86b30d86262c4c9807924a5405e58890ab197e334cbed8d111a4a34ecad095f31b664bfcb53931f26364c649548bff318150ee9bd8b9aae9f4be469293191a764c6cad0931f2e9d58de0f080caa2532634a088b9d204a4b349678bf917fe3034a0097f929724b4496b902d19ae4b7c87092eb1b565c14bd797a7197e461c669973f1a5234fcaea8fcb31824aa4ba08d111a4a34ecad095f31b664bfcb53931f26364c64ac196772e064edc5f592b2a95b262403c9262b297372c4cb83d50c6e1e143c1901b12d25a043be82490ed6264c18992470df629143c397c70d3e1a5c4c495ed2b6a652ca5693cd2c923decab583b32252469c01a92632c663a4c4c59829296e58dc903908f2a3a48747418fc928763e82749c99720ae035c7499016ad031df46e582490ed6264c18992470f6e1bec3c287870f063f744c796812e4607c40f789bf28da10f41d983ab076e1be4845901b0c6e600c7e4956b2a5e48c491c832f1da64e72b40c98f1fba1df46e582490ed6264c18992470df61e1452287870f06262c7c48969203618dc8ff904529c21a5cc1497c72bda0ecc1d183ab076e52dc4c48f7b240e44a48d3915f2a3a00d493192751d0626547ff88d70b7643c4c3392191f925a0491854a9841e49d27c4c969203618dcada8f88a9e7406cab48fdd0d8653caa59c98d0d764d228c0d46d0c6e6472923d247131225a431b87830f0a46044c6951b2966406cab486c3131656d4c8e94a932861df43b58993148a1e1c6e58313049255aca7090453282207490383b722be492c952899505ca43c432a87baa30346044ca54e393160ccc02594e2a30320e46e5898f02a6650c1ea863712d21e143c1901b248e2624ab48fdd0d86262c8c794a9162240bc96692cf25a264045fc92d716521afc3628bb118561df46a3876b1a12264c5228787196e0c4c124902d2e46110421e84431bea481c8c0891d123659045f596332d4a2fcc78f8d1d2cda5fe46cb958d2b160b6417094b92e0a589cbd7903920ea5e9c5ff804b197e40cc66592e1230e5b5c66990e12e7e4aa49758d292e8256cc69f8d112baa3494a9d8d3b2b42) (ReplayFast.packedGroup 6 0x472ad02d53f0195680e78f97f8aeab262428c9754b3a367444cb553782a654dacdbceef1dd666da889c99121b61b148895a01879a0f444d153bf9ffe4efacffd15f083e632ab56c7972d593fae80d8feab3fb1aa435c89a4ad8b1bd4b6254fda9fa4f0293bc98d092a49dacd3d9a71a61548e37c9522a68f264c15b9346a6e30d549b857fd830e04acbfe5701862e5c02971c41f132a52fc4c952dfa5be4b8cb7a8cd6a67726340f096a500664cea960d02f25814fde15793f6b3f713dc40d8582b3f31ab426f892f2fd167de21d843f13454ba6b8e92e89ebf1bac7af874321f20af48b859f592da3d5ace6d5ef33994cee4c68c15293606a499d59f397725f92c0fc98b2c52607c7cf59f1a92a67be18d9700b3db30acbfc4f8da92a4e6c7fd520da41a2652acac9890ffe1454aca4f939f263dc47c689a4a873091c92b568990665a2287dd0fb063a50e2a02c5250a4e5014cbe53f7a7ee64bacf5c06f2489413e14582789ef726347bd814f02a2413abaad755131151a64ca883528d167a64cc89691f69679e3619822b3b31f7ccec59e590221bc43dc59e3981a308acf0c897113a2692cefd0d72f6567768ac942eaa4b54944ca59db92d2676ab07d3792c1d519eb3d9466b3b7406c7ca59d9ad3e5f6acebc4df0ac166965d8898f131a2e74cd259d58c6e481ace9d15f2e1249d2cacc36d32b1434e86989a512362462ce8d35d219d673e47287172f9142a646b90a8aa4b423ca928a4b243160664a09818a4d749ac4cb5153911e22448a956fdb25a593cb7e5957b2ae2662b87cd311a660b6cb879914b39b3f24a8c587392b61ae4c3959cb8ff62692ce4c9691331671e78c874cae1b262c36184f72e19403e4b4900eb38b13dc4099082ae33559480d9718b387150c29d91309e8b264436184f71e8949ae2e68997112220c493559c1931e012c4c7813507be3fbacdfc11324855bf6b7e99b0a8471b0ca1155d1884a5742a6bd6b529ad66f669882db1a6566ee40d93c2b37356ac9334f23931a235c24a8f22b36f406cc34528b93263a0403b8e7d25156516ca29627134606747e359b5ac9e235c9ab598d85326632cd9d4b123b166c6b27992d04ed66be4c98079083e52a2905c96b11aa1ae4401891d241566b64c5858b101e47ca906d20d143a4862cd5c5c50c15570e2f995c2b3530844bcb5745928a1b1c4719744b2db65b44cc59a7b22a34cacd2d41125593e5689c8f94b0d32394c3459a3a26a52929cfc785273d66867e4999f932218dca8c54d789a2535acced1052cb1666eaf789432511666677f8efb1e022524b9859979316207427b9612b32b34748e78d251a7e34ecaea95a11f9661fa8edd1db071a0e4ca654f499e923d3432451098bda4422cc9d2ff21d966462e28f22a95f334cbed94af19c15f4ebee97d2b31f26341e18187251d53266d992fb29916636108827ca42728849094f7d8e863df43a5598b9316206ca154ed39da626328dcc76b29b2264a92ed3b720be49747d14ea981f6045475491b91fb1662627787cd0f89574e2f686c32ba5661e2f6896d249948ee27b89492475574e31095d2b30b262c27b88130d86148c8f95467a82a519ca0e598392da46f2cc0c305103a3b3a867d0cf132d65fe4729139119165f67cf86f12d8965ee8ac9354b2db20e4cb65817932e2394c0b59798dd65882cbbd1e91f5a4f02c8cc969323165d682f86eb0ece5dbacb7d96f133165ce8519520b2e357bc4a190dcb2df4caccb6c92123f565ae0358081248965a646f88e927c5659e7f68998b2cb096cad7586d9e8261b2cb1c3c320b64a92cb0cfa92c513e2e197830f2da1656e1ad90629ecf26542e288d71ecd50e692c94391f8649027e6c49309463f32b31d02325e62632887c77d10221c64293910f12ce1fda887c967221d3e06880949e9ee7026ca3d510f8bea443a7cac84311ca230acafc23f20dd443e293871932ba09248d186f91022210c47288cf078a443c89a898f32be239442188cf1f2a0f1412488110efa054c7b9815307b22644a49863708861a5c97989951d660d347ac4f73a7863dcc7c089910efa524c31b90732cc6110c34b8fdd0d7e656c4d28f8b2e55657e4c695a51329443e3a1874f1f9a0a84887595d9dde3baca37c84311ca51baca9d6e332a5656e4c783d5286665661b78feeb2af24fcaf28a2b240552bebed94af0eaa337acaad5a13093612469e5953880a480aca8c44304aa5182ca7ce571ca63ec44c5963f023145764a197a8a97f1c54a5f4ff593323fd48ae57a98ed620e4bd45099a3566454a99565da2be5972afdc6431ecd3c8e4c69379241d590e948925f2c8551861579460a47b44d4a605949adaa4172a31c9992146456a952c1532865650634c869d131e3f740258fef0bde05544c65615ac2a3ffc13b5943a7fa26427ebcfd717864b3ca5e8b9d173627845e2539d933225a42245281932226644a1842cae2356d42945007adaa401a804c98900764022b8ac6ad2e29615e1619856b29b65344c458e79076639ac0cc8373031622e311988aa5273bac9494f2f8d863cba81bd03725594a7611f929cb1ef63dc4c6554b8f32552a735ce6b1329628e3b398a29d8f1d9c76356118c6e5842b3ed67d13154a5680d9294a7ff3bc49ff4e63819e398ac94d9291311407e80f9710b20f3bb4c8350aba03e)))) (q (q (ReplayFast.packedGroup 6 0x4b4496c92d723a22fac5fb5213a4262632b38d5ed23fd529e12594a6a81b026cada940ca9774aaca5d50bb967e165c59e54a7862e091401c9046b4774234af798b2aeef1aacbbb56cb84aa5b2a796c7cd1e5a62cac0cd8193476262428994a7217656d4d1d89890a32606434886952ce2264c15794e0a17717b489c898d21762652b38d6711329529e2f99818b22f392cc8b5819932a68ec4c485190a1e144c28b981911ca25a44c594a71e22264c80b97e2b03323944b486f920e2110c8bc8f950c7e2654c0c8990b26f263c7ee8fc9326d628e11f985ea66b0c6c1248304a7a3671c9e85a3b92d268ec4ca4f0fb35e3e72b48c079083e5402d1dc8333476110cb48893f2b6a239478895a5131a3c3c4c79a3b08863c44ad283c5325a4cd44c994a71dda628a787c8cf0d223c3c2f996712146264ca82891922be5c24a80992b26594cd6d1d9691131a56d4c95987926593c46ada8f1122da529c4c958a391ae2634c969a3b115a0f1422195b5294e628c7d2904d02ae4cd2d1dda3b131d56be42e9430b47725a44219a3b236a2652d1dc8e53476262c4b49691127e56d44c68995007242ec1268f110e2a56bca538993055e45b420083ef2876589479490a720365ffc7d494e6a8775c24a1d96971f3942ee4728969108624fcada957111865a54cae90bb21461a444c9891910c23aeca5a9476aa030694a8054bbb18652ead1dc5210a3a68ec7cf90c5131e148c18d8521347614747cf89692d2224fcada823f345e68dc7d593d71f3a053ccd0971eb46f26342f68f94a18b1bd438a881b218a2394d1b4f0986120ffc1825a2f87fa100c1815a3b8c7e4b4ab48ce4b1c8a5a44d1d95b5345e09348325a2fad220aecd1d8e4b1c8a56d4d178f09235a419440e995eb45f68bc4c9876b127e265448f94f12c4941361249064a1771daca7890baad2368bc4c9899112d65a444ca5711abea65dad17ce451c96410cada9a2f211a63d2d17da2f2e2268ec7258e452b6a413449f877d2a4568be7228e4b208668ecada9170ae2325a47228e4b208668ec7d3893f2b6a5c444b48e451c9668ec4c89a2f2c6e5a444ca563793223e9cb1b8527346639147259043127e58dc4c886370efa59747ff9946b4673aec7cf9a3313295c464c585232d7a0c5cb0288e528de1bccd1b960cb45f56d4291856f0ada5314b5e906eac6f26444b49637108668ec7d3893f2b6a5af4b5b881d28de5a54379995d27863aec3c19a2f2e22512c806930b0a5558de0378e451c96410cd1d8fa7127e56d428c850f0a2e53144c5824d2d6e51bc379881d1d761e0cb1b95271ffe1e841f89946b47724fcada840131ca0ffc1f79a3b0a1e145c4c593df2492110cc728fa7347a44e4b418994a49326349248993328e01bc18b924b13223af4d0689951086570c8519504b41b580c0f0812b1f42415cd065249932a5a444c85a3b88866394d1d898d249268ec4c683ff2b6a63d48468fa71c96391449f824d1e221fcc83b899323922074b068f9f1322619c4ca5249a4922652d1ed249132941de1ff95b531ea42343f9824d07fe56d418d8309103a41da8ecc8d323b168eeada806d2ebd68e603c9500b46f15ac2b48742b46b4f5c7ce5a33b0ce64ac4c651c7ab16435c8e39188b4633a7c88d5a2fa4e62184a865607a63a581ac3dc98b2c5261eac66c5ed12d26332d16c9990ed6250c872524f824e04bc1ad924e9d773bd48518ebab1d3095422098e8a11700ec01c920ea8d326544979468a37313dc40987b8b093342498e9848b4534dbc9278fc91eb1671ece387429f0b143ca4453619322188436193609ee73dcc4c4552b9b7636f4450952b28ce26349e2d411131d55eeabd97daa8433f2409a974913213d563c389989cf31c5c3c082af1cf21fdab93c6ad09be5c9a954c443069a1052ba0d7db2e825bd495455b7863656da7eac33b07b63f52d08da1113253d6eb6b99fda95a59ecbd94e5d93266844be85697ad2e52a2d15da2b0e2e09344c884010f0a25a4203840507e25b8ca268e5d132645744ca4e5d932257e4bea8ffb131656d43618e5cb45768ac4c989692dc626448ae8994b45768ac38b8401049a67f445a88ab20363d6c7aa97d5308e262c40e9421132167f64b4871708025b8c1268ffb2faa67f44c586c3132168ae4c788c112d21c5cd1589690e2e100420384052dc6093419993c51f0a262488492f3131968ae4c59a2b13120934d14881d08020fe420296e3268a26448dc84f70d86508434b908b0df63d54b459628b4575b8cab486c3132168a62008407268a0c0272ec99109ee3972d13da1b131568964cc87853249688e4c4806d2ebd462e2f6959ea2e720c48b95831b062462aa93c0a52a4e4912d10c93f2411687e27b87baa427484c90a574392423fd2a43cd971b3a521cc729742b43b0b7416b96269f7b10940f183151f79686eac89982b433092422183baa287054c72d8e571ca60f54b36525586b64952acfc5192b3d50f6a1e9142aacf2cfc59e958b2ace5a7acfed5b50d2d66ce35499b333f9685e33b8990b42b4fe41ea97e2abc726643b595e29fdf0af43b591f4aa8300dcaa05935b26a3fbad09c34d11895326a9d94c8ad271c5cb495a11864a66bad07c0f9341b00cc06558d79286635ad05c31b047e5b2ad04c83922f1599e07b9666b40f00e41e1831b0492) (q (ReplayFast.packedGroup 6 0x3c2cd5e8990b593137c356868d296a622c4c85ac792d647e27a4d7c330954cbe4c9932f09be24bc2a18f492c0249744c85ac5a0565d02a42c98d26f25212997c993265e137c4978f48a65f4cbc4c958558c1e669aa91c9970df225249379522a7e3265c9f89854b5872ca42ba8b26b5832484a6f5abfa97e5e0ad5ec5f32b564154bac5abbb0325ba2d5cc8e5088663942f694513056211438a961aa92f1ab449093a5201e1e0ca4b5ab7a92a472ad5ac92f1062171446b86490cda5d72803cf03200d6aceb8f9a5eb563237c46988c6b01b5584c06526f8cb219549375aaf91ca55c2cebcf151e26675abaac0392daa5d52803cf13200d6ab639b940799c2332ca035517933220cca8b5aab82aa3d5ad54c64b3552265a803d30f200d6aa632793b70dda49bad53c83726d96a9641895752036233442d9506b5470dd41be9934b543262c8fb9824b53f20644068f60b53b093447288c2b537204473c5a99a6e65b9c1da88c2b52f4dcc1d09a95ac9e45e27c0d0332dae32dcbbf8f81256569064199a40b5271dac48c588f9a3a473c6928d3f1a76623ad24da491b396a46594963cb51f3eec4d254c99a524bb469f95b32baa5322d46cbeb3495581eb0395a0b51710a421389a2a34f1acc4c491a7062e40f2a61c07929853e664728f98b5130be46a35a87ab165072d42c5f311896a0e0c58043244d4e568628beb1e3d5f4e65f97d2b3af1ab4ceb55eb93325f44c495a81adc6624ab2ccf9f20365962902c8e3128a4812acecfc30a9e3f82a62c5ed216962c696097c12dae332cbbf956725656126c248994a83f206ca0f5849b09226429b5ccc120556126c248ef51dde428ac24d8490c6e6064124936b131e1bcc2218fab202e0abc189898b06161b0c40e98b12fbe056cd3b815302ba5314350959d131962c6c588989350257ac9ca5a81931a25a4a44584993261c54ba558b193161b0cc0c884b0de6110c8a998b126c6262ac58c98d07862394867834d28654dae7778ef31dea4dac4c8909310962504c58885f11ca1c4c37988890b9a6942cc9d5f31b66664ab03d607309169fe4cb923713fa48c2d3ec42708324aa2d3dc98b1026148cb1cc6c32c7169e681193d713194fae74f93eaae87457cba14f0d87be012c1998f0cb4ef057c4c7527fa4fa64dc93f5a75849262fad39cc2b2ff169c64c6815307864d5ad37cdbb113e36f2d36c3c3343169ae4cc90a3324969a64cc87832925699ec6296f52e7569962879359131d46064c9962723020b6492554c5813e5312d31d7cf2f816986a3397c0b4bf610cb9f96f5adea334accec721333a579ad2ec5c51329696e7788ef30c826472893c989062e449a898c9931f8a44c2d2cd6e31fba1a5a817d02f2e7a2ec49605a57903a42dc4fc8304a8d713dc8e4587f8376070492053779b2e34a497895b3132a36ac692937728b657546dd8dbd282661fca359a48b26b64d44c75a5590b65b6ad29c98b2482032c287858d2e65694640893d0b49f639422190a8b49b17b4b16575d9f464d74bae5a4bb0964c2cbd35a49ab4265dc69d5a4793162c9cd2355e5a1465792d23d48d25856916bf291972049690ebe09197206551761a7822128b962562769894b483247c3b5950cb47f264c4979258a42b3ffcae64f4d8b823d3490a4e679cce26329efcd3b27bd3eee7dd87db0fae3e8a8e4c81b2c4141de96097c0b47b4de4acf52e7a5ce4eda924c77f2a454f7ea9d95a1290d4c2e5ff97c0a01b606431b8696a897093418d87172e4539be7388e6ea04b4094b9e8bb12f9d4f1695c97c3278a2e6aca3cb2932562c4ad01d2d53405597681c997d25ae4314b2e50d39066434a8cada3323295cfe677973eaf3733bcbcd573b99de5cea96fcced2f3557c6af892deae3f57c466c54b9a9724b7abe9d4b919b15a76610969caf4f3084bd34fd79fae2fda81bcfd717f14b467eb92d0a59f4b3c5fb597da59e2fe281cd2cf25a15206a409038a067520481952b9a9022fd2817d02f25714b3681792cca04b409495c4f239dd63c8ab8cc6212e313aa67518ea8a5273bcc9495a1f903a687ab6dd6db32f9407e80f9036a7cb18ec9f258f7b1ee2622927c15b249d54dea9b898eab6f08fcadb525582ae4952cf2c77b33c95a26b448998aa2f545c4cc59d3923e674accbc333332d60864219820b2eb3c04cba5209a41226629ffcef527fd641e31d9906ab773bb4add54e7a9ce2662b2fc76d2cbd5cceb99898aa287450c4c7543da87a2622ba2c9632e89654e9b99952ae5f3bb4b9754f18ed253c2c3bc62530ed5006b7797f8b203204caab87f6b15b092422198acafbb32dcd1b509fa13e2ca2cc8c98d0d566642a70cc2b17623f5c4c88bff29c25f74b4d990128013aee5d88fd7307a3aec615969b2ff22644be9971ea74b1e149d25a03a5ae680ab2ed7f92d35680ed01969aa8035004bfc5a37b46e2ec47eb5a37a5a268dc5fb92d7185640b27e7c71b1f9d68ce81292ccac6f45648da571f97f22fd4b7759a192d220e48da4fcf894e3f3ad1bcbeb185640b475d8991320240948178b2916261b0cc755a2f869a4a92862c99117fe4744cf1591f92da647a75dd2d117f24b5aa73c96910865352a00cbf9181a5002794c98b165251548ca5625a0ae032a996cfdb060964ae36198ea9e233f5c5f592d117ee4b5aa70cbff1322) (ReplayFast.packedGroup 6 0x27e47ee91350626494c785815521ea061c0c4818b27826aec66596b9292e0becd2f820f2f2e107c7365a5f8d86262c9b891e4a92f1a34a4b8df70be610fc21d86c313161b1435f98e51b963474d598cbf34be334c6948d3f25e2351c38b9565203645649cc881105e6555c8fb87f733ca200c3fd90c0a4a71ab4ceb98e513221b0c97f899735922654a779ab9196e2ec49689ac334662ee4d22903725ae30ac81694112bfa2e74be797c32dde5fe4a5c8d0921c227e44c58dcb1a3a494c7ab95853146351c28b8513199645648bc88d111aa501c36286bf31ca44d449083ef1286541485185bd2d0a192c32a99370c9268547e187330e6a42643dd54079bee501c3929aad19c260349bb5407afc61cbca038ce1301a4ddad59cc2b2ac16aee4c5823f1e1a553cce094e3a6724794a71580db01a3442d5cc6ad09be56aca5f901b3543622cc155aad8e4a6ab2a03c72f0e82501ac51c33331454bfe4c899d7359223944ca95c325fe3c2cd5e8993226a6b24ceb89910d86265447295c325fe1a347859aa11a8e32dc5d892d1358668cc5dc9a45206e4b5c615902d35722634a088b9d2f9e5f0cb7797f929726af468490e102aa1ab4d5d8df7223e262cb8e89f931ca372c68e8fdd356642840c3818b1b2e4f0497595b3200e3e9c9ee9aa332b251d49b88f9ca8eb09149a653dd9b524be4ab093dd28e9401e4ca9ac933ae23944c895c325fe3c2cd5e843f357226344fc8fdd226a055468e8cb731ca1b0c4c5941135862ec4d198bb9348a2e74be797c3185640dcb7797f90d5a6aec6fb92d125ae40b4a5c8d0921c26acc8508d97030e062c9e092eb0d1a6a846a395b3326a20c4b8e900712921b1435f8dcb22723e7cbe48fab11aa5914cac83df06e6332cb5c8fb728621734ab0949f197e610c6698d2927bd591646a88310df223944a496452e5a49bcd68873f2dc2448c3dd8f7128794f7ebed8d3f1a22575469293de9f6f43547db968f2fa24a32d50d5c311ca252440882ff05e65594c6e9557354241ead59c3131a1220c447289491856372c7e494211eb250c4099889135662394ab299f531ba1decd525ab3aac2527ccbb8d47197e365c9759ab32b6634a469f95d52a76521cad08d3b1a4a3444bed8cd3199608fcabed54f32214bfec7297e30e2a60aa978cd1d1a524bc46cb92f51b565754a9d8db325fe265c68e937728ea34446e197db2afa5512afed1b52d06442441d94b4a9df2634a98851322116aeec728921357653bcbcfcf0b0be6428a9eecdc3197e36ccd5993dcb3af6b246e59ac317621ab44ca99d713221b0c4c5979f1326341c26f95ab2bfa2644bcf89932b562654cfc84df0d86262c36299d735923f7435691352b86543cd5a971d297e239489c901b296a3e7cbf18f030946256cd32937120c650b412297d6abfb265c6d595fd2e3a52fc80d988b296a3e7c78184a30d3225a4615924526e2418a922d411239e137c361898b23a23474d198bb9348a40dc9688fdd0d5a50b41229245125e137c361898b0d5a171432494ab26e2193c32686eb23ca4fa49745245973a5f3cbe1823f199609146fb971d1a8e32dcb3993712fa2479497494951fea0cdc1978419037607040db8d972cd2491406a921b2a8a56b47f855fd9326137c356898d0bda235c2e2988b2bfa4d24ae28fc720aa4cbabebd7d12fae64d41b7837b21a150b6c5f942ca5375c94a165ab5b3f2137c356898d0bda57f4d5a579f93221b0c4c599d72faa0914125979f132e4a6c4b495eaa5375e7c4cb99d713221b0c4c597d504960914af59ac9132a2644ceb86c313165f54bcf89972536093435691351242403c3c2878320366854c9b92a332314a6e356898d2a6217b42899584af3f2ec49689ac334662ee4d22903725ae32dc86292dd17fe675c4c886c313165f5411f824b048a093436286bf23a2351c4ca9ac91a3a1ab441888e52f92235c4c68b9d28225f3cbe18c0925c26364bcf89692bd65912bcfc6bf0d8a093447288312f92235446899a72b86092c1228dcb353a3c2cd5e9ac1185634246fb956121c232fc9759ab31a5234fcaea8fcb2bd65e7ab22c8d50df223944a488312c8a5cb494d885d21aa21648bb880d23756156c2a91e8b3af2654d64851912da264435f86c52aca675ca3e871710226a6cd698f0b0be6406c8ac95572db61bc49cc83130fee5dbc7ff8803322a4bdad69c96d1ead620649098809d4310a419b8ea0aa63263446b85c5236a5a0c41d9484b3af14644c9892f0ece1ffccfc960133ae54c2d68c9971292435437a88e524d96296189823f31496b3e69882e31a656b36a0a9188b597610c96f8d072fb65f54669823f1995498665f9ab2a85b50b493051bba2ea4f0a8fcc4a72f056b262219ac912da092445988bd12b6258c4ca91f9078668bc4cb89910d86570c4c59017132667e4ad594f11f3e128cd32c9972e5a6324891925ca3f32654d64896d144a1ab4ae289910d86262c80b899309be52fcc459a77ab563e7ad64c6ad3592054cd3b91f934ca46ec4c6898b0a26405c4c984df132a171446b94bf290a622c4c85ac9b592264cd65901713161b0c4c8552397862f140ce9798b59744d4d659373069a0ea4759974913216b2e1249acb131a0f0c4ca9a19254a4fe47ab8f0b0be6555ca918990b59714648845ac9932a52fcd6486ad0d32))) (q (ReplayFast.packedGroup 6 0x56e47cf50e7a61e3c5c78990e71322265cc5d9988a1cf66ac4c65989a61e3c5c78a92792b6e56e43b3896d09461c5ca5f975922b263748bc93990e7223a446a8f19a3565dba987d30f13223c64cc495b6a61f263435585ed26924c3cc8f8990b31320c447293510ece56e44a486f910226374cc498bb33a13c664c889971e32262cb8e898901360c6c01c95b72a3e4dc483cd87f20c63fd2abfd7c317624b0ac6fc7170e821cf4c6e98df2afd3c66adb95e91e3255d44b6852332721b042b897451062204c3b395e90a4624bc83c90e70f8e1f2c82f935d2962170c8db88730f323afaabad57530dd3c66adb87672bd2148c4b69135132e1c5c25394bf23f25d64b5a91590b7a5abcd0a993732714b86987920eab6f264cadb82af25c23c4c78b8f19319a262419299ab131a00e425288e513164a0cb5b944b1e7d58e6b1c898aab6f4b8478c98cd13262624252898b0e2e56dcc2959ab91ae66aa970c99325c20abcd26898d0d5663344c4899132e226444c992e1055e69344c686ab13124c2482259719062235c98493cd049a2394be45049a2026072970da4d319a5fec4c652838e6e611c11f904fb082413ad26c993349a63349b0935d13223dfcb965a4da6f6262aadbc2af2b6d6336c668f13349a264c941937b13155d0e1a692f2a5071294c66d8cd250663344c5937b13254a0e4c686ab0bda4d24987cf03261e40227bfc993055e2624192937100f266bc4c4939b2ebd63364c98997319a265c4c98f7f12d2624a7bfc9910c423dfc524899713264a0c1579743094e262497099731f5217ccc049671294e4f32970c9973126264ac66c98d319a624a7bfc99713263dfc5ce98cd31253dfe4cb89931efe25a4c494f7f96264b345d88bb928225f945ff92c12f8630244c98f7f2b6a51da7bfcd0913222c4c9668f7f17622ee4a0897e532fa4314bee8cb725c2438466591d131b25ae427b86c30c42265c94198bb1b96264c15797431a8e365c6d59135209265c49d68f4524fa520c8f48fa33022610c97695b32a7a20e4afd979eb1770f54a4b5283a26a264c941898d3176593c4c4898d0072148c4b689971322188436184f73102697c7d993b720b2412486e58bb932e264c4c88621310262ec38b852312da129c89a900b350a233482495570e7265c48dc5283b23e2642a4bc34d34d962ee27b86c3323e18844c48039069a0f0c86e9a5f317641627bfc9971326553c1ef8989064a3dfc4c48993064a525cb2788d72dfa64b41089a5f13213dfec2396e12d7a08fc15799ef103a0cb419895b5272604d47bf964f11ae64b413c898d050a0a740a7968d25065e44d454f7f932e04d415783df226a3dfc7758eef1e163c0ccc89935029e3f7491c99392d1e25a47fa4f7f932e0abc1ef8f7eb49b69344c64f7f826a3ea489a89910c421b0c27b99e732e21aacaac898d2146053c7bf8ff4b4bf2634291896d13120c9431086c31e5e4cfc914933900ea58ac9218f41821a6612a4bc4a71326265ca4b87370e825f24805d00b2bde3d044c85497869a4bcc4c6991f13214c26310986aa12f4b04be1572d932e2394b9659c58c4225a4ae19ac0a493252427a9248a4f31a9435f866924f154f66fb953cb3571aac2f699aa9e8318843618f452a324ea47d18f412aae6712805d37310724372a8fc9691072547a7c1cbff176263027bfd68f247147e6a5f91f8b4db054cd365049931200e4361862127260d54797933f2092563aabbcef91e0255daac7d42926795e7e31089691286248441c86a32f3e2462bb0cce12cee1ca439597609d8f25b47634f67932a26342f688d70b8a3d9cac75abb8a32675c3569822a4a726449299abb132a570ca5f94b4a7b708fc9ed50cfae3a418a929d2530c422642d31c98d17365054d315253b3ae1ab4c115abbb5761464c0c95b513264f0c7fd8245049657aad5dd9d7132218843569822a797266449f93caaed35d046884ffd97726912cb6c96932d94f0e4c889972786264c4ca95c333ae52fcc5e5205903248127a3c9970df223949368f471ff94f0e35693c30c56144cceb9822a787264431093c313221884bb4899733ae1ab4d5d98e508863f04bf8983b24a63c2c80d95b513164414c5188e52272433cbe453c3933225a49e185171efd4f0e4cc899712d21884ceb86ad0d463c2c81b4f7f932e2664421985d28c5433e4cb88e50de6433c7bf97490b9a2654bb288d510ba21648bb8f151e2e671c406881927c649e486a5177a76e45dad5dc2af13220c4cbb48997357656d428785171ff64ed48d69105049a207437c894927865d24c2e88e5219e3c647c185cd1ed6402c84b8fa3095a415427793090f761f7c3e9876104ba4bdad5dc99133ae6092929c6290be63f02863c9951062431abb4c9910a326094cebd9d70c4226427cdcf9b2ed14bfeceb8621132153bed0a9934a3033ec40ca861ca9cb01dca729180b593145c2899158a06f17cca315ac39a12610a9d8ce4f1c9a52549d85177a2ee3e8ac9fd93f13494b46bed979aae0b48348af9704a1ef4e6cb5e526b9fa649ac27a90f6b57356d434c59d7b3ae26644b4996d13296a761249a9cb3af675c4c889953572264c65b8bb125a26b0cd198bb9348a40dc96b99d7185640b4d6498e5132a53bca0895fd173a5f3cbe196ef2ff252e44c89ab91a12438436192ff132e) (q (ReplayFast.packedGroup 6 0xf7c78699312aee650409a899132225594a715577b1ca25b4c2354e387be262c02586ad304a5614ca08fdd02aa406c09a90f51f56538aabdc74514761d22aa4c5eb2a914abebed92af2af53c4e9438d10a1cf55140849882aaff4f0c987548793165154594919b34856986d3096d6b03b36ec6de94130732607299fc6210d864cfa9b4d0252f862ec4be756d9932a24bcb6c935d26d1623e36f9166acd75054b3d966aadeb0c6421d830aa5bf4b7cb7a979ab5973bb477785f5305959de59f85a31679691688a98c09e53566cd3789a4a4f320c48da54c9abe25d9487094c8adef0d54b7b5097a97a40bccbe96ef1762425a78bc6290be667d2c53d62933cd559eab398c0a55f262c59492aea54f559c953576d8d5625b4bb69511314e46d29d8d3b12bd53c566658f80a02b262404d80390636266481d9a2330fe4cf49465a29a0826a0c7d0581f8d86607a8f7c58509ca3f627b7cf611ede47ba957d567255d4b863fd94b0a2331fec88c52879982334cabd58ff8d4a63fa876c9890636083c82356d3ada643b2b26c1552c99685e60b9a171829487e72d8e592d4541f677b8ef930213c0677f8f013021625e7288e532d454c467ee94989e0747e4cb65a21933220ccd105765996e4982a13d32b34594c3e8fc996cb2df26643169a2532dd65b64cc862d32d950664cc89412a2d6876d0e9418acd759aca0e4e5d932606948218e5ca3f326448fc930f131a17b44c486ab261258b418d8ff9836606bc7fc53499326589cb47933900ea0b8492551f9a3f24d244c895c311ca20c4a1384a5094e3dfcbb2542793264dec4c555b7a20e1eea8fcc991269247544c4831b00724c3c81d898aa6934d247bf8996b41325a4d04568d87925a329a4c9912a3e265c98796e3131244d49a491f90d8613dc7d495b703665d7c9c99309284e43429a4c989063600e4987903b1315509e3239058ab6f0aec831949526954f26aea8df72791658e1a69962aec325b435788d52b0d4c3e4c8930f2ec24754adb5765aeca4edc361862126c24d7cce884f1284d4c3ebb095b7132e4c3c4c686ab0b8a235c2f693491e3a48447819009093e4c44c4b95e923f24564314907d1e86487ac4bca09131a17b435585c51312235c8458f1d06364c24a8f91f9300261fca3d8ff5057a59e4b1f925ca61f26444c495b7261e5d8450484a5132e00e418d91350c421b0c8fc84f72a3e3ea4c4b93432929625ec4b934b2726418c943978120b265e49db576193224c3c4c4898b2ec21be4472883125c256dca5f95c3129268a480a8f151e2e128c93c90551f3e13d4b3f98b3101a1cd440c87cb313540564c497dd261e262cb708ccb2b6e5d8441888e5202a4b949709a291b96570c310950f185650448e794bf16264b347948b29348a65f468e94551a8e32dc5ff90c52cee69cc80d91392d722ec48b998c5173a4bac85592a7318232fca57977f3596344c694988f1a7e5754a43589ba9625f2280ac9490df2337c670872b326640549ae85cd2861521e6fb977f1a26349469d95a12be6521ad14d71d013669d4c56815332b604a4d14567792921be43b684f52cfe523c7e9872b307d5d86970976113214b864c686ab0b8a235c2f68f1d25c15d864c4930f131656dca8f8df7132e473cb708b13259a3ca45949a4532fa347466597dd196e5044c5d8c2b1b962ec48cd97c32dde5fe4a5c96b92ec259dcc6292eb31355d8658989892b6e52fcbb08bb12336406ca8f957f12b6258c65b930f1312262cb708ccb18562c4c9668f2916526914cbe94112f865bbcbfc96b92fba52e44cb98bb1b9637dc31095b7239e347449790e72ac22e7465f86ab0b8a699c975989b19c24b9c7898648a1cf32dc987898913165b846658b2916264b347949a4532fa4314d3996b92fba52e44cb98bb1b9630ac01c8df72b6e0c6c8e78d1d0136515495c9561197e699c97590e72aee337c67087290eba3c4ccd5892f20be46ac35297e8b35743e43b7987f1fe955fe98789973176372c4c4898b185650446fb8b13259a3ca45949a4532fa5b8466594552b6e5f7465b957f2dde5fe4a5c96b9335633844c491cf1a3a5b846658d472ac232fcd338cd325d66b2cbed8d2925266652c4dd7c3313655de4c496e11996334c68e8d4735965f6c6948d3f2baa3f2cb3a95a11a763494949cd1126f6341acd5c7250e5e5f8a789c98901363f0cbaf5761a61e265cc5d8dcb1312262c61594112b6e547c6fb91cf1a3a5b846658b13259a3ca45949a4528aa351cbee8cb70eda5d8478b8f132cee66ac9728bb1173a42ac9498cbf2ff25c7cd338cd335964bacbed8d291a7e57547e596752b4234ec6928d1126f6341abb0c99713165c747d3933d13120c6c27a95b70eda61dc26a8039013624bcbb0868b2fd2417cc59987f33355d864c4898b2b6e026cbb0876d09aa262401c892f0d561714abb94ab26f6078487d5761973a37dcadb8989261e262c8e78d1d196e5b846658c2b16264b347948b29348a65f4a0894552afe5bbcbfc96b92fba52e44cb98bb2ec263149759561197e26244c596e11996334c4cb98bb1b96504468e94551652351c5899acb2fb634a4cca8d131f065dfa87dd05f0dbe43eabb0c4f50eda61dc26a892f19c25d8439797e90d121c94bf150e7932e026c40e937125d14c3e4c8930f21ce56dcae184a326a2) (ReplayFast.packedGroup 6 0x372ca3d80f701f2365cbfa93eda9fa4fb275fd37d1322525c4c5898d0d561884c358993062e265ccd0976d288a092c9d856b7903a2044b5b537d932218844c688d70d5617142f68f1d28da4df449794bf1d7e57a440d84f734f2137cae294850c9252ac8ac9a732d5d69e636184f71036263435588d70b8a17b478e892f30fa52fc310986b2c5a00ec9879a792c5247ac18d947a9d7f4df44978991131a235c35585c50bda3c74b168ebf23d2137c2a999f9311e52aa8f4cbb123d169ce3299978b4f3206c41e98011f461b7c37588731ed669e451e8744a3d32644a36937d1d7e341c4c688d70d5617142f68f1d1cce256c4b191e912da351ca4b899123a22e6ca5e8b29204a65f48628bff13162c4cd39903925b24b6ca2a92b918565584af890e12eca4bb44c686ab11ae17142f68f1d125e61f4310986b334237dc665962d0076372c18d8d1d1a5234fcaea8fcb2cea568469d8d251a224a1cc609101282a3e8c88b947a9d7f525c4b6946d131a1aac310986b334265b4b2393a1034e0694a4a537d92da258c4ad946d131a1aac4c8862130d6265c46b85c50bda3c74cb68993062e0abc8b68307103a4df4af78ebf09ee1b0c82c93b725ce1bac9ec87bb0fa265a275fc99128da525ccb6899312da2634355862130d6591ccd08ebf132d47a68f4860d30a93afe4c5824b27614df6a4b946d131a65b415799a121a147b627991eca2eb262c40d889122ea4df2d3cc81b0e9562b64089a56a92f525c221996ca92f2644a4b98ad34f23afcaf1898b20462634ba18edb2afe43ead3cd497315a264475f95e334f2598c1ad929cb15b264475f94972bc662b482289911d7e525caf189973176264475f94972bc662b44c595e92b825c9c290898d0b8a1aac49785ed11ae3c74c3e91591ecd578e4cc89432bc562b6a4b8991315a561c92986f912920c6c12498bb106200e41e1942504f223943b388112af61d7c9f85587b15a26444c694972ff65092c56c997317662b286dd0db20b23f2475c58ad931a1714355899707aa3a8404d9497125e3afc4c8831b049217b446b8e6721163c74907987d315a264435585c5125e61f4124831b132e0d3404d86210ece2044ac399751f464edca558fb133f23d0c30791132f163dcc80090f901fa03ec8ed954d0df64eac91a58adb4ea695cc56876f2d5604d4b3c8fa3281e540aa4bc9911326525cb65898b0d86509c409852324e6609498756cb84aa0c5cb659461324d525e4c983171d7e2644a4b941924a60abc894996f131649cccc595b52c0965bea4b899113263afca0c82af24a63e64d3a54979d7e2644a4b898b32de525c4cb899331765702cb7d96f094e1484cc555c19316264475f898d04921aac31085ed2b8244bcb24549793260c5c75f89910136525c1249445ae46591c1599924a92f265c1ea8991324e3afca4b898d288a4844ceb91f8a423264475f8997324e0f54a4b898d288a1c5c12489971322649c1a683d5292e263446b86ab0bda17144c986bf0d8a3afc310920f24223c749988811062e4cac29385250a321fbcb899009093e4c34989915932f6237c8c08f691326649c15786fb269a57aa7b4d76f0e963da47ba91030ec23d3c8c1532b9322649c1ea9497131a1aac2f68ebf2b0951162f686ab0c421a7a75fc9911d7e5114995944524114cae82289929db769e412a966306b23b6a822d1d5131551164b684473416111c75f8991288a25b4a12c6f90c425094929809b06360924998906534ae3ea4b3f88e522721d0aa22d96d12da111c4c983172d96026c75f82af2c8e494c894906ea84f65b418b86c304aa0abcb23830b2b6a64ac9878fda9d7f265c22389911d7e262c40d94271d7e4822a13c9932e4e262caf4892f0d2a1a2c2909427125e262c36184f7317622a44c68e6711721714a22987d1ecd509ea138998ae4f264c497898b0d8613dc40d998b2c725ccc987853f0a8a152ccfc9727311f417cc4752099322262c4b6844704924824ada851d0a424114b23932aa413662c98786ad32da0924310986b2c914cae159899912864cac904587d9dfe61f275fc09b132e25b4223899134ea4cd440e996d202e62ec15e88a91326263445f88b9125e59e435585c51e3a61f47b35253a4a647e2cc4c8110de21d3a7c1d13524e551ce29186c327113f5621481f11fa941d691c90751f923f74a39571392861df4b895635ac6a415a87dc81324e566564c686212ed966ae6658cb733554a4eadc95749cd73ffc7355705ae0a485a787c993064a410c78759abb1623e06a0a8f80a207171446b908b242e4834494892d1ffe440c13e52739316148ca15517593163de48ba84ed1fb13e6e4c586c126fa3e6c93653ed9a3a5322a8bd8e50886545a864c81b0a1e432431686ad13224fb44a184f70d8658449d494d70f06213c37887151f461f147b292729e631b147985833847e60caa6bc4a50b0e67eab02c313055e3fecb02995eb3530c4ccd456bb8df223944188f170e2e5aeccdb98410542555caa197972daa4e5ca6b9294a25b1c6cbf1578f932e2cfc88a91232f1d538e1338296b1171ab426f95ab297e406c34c9569311652d2ca0c3df1316012cca0823f0666264c78684df125e56aca7195b50a2e42f48ac912d0b7a17cc90e99372ad144b6a5a9055225965064c58313055e1ab411f954f0666)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x40ec9879a0aab73525cd0e89911e0640eccb6898b2dc256e4bb087670c4252fcbac98dd31fe1cec47488df1e313c0e81d946d12da4c3cd05da1d297e2644d05898b047e0c6ccca93d732da1b0c781932d32c2419281dd03b279a66544c88621343a525ca5f95e9203659c43619807132e65b418d80393112636c80a947730fe06cc0df951f2ba66b2c91291593529547e40d9a1d2a3e52fc4cb930f2e4e3fd4b5e96290ede16442c998012cf23e8a80ac62120361b0cc0399952ce2636c18d881b09ee65b406c80ff01ba037c80a89f933066b2cc16830922b216f4b57824d1f9253ba80ad30f0b06148cb148fa925d140ee4c599952e3a00e418d809b343a2644a8f899732da40ec21d89f9087e4dc40f0975f2cb6688c80a8f731f3a453c8f081bf036a4cf4a4a842723b64e1cb138fe51f4140ee4c599952e3a00e418d809b343a2644a8f899732da4dc481d9078a79b26449e6881b28da3c0c310930f12b66874a5f892f332a65b418d8039210a6654a368f0312da265c7bf996ca10b50acb5e868b2c5216f4c0081e128f64214b1f85970c9265a47af4f67a1c24bb27bfc31b26e2688c7bf53cdb32a25b4a36996d0636262c4cb803926e24d0c7bfd4952de568764c89a1d1efe5594310996d13260abc18b99f51e2e17d48ac96db1ffe530a7bfd99532da3dfc4cb5a1db43a026c4c58997332a65b44c8992b1efd6876cb68993343a265c1ef93cd1ece20f441d9373062e66544c890db2c5260ec99f8f2f264a4dec4c950dbb2da264cd0e98a313154c964c884f70d8618844cb881b3316455ca20923d271e4c947d08fb3276e436ad0ec991279a68747b3883d107658a49b28b9d332a5f7465b8839282230acc1d8b13212e5fe4d595a1dafba32dc31093cd292e3d9c41c999528222ca4d198c2b343a57f45ce983d35664da4cbe9400b43b65b4cca8f7f132d3c3e9b88f0ea79b264ccb682af28da4f347b38839132e091412595ea9ecf2644cb699951ece262cc958f7f132d5a3e9a4968f34393d9e7b3996d1326026cc514f67a92e65b47b38445236a264c4c8965d1242403c3c2878320366824b2794a71316525ccb699951ece11148da89910c425974490900f0f0a1e0c80d9a092c9e60244c982af062e265cb8e8f7b2e3a264c1578317132e0914c314f7bb362083cc3154a78c426024cca8039062e64acc1696711f52529c7bd565da92e65b47b38445236a32dc6158b9d297a2644c1e997d218a5fe4b2e9ab3b32a37dc6cb8d09297243846659497307a2e746a38dab2822372c5d899472f866accbb28cbf19a64ddcbed989720fa5e549f653779a8e34246888d1d26ed3c1e4c997db19be0974a614f67a92e65b44c982af062e26443108f03060e4f3440e824504963d9c783949732da510c4c98317055e264478193cd048a092c7b39995132e647c80787850f06406cd04964f30c53c1e4c586c309ee3c1c4b4900f12863cc486487850f0649f4987901b0cde19a4b5e9a09228e165ca584f07b2da264c1578f03279a092c4cb82452bd5618e01c899326e20784a6180792f464894108812b2275647e4c995eb132d3d9e4c98997124257aaca3d7cf328e4b02781c09b2b6a4c24cc586ad1e05510ea4b99a10d5665b44c982af132e2644310986b279a091412595eaad7b262c27b8fd8aa23053c09a9502ac8f5b844c55995a92e2634cb699952c8e54443108990ac8f2644cb699952c8e2634ae996e113156656a4b8991332a5af44c896472886263435588d70b8a17b478e892f132261f47b35443931a1aac310986b0bda58b4cb6883b107a0c6cb70823f13160c1427b86c32f062074a2156bd93265af44c85511888a17b435596e92a221fcc29291592e155af6a4b996d2d7a0abcb23898d2ba6262c11f9995325d5af64c8996d055e0c5cb23898d0d561884c3596bd323e618c4c55647a92e591c4c685ed2c5a23948b98f070e2a4df49b991b528da256c4b6996d24a6399cade89909ccf1c544c685ed2c5a3c1cb5a824d06361be4472937311ae399c2e286ab32da264c157916d2faa42dcada93930e8a1a848ba8f871f364834b8287591ffe5952b23c98d26fa4dcc46b86ab0b8a17b478e9647125e3d9cc3e8990ac8f525ccb6937d132e4e4c4c69373236a25b4a3689932c8e0d4ccd0824b2bd54df64c694970bda58b49be927911ca51b48b98f070e2a5fa4355996d22da4c244c857e993262644adec92f1062263446b86ab0b8a17b478e95bd30fa1354bf4975ca6fb525c4c685ed0d5626449be91b52d0620ecc328ebf1ff256aca984ff9931a1aaca4b85ed13224df4b4191b51076619475f892f0c4258b446b85c51e3a65b47fc96e91f823c9478286492956193c32687c931653fe64c686ab292e17b44c8937d2d0646d441d98651d7e265c7fc898d0d5617b4b4191b5107661944c5862130d66684b16803b062e01e48df94450c4254a48925445862e511412593b09ff3525c4c691b510765a0c355862130d6235c2e285ed1e3a58b4cb6831b125e188401d987f1ff23fbcbb694ab0dbe1f24d1f576d807642147929124b0cb58a4c324ebf9a122e6ca5e8b29204a65f4862949732da3afc61597f9131a1aac9be89910c4253844c594552d0617b48da883b30562c4c95c95612eda351cb168993062e61ac6d599a11bee00ec46b85c51e3a) (q (ReplayFast.packedGroup 6 0x350281cd03925b14b5e81c92d6a5ab4b5496b53019bea4c02965cdf525954b266fa92c8b32b37dc980528b9bee4b2ab2ccdf7259147c67e191f0b36720c4cd9543ba2be247ca1d56c5ad8a3e7a882d1052cb161f677b987ca06f289481b54299c8a50a2d4dc51935355796af289989e473bbc7914e759cea39ec94559898e266622a88d511131d63fe31098feb103189cc404ea1887e3a82a61d4c313253d367a6898c9e1b08fc78653e59dea4f92aa4c5172a9151d61569474a8bb51744cb524f834a493aa40d2b929013ef61e08fbca4ab069492a59759df665d2c83cef1320d56ee38d95baac3b51b4b0e52b9a05e4ae2a6bc6c30a1e535aa4bc06d227540762fa9918b43b092c9d855b9ab72687480e949713221884ad5957533e9525ea4b99952b72687480e86ad13221884c358fd332da08fccc04fd3932267e4ad595c30c421ab4418996d11ca1be4a5f91392f9252d47cf901b1fa62354add96e931c6258cd32925326e21d0c40e92e8a03b6874adc901d2c0a2644ae195652bcd581680e824d32da264c1579605325e6874abb898b3076264280ed01d0136262c78b94972b726874abb901d2c0a20c4b85999513260c5ccb6809f315a02d411f803913260abc18b88e5209e610418596f504f248a421f968ea03b407478b9940ad1f0a6cb474f17a92e6874cca8f172c0a08fcabb8993062e56e441896bb2d2666dcd5d96fd2aae5f72ca0d60513260c5c11f999500724074cc68991343a525ccb695b91316581402583330a3255dc3568831332a18844a499412aca5fc4ac29aab20363f748a6877b0dea4fe4d52926ca03b581411f9995007256e4cb68993055e0c5c8279832aaef65b4cca8993062e0abcb02896d28da55dc126901d23820cc4b46968f276a56d404f9a1d0d5a4ee414582950e2a1c6cbcb96b5041e608c8d094eaaaef5814cca9a1d2b7265b44c9896d28da0abc18b93b5016608fc8279576ac0b65b44c982af062e687435695b91062239437c96052efa5adc04d95b50162262cb97881b31421c54b5a993b0d3a22ac80d92ff09e647bc3a28f2126ba4834b828f630b8643f2c50d6052efa5adc04d898b343a02d4a4b95b9106246d4cca80390df22394cb68993055e0c5cc2097e331424f640aa9253245210ec21f82fb2d1e0a9413c577db32a525cadc803911ca6874356883132da3e6428c8717336e494c97f9841355e555c17e869d2efa5f769cb96b4ad6f5814d0e96b730762642b5bd4972b7220c4b0291b5173a5adc5d8898b16525f3c68494972b725f7465b996d13260abc1268c2b106258148da8b9d297a1c6cc1e997d332a5044be196ef2ff252e48708d1d1b2e0c5c85b8d470df2332c88f8dcb132255844a495c3338a5d9465f91391bee334c7d384f50f76516ccca971d1e1e65b2a2dcda928b653246888d312b1a6762b5bd5b911ca6874b5b98a125fe63ac4c856b79a12525cadc97dd196e65b4cca898b185620c4b0291b5173a52f4c1e997d28222ec459497cf2f865bbcbfc94b921c2264cb5b843f08766abc47297e30bea6b046fb81553082351c01c8ccb055e0c5c88f8dcb2ac25d9465f8cd31e0e0c248e5832f26924a3a783cd972e3a264c15783171a1209147838d1128b6618c6d45605ab721be4472996d13260abc18b9a1d10626654a36895b24a6581404d95b50162262cc50881b049a229c3a291752e0a48342e18fff1ec65e5c3af90fcac0b56e4cb6946d24a625b415783172c3a5814b5b898ab3035b84cc0898aa32b4654bf258adadce4684462820f2df9413e472904ead1f5a3c4c95ac18c5a6b02d0ed5b91322570cd0e98ad2bd244e44c8862109ee56e4361935f0cd219bca4b97452bd2570ccb694f129b645ecb14901b28e2494c7b78fdb063608fc182896d20ce3c9ac56da1d2b722644ae1996d1316026cc569a1d292e56e44c8883135965e0c9499868af07262cb70996cb5976874a4b95b91fa651b44b694972b7266544c5883111ca5f2446b996d0072610437c809b24a61d0c40e987925d1660618d95b92b8665b4cc0844513f20c24d65881d2f061bd476759818d86494ccc0932d0dea58a2c56c24d0df20c6c89c98ad2cfd3f4e41888e52f922354a6d94f11322252431097e3203661dc27a868d1fa648149d48f61353e46ead0ed5b9343a4d844c8862109ee1b0c9af95c30e2a191cc53536193221884d0e84f72b721b0c9af89491e8a4d84a4b974513260c5c418917b29b6622c04d95b526121abc322864327c6203ca2091f326ba3e8c7bc8f770dde49a47ff96fd242d622ecca94771325536e41888d111ba5f227b7c991013656d498486af1edd45eeba2883111ca206cbe488d522f56876cca89931316026ca3b56b7ab721be4472996d24a65adc3a14ea592d23a92adcd5b9343a65b44c8862129b61114c4554db932256e4c959a1d2b7251f4cca803906362644356862130d6265ccb6898b2e3a4dc40f0906320ca4ba4a4a98f500da536aadcc9912b72682c4098f0301360bfc98792729e072644adc8f03332a682c291933f0d8613dc81d8813343a57a4a4b98db31be47aad05c9912b7268743108f033596682cc0485f3357d682e4c895b9343a3c0cd659a0b0be66afad05d49732da682c4fc903b047e0c6c18489912b726874af48f0335964564cca803922f20a2cb278278b417) (ReplayFast.packedGroup 6 0x45328fec99923fa480ab74d5d51f96365cb74526990ae49a2a6ad4d513315326c418ef729915ba66ce96e934ca3d8c88f93011b56437a80ac99912d24d04d129a69203568b64cc891f345962264c6898f28222c445ce902f17624b04be18c2b3519601e4cc893f1066247c3b590e4ace3266431b9a252a354c265f58b2917624c244c751fd949647f2aebc2ad2bad4f36c4b907d2f29470e90f91c2a15b26443c190ad21453c86594898b295a3c82935d77f32a9603ec07898aa5f7610c97d4f6dab463db4caa54238c4219ac2e69422a36f265c8db89910c4249aa9d2c513274a2642d42c83d35094fd645293f4ad0f406cb435961a7c23494aea8fcb338b568cc0992fd332a42fcb2c92c51b2e6712caad31d32a96166c2c8fd29e3356acbf657599a3a4bbab4cd7eb132165ce4c586c30a1e65ccb4c9156b03f607c4c557ad8bea6402c57c99710622394c5752b1b02e462295ec99711224af2766cbeb13465c0c76692b0b49702948c257059652262c5f58b1113125c14d2597ad2d413d86a4d8f609eb72fac5cd8bff206626444c68f5b2c79682e2dd9a0ab1d718ccc7557618a1e679ad5fc50f2f05637e9b890cea07725b4d4d533f903a0ccc9e8530f96222c9cd239a42a0ff41fc8d54f03a70e3e728e1d897238656b2d05c5e9320d5eee32087852405494e189904b06116b365889acca15f26444a190a3215e494ac6bd8d713216b369b0958b17d62c445cd902f17e62634d259acd1dfe59aa984d3091dfe650cc308b9b16222624d3197bab59b2fac5888b9b205e2fcc4c6898926c26b34d2557218a1e5c82c07c587301d5c863619720a88325a431f85f30d315eb6bd692c2b0c70cbcc3153e3a59a2fac9678b9b205e3c7c5f9898d35966364b35958b29014c265cd8b1125822fac8178bf3181226345949677295a59ecb3597b31cb249b4c30567796224b045f5902f17e63024b3b588b8e565522bd6da172f59629e8259832a6831b0cbe35337a9124cdc31b86c3268255b29b0cbeb173640bc5f9898d2902409cd4f51bb847e5c74aad5a9fad42526c5f59a4b2d423d86ca1966aae6359ecb9853a98c6e1b0c34b90378bea40da902c29f252700dcd415677af8259dabc1c6b30bda56127b7cbeb165240945f98c0913162c447b796a12f4e3eccb5290d720656b2e5f59acaab2f2fac8128bf3204e5204d2596a12b2e5c0ad65d84b1e0d3dbe8128bf31622262460496a12f4e685cbdd517ba68e3e72956c333306553ae68894eab3275754cc954ebb10e53aab3bcb2913162c444c498612cee4ab2bf2d2cf25ad4886af686b3244145d627a91f0b0c70c3c1865519adc6546298bcbeb16222624bbf92b31e023ec4afa9316a5672facbbf921f312e5a8cb52958b2565691e5889a471311506e5f58b1125825f04a0d8988a693332cbfc96b92eca610cb509a17293d3c1e985969cb5834a1c68859dfaa8a36fab3bd67733bd3c8686b94baa7fb2c449608bff17d65f044c88ccb131262c4d0b93fd30225dfca0dd41b1df63c82c75c635227168764cc9a1d2fa95866b0c968ca09f365c8274f2b9b863caacecd16b2f31535641994d4a9932faca9594832f82650cb6b4f0f9b3e5ba2be6d7cd2b45551e94397db2dae41f47809546a8b7435cb3b94fcb38b370c88f9a48af9b4a1cbe65a65abe6699287eccb725653d8ea9d92fd223e36aa857ceff1dee26444a190a309de4fcc51a90aeaf7746248194ffb84923feac27d5a3309e5634bdd931aa2b725a48ad5705b4965a8496190d72d495c46d0b97109e432facb6b99df2975557e4cc89432abd47be6e18d9d1b5e3caaaafc76b23f9437e6d790bf1b8a437a83ac4f720e93caea9d8f2aa5b3438496c5a67b152699aa17c839285d4bee97697db2b664be46889301310e4bea96ccccb1a3a4b62cabc9990efa259c4219956a5b332fcbb28cd325de4b64ad98d1125f25f6c980989720fa42fca7e955ea5f742fcaea92faa5ff4b2485f56fd97862f14acb941d032e5bf2c9dd6dd1e2f372c78b58a1a4c24f22b5bc84730b95df67ee98d4a9d73494c5591ddadba370c96292ed2b4656cc6ce95f31b5e4772bc4d7892041465e8cb902ea773372c962523b8ef648eab46d1a5315949b6be09a8734855866bca94fd2c316a966cb940aad175d6cb4558ada51662b28a6cd972aed6aae3b389a5235624dcc5b57dd9a3a5d949f095d51f963444bee52dfadae3c4cbce55b1ab624b7ad33d5b134cd5f766cb95779a3a36ac6928fd32baa5b7497e9a492aed5b4e97e96d2adfb0b5c16e89a2b5774c6c8105a499b56265c6e18dc51b7636f4a098daf07326922adcd5b913294e463629390ad273f7434f56bb87be5302ca0cd1d25b169969809a64a83f1be4a0f568f8c22540a8cbd19733e548a6b2c90bea09f3444bce5577b32a55dac56d65920695e769778d252b663f4cbce5839b0725554af35195a04a465c8ca579da5f25754bce53c9a5d64f84ad993c89e2f66546e19577aaee40d297dd6dd25f555de9629658aabf557c96459819b3a6602b02ccb72971494e8418fa2a5b34bbc69295b325b24be4aea93012dba699685f92fb9b86437e96292c8a5774aec69e90dea04334ec810573d97725cf2990d3211b8157ceaf992faadd357cc6da553baa764beacc0d53b1b693f4e6958d40a5df34a497752d99a52))) (q (ReplayFast.packedGroup 6 0x6912ae6cb292bae265c58892cd17d64b3c8cb93952ff2680cb0290e117fe2fcc60484270852351c68e8dab28225d4eb8297532eca676696199d927915b064ca899313224854a5f88d7131251f4ad585ed0d66575c4cb97830a2e56d4a5a91592c6e5644c0085bb21de110c124898f2ad2192c32a98bb0cae3c74907905f0a6214bcc5990292d822074cbc5215931a26444c995d71312347490a8995297e56aca3e901b1a8e59ccc4695cd088a110c21f8dcb131e50445d88cb71b2e264c8e78d0716224b345ce902f32fa2fac78f8c2b2ff2680c5f992c1351a57c487092eb2b6626544c88dab132e32fc93093e12baa6714b6e8d2525fa3444c569ac533f6370aae6d5d71326264490a8995311a26344c4947d2ce6351c58892cd173a40bccbe8beb1e3e30acbfc9a0317e6473c6838997131e4dc4a0898bb31be5c746e58d9717624b04d4695f121c25d4c4e780a523ca525499e972321a20c44214842717fe538cd3259fb985626545ce8b11131236ec6de916b282622841ca97992c7a2ca428786c322a25a6425399faa9c70f7c02594e32b99699668e92eb1b56265c66597652fba4f24d329286aea73474975899731be365cc5d8dcb2ce6351c6d591ad06660cdc1978ccb2eca5f749e492871b7636f48b5839517fe3b32a71c22129c555de68e8993239e341c588902f259a65f45f59a031e3e5fe4a5c90e125d656cc4ca8dab197e49849e495771b7636f4a958d1111426b144ca8b111312504cba9918929ae6a42c46c76b1072247c4b49520a42b26444c995d71312137c31086ad2b564854222988ca42b26244c989912b7e51f46a386ad1856137c8e78b11259a2e74817997d25ae263468395d7132e263c9b894113176637c6e58995125e67e465b902d17624b04be196ef2ff252e48708d97242a265caeb898d1b2e2c449668b9d205e65f496b902d28224b04be196ef2ff252e487089953176372c1998ccb2ac24f3290ad1ad014a56d48f294952e460c74ab08f1b279a417c665921522cd62364ca94bf125e406cc46982aab7f56ac35686212b7e3bb4777901cac03264c82f892f2c02670c92e53cd9a3a49849768dab29be4f349e452518f8e20344029250abc3258c9c85623a96a588abfbd8bb2e3a637ccd097f6abaf26644b48999132a575c4c9891f0ed657844c85191b3523e82aebc99117fe575c6e59191132a2664cd0898d173a479c6658b11259a2fac967898f1762465c78f8bf325825044d659a6b196e5ae4bf292db2c0a18dc8ae8d0921c2682441c91fb1b2e21646de9015324e351cc258dab20ee4b644c4967730c2535cbd95015a32226544cc863722ba3424c938d4717622c44960898f28222fac966919717e620e46d58989312e610c615901532826a347908f12b4d726542f985f534d626428f3cb11259a46445f592cf131e2ec48cb8f1f2fca2fcc4ca89992bae66845ce92c1131a5044d6592db23ce20e46e583131b5626248e9823f066626445ff89430c6e6494c939a2522ba69a4798965123f655ac6a38d09203664c448e8c2b1f1255ccd049a8d165232dc46888592be2506c65f902b334e365c6de90e12e3e4bea8f3d5d7132a26244c8898b0a1e266441c8637344a1b0c27b9a691e62455c8fd99ad2036162448d94b13411575eaeb9191131e2c449668bb1232e2fac9678c2b34063c7cbfc960523ce2ca47de8ccb132a265c4cc899117fe6494c93876b248e351c68490e13112575c6659191131e3ef48f38b2918562ffc4cc89951322649492399271a8e092418987872e461dac6848441087a1e0cd129379131259c4c988637281a3e2cc7e95691a3a52d42dd864b182e2c449668bb1232e2fac9679a031e3e5fe4b0290e117e63024b5097652eb22c44966919117d64b3c5d891971e3e5fe45f98c092d425d947e4899707aa26544c488d7076e3acca8180d7328a2cf4d6792c334864f84b6b97cd2dd162264c68b9d34e26224a0891432eca506c9e09759250e3444c2c96e92b46347469251e79312143c4ca8999132218dcc929a250d861e0c80d86969f03332c7c04fbd931626242878995131626644c889430c6e6494d12998b0d86667c3c18f3d0d2d575e4cc95d70c6e2642aebc249132a2664aeb8fbd1321575e4c695d71312143c88455d793160ccc4c89925344a1e0ca06956a9f7b26544cc8249131e20e48fd891f22be3ef44cb83d32bae0c4c4a19927344a69a4b2891e72a2226544cc8839132a40544c4551193164ab4c888f0d281a5444a72982ca32365b44ca53dba7b626227c0cf8121f93c566dd8dbd282622841cb98b51e295df65f5898f16224b345d8919717e62c9cd23987ea2df52fc8b754c1931e0f7ca60977d23215856b0a9258a5b3581496c5727931a1aecb9355d7841e575aa57d4af254e5f6a8cad195131d4abe5948beb1622506c81592aeb05b26344c791432d7b69c47d05a679996699ab93c5f12b894e4640c9390a2b7456c4cc5a959f96437aae9c5cd129222444728831286141de4c78bb120ed69165ff899116222624d37952b3489547eac695a2a9bf32fc66997db2fba2652a20c96912425104a6f50dfb0264bf486f98adb32a4b14c5698e5245161fed46941126c1437ed528dc4a0ef504483b57ad92da660c2f997acb4cb45ac7665961a4c25d646889960a29b6164bac95d51f96) (q (ReplayFast.packedGroup 6 0x367c6d78dc531225a32ba3c34d2cc53c6e4c989890ffe1d9c28c8f1b2e8d44c639089930ffe579c2699130a42b26544c78989132248544c996c1297e2ec4615895b12d2575c222947d2bc2473c68e86b31a0e265c58892cd232e691426f862133f224bc2e2987d0c9232dcc0886692792520c9288f28a79358b4c5d8dcb31be2c44966997d25ae40b46a395d71b56265c9b88d9729c6332c97290e12792610cb5c90c52ff1691658892cd1312264490a89932d8252fc5d8919732fa3f3c5948c2b12b625a4aeb844528fa351caf091cf1a3a341c6d5899717d63c7cd0197f9348a0af4c6f8b9b25824f346e5834d20460f54b558ccb2c0a3a846cb9a1921c20efc97595b3359a5d949f095d52dba4bf45ff9a9f250e344469295a32f3269246ce8ee71dd25a346d799dea79b26244c892152d822ec458889972bae6914c6f8b9b25820aec15e8c2b259a465ccbe8beb1e3e5fe4d0186b31a0e4f344c994bf11ae256c4b495d7088a2624a3e8d472bc256ac8e78d1d0bda1acc68389972dc618cc3499591227245bcc7b8fa5092a552493b8b29267a4a448659acd1ea657c487092eb251257bc79693a730221cfc65b8ccb29bd4a264c991cf1a0e36ac9448d9722be5d1c4028cb71e5262829e6d76116526b34af890e11312264490a89932d822ec45888b9b258230ac359976116526b344ad89692bae1114a3e8d472bc2473c68e85ed1a0e36ac6cb93cd066608fcabb8805217a32dc9de92610d7e3ca49e45577973626244c9947d1a8e32dcabb53cd9326473c6838ccb196e4f32b16c6211326137c359892f0b8a1924cfc88d72b5617b4b1695c5289245647cf93b720be43bc36f91670c9614d4c1254e3866608fc8dd94e32e453f3e359850f1f9e5644cf35a9f97362c444c48bff353e3d6ca0d8937167e2cf42d39598b53f2ffc5cd8b111eb6506c59f958b1e5a59aad22cc2b16224b344c48991242a264cb6094bf1762465ccbe8beb1e3e5fe4d018bf311ae256c4b495d7088a51f46a395e1239e34742f686b31a0e265cd22834d049222cc45e88b93176408c1ea90d12e462e6c66596051d42109c18e8319258243845ff92eb18126a7cbb293e12baa3f2ca91844513121acc349917f2b22125493b929121963d4cb2186df0dd649c47b58895113664faa91d7611652548c9438d111a4a365cbcc5a4598562c449668989132248544c996c11762465ccbe8beb1e3e5fe4d0189692bae1114a3e8d47239e1acc68389971b9669144fe835306aa47946cb91ad0666332cb0290e11e2a341c6158b11259a26244c89215132656acb608bb1232e65f45f58f1f2ff2680ca3e95d7088a265cd22835506a647948d683332c0a43846658d971b962fcc4b48d47239e18cc8b78bff181232dc9e6930928225c1278ad76116523c545948b11259a465ccbe8beb1e3e5fe4d0191ad2c0a438419b8bf31a8e3474aeb8dab132e5fdcb399411034e3fd45ff841918125d4a78acb9b25826b3465b93ccaf33568c6d589972dba4bf4d248d9d2d1a36bc9908dbf263e45ac98d97991e29548e5ff8b9b1622548ad22d5d7132e5b04222896921a22ffc6e58b11259a2fac9678c2b1312264ca3e8d47239e347490a86b31322341c5d89197272a2fccd0197f9181269144e780a5014e6994b7181a52fa25d84a4a938716525c8cb7a9a871b2e6762d43cb9b261257c487092eb29c6332cbee928728366a1c7ad5a659b966914ada8989132651f405295d7132e5b04222896921a22ffc5f58b11259a2ec48cb8bf3181230ac96793952ff2680c4ad8d47132257848e78d1d242a17b43598d071b563fd46cb841d34ca575c5ff8beb16224b345d8919717e6302496793952ff2680caf78dcb132652fc90a88d72d82256c4b48445131251f46a389912bc256ac8e785ed0d66341c3199591227245bcadd84952a922ca4acd9215131226444c995ab0c6652fcac884952b7645bc5f58b11259a4b3c8cb9a0317e65b044b495d7088a51f46a391cf1a3a1acc6838dab132e4dc4a0894952e0a50b4af884db21c2520cbb293c8ab372e6c9848f2324ee432caf8905f21c2566c11f929b0e7e1d0439e8731141a4e9c46496430f2249a2d32d761277a2ca435f99d917364c24c7b95f121c2566c11f972334ca262479494830b364a5ad32d3c9196e4982ceccb29014a273caeb899717fe2fac58892cd232e2fcc60492cf272a5fe4d018d4726e250448f294952e0a5c8caf8831121c2538caeb899717fe109c2148d1d1b562c44bb299d934c9566e68e92eb1b56332cacd5a45abae265cb60844512d243445ff8beb16224b345d8919717e6302461592cf272a5fe4d018427085226244c9947d1a8e473c68e92150d66264468391ad0666332cb0290e125d66914b7181a5034e5d84a4a8b292e460c64d468d972b996a365cd93092fba548c9435a459a3a264c8e78d071856575c4cb96c1088a25a48688b11259a2fac9678bb1232e4e54bfc9a03131251f48d683332c0a43849758ccb17fe2fcc604895b1a8e2644af092150d6636ac7fa8d97083a691468395d716224b345f592cf1762465c9ca97f9340658148708ccb17fe2fcc6048993242a5b044b48445131251f46a389912b56473c319916f2b9a4c2465b93ccb48b5d8459495cd17364c24acd5523a836548c7ad559baeca5f749e492872b36) (ReplayFast.packedGroup 6 0x32dccd395d52b464ff4b6e96d2a2eb0ffc1f78637311a45d4a54593185fa575c2218991132a11144c49ac92c6e575c22187171322265441c898f07fe0fbc2229215132e26244c6937110221df418982f32e3a64c4c468f310c6e54848bd87f72ae6502448d92e0ac6f58dc4ca4ebba92a5f52b1bd63712da3aec90a9a1d132d58de4c892152bae2624b1b918f131248544c78ebb132e5c7484493b0ac6f26348c5901735913d5e90a95d713122634b9385ed2c5e44247ab8513202e58da844c62133ea559480d8fab2bd5463e90a95d7055e265caeb8ebb242a107c7fa9a1d12da262428c898f2dc644244c6918f2a9e5c74be8518f931248544cb8ebb343a51f428c896d2bae107c7fa96e3132255cc8848b9d131a263c0d2831331765c748bd95eb330652a468e8b29035630548c74ebb931e575c4c48ebb21122654c9cc4430bda1114b4191b5107660aca5a862b2d6a64e489c99d72a913aee4c895d70886265c4c6898f2bae4dc490a8995083e42243108989055e0c4cb8e8ebb2a9e08fcc88947d22f667d275dcc2b16224b344c78bb1232e65f44c69411173a4b04be196ef2ff2575c22290891d76265c90a971d2ac257c45ff8d1d0626372c9b88995083e2624c958b29055e36ac6659a6727226af4684917b2eca351cbac99c51a224a1cc60958b21ae516c9f095d51f964b129c8cc2b16224b344c78bb1232e65f44c69411173a4b04be196ef2ff2575c22290891d7657c4d338ccb1b962624c958b29272218843568dab33ea63fc34c869f1a8e145c289915922f2235446899a7196e32fc66994af0c421ab4a5f84df354152be68494af32c16716bac899530b23494aea8fcb338a34c4699958d0fbe620c6cb979cb57b17d4d5e52c5afea4be4cca90bf2cb24b146e18d972db94226844898d132a575c222898908866b244c85089932e48544c7971d1322575c189843f08760abc9b8841f132a11144c490892a9e0ccc11f8f0d2fa24794c888f9d3262645ccb5947d22f601c48a597c51d2e0714b598fa12dbe00dcd41816301a65bea844cbeb131e2c449668bb1232e2fcc4cb92152e3a2ffc60495d718562624222899508862644d648b9d20ee5e9c96092cf1e3e5fe4d018d1d1b960c4c157941126e2107c6d58ccb2c0a42241fd933d1b2e3e9c038987534ce62a4b468d09268e492cbb28211352e17cc2fa96e722f64d5ccda8d4725bd6a5ebac95d7083e0fecbe28ed7132e365c9b995e11856110c6e5843f087626542228dab352e45e446a88d1196e32fc66995471a223494c2c92f522d632dcbe28ed71856262417e85192296561474b81c50d525c547d096a302c2669caa198ab1d920a9c86f8ecd2f1145ae6a399612f3a45acb87508996224b345f592cf131e2ec48cb8f1f2bae30acbfc9a032c0a332c5f98997242a5c745ff8c09132234742218dcb06260abca089371083e26542228dab13122e7483b97a734ce62a4b468d092eca5d6484496e3034e5f44a4a820f2c6252a473f9339035a06c40d5956d182a5b9cb6b9569250e1b0c35f8d1116523494c2c918f1a8e57547e590df338a6554a2d90fca1132fac4c78b11259a2ec48cb8bf3132e4854b8e8bff1812575c6158b9d20ee5e9c9678f1f2ff236ac222941108863474d01960534ce332cc54968d1a125d944c88dcb06260abc9b8841f132a42248e685f30bea5b9c8bd8d47318e3e9cc3a934726ae365c10899b525bd4736aeb9215083e0abc84489972fde2c449668beb259e263c5d891971e3e30acbfc9a032c0a2fccb8e8bff181241dcbd39a671b561114a0884431a3a332cc54968d1a125d94bac89912bc2372c21f843b26e226548e695ef16224b345f592cf131e2ec48cb8f1f2bae30acbfc9a032c0a2fcc4cb92152e3a2ffc60490772f4e699c6d584452822110c68e8ccb31525a3468497652eb22644af08dcb06260abc9b8841f132a262428c98152b0a237c35486b9334e4f84b608cb7197e334caa38d111a4a62ac7e590df20424c6c9fe8b2909ee6794b0051cd9a8e473490a9759132e2ffc4c895d71856110c6e582af132a11146d5898910766a547d38eeb292a3e74bf5934d16520da4a0d8dbb250e413ad4ac989132a20ec41e94b52b0a1ae435495e11856372cb00913916525f8ca0d88df250e669c68893e11a4a5754ad19a94a39b45e446a88d1196e32fc66995471a226584c2c99a72e1e57548e695831f96437cb6b926ab5935e0cd6491b4a31f2fac4c78b11259a2ec48cb8bf317fe302461590772f4e4b3c78f97f91a125d9466596d7250e3444c2c8d2534065814d339759132257846e59411132a36ac4c48519302a561446f86b9334e62ac7e590df20424c6c65b93fca5bf5a94bfa92deb18f263cb8e8313292a3e74107934d2c6239fc1b88377318d4d5e4c7971d06260abc9b8841f22b244e47cf94571f5647947ce8071322e65ac9a397c504225dcc9ab918f04c6039c929517b8bea17cc4c485192d8245647cf96db1f563ffc8bd56c19f4e13d43bf86351f3a47c4a54568d99962ffc4c88c2b1b9626544c494bf239e56aca3e92eb1a8e5804594941b250e56c49f095d51f9667146928d13196e4ff2b00d01b10361b0c27b850f2fda464c77684a7252a15042c1562dadba6242a59c98d0bda264ccfc94b32c5a125c3b49600ac33370cb0c58919b56)))) (q (q (ReplayFast.packedGroup 6 0x6b2c2218997131258dc4c5898f31762634d40c6c30a1e1acc2f69a810d4167b64c78993132e6b2caeb98bb131a58dc4c589890d86143c35985ed0d4218cc31a916f13295f7697c939fa7c265cecca95d5206a4676b6e919fa19a5962a8fcd251fa65754b6e8f63332a40d4b2c90cd2772620ca8f940aa03f407ca5d8cc1233d4ea69d48998aba30c8c0f195d0a32f4b348cb898e9ffb263cd198ffcac97592c6cf919ca597371496553b99b8a4ee28d2cdc523494a2e6e1928aa19b370c9dc52ef9b3e36ba991cd9d26455c7e660971eaf7f372cbdf59959b966652980cdcb26014b1e6e592c6b18b6314977573bae764bba870d0e125dd4baec6292eaaf375cec97552edb18a4bb2b77d73b25d94ae695c96eeaf875f0cb775741ae825e6ac3fd7411a255f6ebed8d12af4357b434c574fae9e2622a0dd41b2f41563e1aa958ea78b4f14c3f5105ab224412a11c94928455eeebdd8998ad775aec4c75a43b486263aa14ce4728515c86b90898a9d430f7475053c5a32a4f12d65dacb13122654b1b8f319316143ccc584a71e621b0c4b4863709ee206c41c9341221617cc8669973273e44e49cc5acbac6e26244c5992b131258dc4c5948d359630acbbe5acbac6e6b2c58892cd164e26244c5948d232a65f45d892c3278a5bbcbee99ed34cd5f76bee9a9b2c6e262c4ca8beb1a8e2c449668b27131252348ca997d17624b0c9e296ef131e372c6658997261e575cd4d89951a8e2c449669637164e26244c5948d232a65f45d892c3278a5bbc4c78dcb19961114d648c2b131a2e74a6b97f9282262a4b1e92872b625d64c568d09297e42e2c56c9892c6e262cb9094831b563444c2c95d51f964be4c568dc31b2e5b72987d8932dc667b46158bff31525d8498786b3131a2e74a0898c3250e56c48a68beb199643f4afa8cb725654536689914cafbb58dcd6589891316523468390e12fba30acbbe5acb96224b345938989131652348ca997d17624b0c9e296ef131e4b5cab794d72e426b2abeec9892bae58dc4c59a9b13262654a5f90b9239e341c6a38b11259a2c9ca46919532fa2ec496193c52dde263c6e58ccb18563f3cbfc898d173a5d94a08963d25da4a1cbee50b9888a5806ad59600aadf4b6cb0253e3aff2680cb025acbb59652b4a0897b327c56a6e38b96371316205c4c485112bae265c4b69a9b0d8655bc4c9841f217258dc4c4898b0a2225b4bc1898f131a55bc4c995d7083e0c4c4cb9371132a6a6c38b998b330a44d425382ff2fda5b9c8d450b99fea5b8cbb084f721725eb28d4d42922f55fb64b685112b0a660c2a38633320155be4c586c312da205c288956f0eea1dc480d97ed2b0a3bb425391a9252958deb1b8990aae70cccc235637ac6e55ccaeb9215202e26244b4932935922652994d3292ae626344ca96371312263c35689690c4e250caeb9931242a5f541258245049a0abc4cb88392a0a1e143c1901b32325f1cd0a9ab91f524a8c8d68ebb326e5f440729a4aa65358dcab995d7326248544cb8995131e5f5412582452fa2107c4a1824d06260abc80b89690c6e6234cd0898d26e23a1475d91e51f4e01c4d259347235a5f1484680e501aa3ffc108826504ba4ca499c922720365bacd0a927eaae758dc4ca8839131e1c5c4b395d7132e26248c58519241618dc4c695730efa549c798881131761fdc9cc99caaa4f246c4998918b263263cc9896372bae110c4ca99a1131a08fc19992150626265caa7840107fe0fbc22289912e3a4dc44a1988d23ca3e74c88956b00e21c5c408917b2a4e1cecbf15931932a64c4aeb8445131258dc22194e116224b344c78bb1232e65f49ca8c2b2ff258144c895bf1a12438479886ad08024e9490a83131286189c6658dcb07fe0fbc6d5883912426204c9c8f572a0a351c5ce94112e3a1e0c96097c320365584d0498ff30565f1cbb288d511a2669c65b8fa90b7a4f94b578cbf2e7260443258cd31a3a1924bed93e11f863444aea94a91a4a365c7ce91dd30ea620ac98cbff132258dcaeb8443132a20e458892cd17d64b3c4c78ccb1b9610041ff8445242a36ac4cb89891762465c78f8bf3181264c46a3831318566b2431b9a032ff226345ce960526e2504483b97a734ce3474c468f311a125d94bac8f09049a52549cc8fa730ea4d1c6cb8fff0422099412e82632b664ca499c8cdf196e4a3cb00901b197e59345949a0919a61afc9fe88d52fb6669c98d8d1127c24c7ccaa99929e132c449668beb259e263c5d891971e3e575cc988c2b2ff22ffc5f98c09131258dc2218991132a1114d64898d173a41dcbd38997242a0ff4c468d092eca3474d01960534ce504431b83131a8e0ffc1f78f091f56083cb1894a91f863fa42f985f5203652d485195529fd3575cb1b83ff07de26444ca8443311a39fc6848f3113121114d648b9d0c6e30ac5ff8dcb1b566824ab4934111aa23447f48cb70d7e5a94bfa8cbf334e365c95794ea9e132c449668beb259e263c5d891971e3e575cc988c2b2ff2680cb028bff17e630244c49637088626444ca8445359226345ce90772f4e699c90a8ccb132e10049b8988d1a125d94bac8f311a3a5c74a0886370626351c6e583ff1b5647947ce8f0930ea692c9a380e501aa365c07380e904222cf4ad98b29267258f487a92872dce59346889a090d7e616469288d511a2) (q (ReplayFast.packedGroup 6 0x4c6c98f9322b09b3bdcc265719932a5c644c79825132226244b68621348e20c4ab295c32bce5c2c4c6996d0a3208fc18999f52fe217d480d99d72d8a3ffcbcb82a111ca6622a11c9892aca691cae195e712da262ccc294232d0e45443bd9580ae33263cd238831304a25b44c486ad1f32239438b88110df2673ccdb99d7355e671caab89910c425c64ae992a126fe21844329176b2db60944c4947d13256096c12996d13296096d2389891322609428988e52eee5cfc4c49825348e52cc4c8992b131656d415798e5235a2074bea995f3032263cd0e93c2aeef26342f69451227245cc4ca573f93122644c95898b348e52ccc1295b53146239428989951b2e570c93c9139196e2e74bf18bff2e7d60964c48991304a5ddc4c48991304a41bc8165777931a5e0cbbb98e512b655cc4ca506f92d263944ad89952ae7691ca598989132264ac4c59573131e675cbea906f101a1b1435f90d5343a5cb2816ccb716224b344c88989304a2ec48cb997d25ae30ac816898f28225e0c5ce99472f865fe4a5c86ad2b0a5b9c2fa8fdd32562ca44c59a4712924744a598d47132a365c88f883128822ffcbd296a12fa65cfc8e995671a12630411f82af0626553cce09910b18336a4914936b318246dc9585567b57a2622b9fcc2b131e50445888bb1232e4b34cbe8991328e5f0cbfc91d12f4a5a84be99a4713121ab4a20911f25ae40b4a5c992b1652262c6a38ccb357a505c684973f2e76559cad998592baa54eccca90bf2cb24334cc08d1d1a4a568c6988d3328b61f7cc60984eb04f0a7c01b9826a88318b4c0c94410bea1a62b61d2612ef951063169440a96726244c894b32d862652a59d4b313294ba672580a525d15b0e4c489913256262c4c796c313263b1c28b86ad0bea56144ad8eed1dde62f44c499f9348e20c43628fdd0bea18847768eef3056137c47286f92b766b3cd5498c92e5a49bc8919028ad8726444c789891d8e145c35685f52b0a256c7768eef317a675c36286bf132656acd2388e50df21c6cadd96c30e864b9c4068995348e25244c499f9125e536c86a9a8e9d8f26447638994b59f5c7402583df326a508483194e29d8f26244c995ab348e570c89c8ec6aee326242489770aefb365c7b394c49d8f570cbeed4f11f3d407e7e59a66a8cf519c87e530f99965e6c65b9416a907332cbdc95d6b37b2ffc9d94ff79b5264eaae4c3132b915316ad994c4a5ff56ccaea92fea6473c3c4ca8d97223e3d8c99155c9847e57227a3cf4727a1467696898c5245256cc68492f9239e4672963cfcb2b46699a991d0cd26464b1ad40d36b2ed1431e4ca892f218d5b664ca88312db1559e5889ac12ace5edab00d5a3217e467ecc0919eaddf473cb7754c5a7c25754c9d52ffadba54ec97f509d93121ffc28a909d2b2962e6c5c8efd309d6b066659ac0a5ff4c0486692feb173341c4c995a33172613e665984eb27726546cb911f327558dead1939fa6d65da46925973ad72505c96898c532e656cc68492f9239e4e7acb9d7b72e766164cb955d7996e5d02d23da4713213c5e7e58f16a4534b44bdb973b30b248a2c2dcd4730b6604acf6ccb72ed15efe68497b6ad6317b4b5854cda99a3e82963d2c71b7e5efc85f5a47b48e67b4aeb89972c6e262c4c486c3298a2634c5d898eb48f67b4b1b89891e622652cf6c98f33da691c4cb95d7069a5804b1b898b13124bccb31898d3502264ac1ccdbf23495cee68e973ab48f265cd2396012c6e262c4c49a8133da691c4c489972bae58dcb00954f3072611c198898b32562634ae8850f103a58e4af58ff7332e1634cde8c2b16224b34a468b27232a65f45f59a031e3e5fe45ce99a52be2265436193a329062ffc68e8d4723a636ac4c78bb135965044987971f203e365c97592d12fb960e64c5998512da143cc4995eb2dc63e94cf399830a8e14f42f99839320157de4b6918ab2e756cccb9593ba5f264eabeed5b32fb965ce97c9972b48f26544c4963733da264cd2389632bed3c5e97e8f16b54b5c7cc2193e12baa3f2cbdc97b71a4a568cd5255f79316143c27b86c3335a56acb9995f73316162449b87370e8252c4c7397c8b54b604c97e9995354a40d2d23c9892c6e262cd239abf1319691eb1b8bb1348e2c444c4898b291a2c9c8ca92cd32fa263ca0897c313263b1c8e78d4733da341c8e992d71b5630acc1d850f2ff25df4bc192db2be22e74d65971f30863d9c68e93e12baa3f2cd3395a31a4a5edc65b936aabef262c27b95f70e7a4722763c989132658dc763898aac03580422195d6b37b66f4d6794fd053e5502914d5b32baa48a2b00cc2b16224b344c4963713165234593919532fa575c222983b17d63c7cbfc9a030a1e5e0c5ce99a52be258046848d1d33da474c4c69acb2e3e610c870898f132e4dc4d4d82af062613dc20f89950d8636ac40d980f3316455cc6a87410e6e1634bf196e729824a4cb7382ff23514a4e6a3929327c257547e59a672b463494bdb8cb726d54a4eac694fd20824a4a987cc152f665acc9495601931258dc4c595d7088a58044ca5a9b9326575c22289892c6e262cb008994b597263c5d89acab4cf604c97e9995217e6a96b2c9aa527713b1ead58ec71dda3bd42f99a1aa33b4f84cca95d5233a42fad65d4112c7948a6b6e953b251643349145601a97e5802cf6d5d733da) (ReplayFast.packedGroup 6 0x2ca4c7293271fa6341c68e971917d62c4496692cf173a40bc78f898f319630ac9f18993239e4c9cd5e98e5348e1be44c891d51996265465b97f92d7258444c69a411a8e3ec488f8d972b66495c40e99333022610c9f095d52a76665481a9659219a6604ad18d252f6e505c5ff8f6e9fa736a4c64918935966694a418fd2a4af637cb91831126e204cc75096732e3a04ac72b8e5b2672691c18092e923ca4cf4868842706d60dcc1bc922f24ae073413782671f7158464c5961131963ec44c489912e4260446659a472e32265465b8b11259a2facbf292cf1316523459391951e3e4b74972850f131e351c8808e5b1cae394c88f898d173a4ce409596bf290230ac9858f073152505c968973b323234748ea94d71a1253f4ab251a1a34255b2c8cc969266d69064b49a40b19726444c498cb2bee632c4c889953232649ac51c0771d0a52a4be85919b232628c4c79105348e5c644c899ff131a632cb9a8995106226244728717207661a4c20971d06265b7cbf0917b1f4206947425919b19625b4d5e58a39322691c4a498cb12da265441888e50e2e66dcd5788112ba61be4aab93d0a6173d249855105b1962624a3e8992b1975cd44c889951312632c4cc910531465f54c729ac8b147264c4ca910511ae2644d238831131217b4c339977ab5665fa882d7192e6a632c4cc898d220a65dc4c7957d1b52504402598a323a62c449668beb259e2e748178f1f18565fe4d0197d531ca2644d2389491a8e2654418911f13122394ae99abd238e2ec465b8d09258252e46cb8f4932325f4c7ac92291f924dacb1e8b291fbe535c071982721e664d47d7828d232155f6157831326e255f2cbbcb11259a5c645f592cf173a40bc78f9735319626648828c2b2ff25f54c72898d1a8e2644d238995223e332c4c793e32ba66af4a089977293e2ec465b8d0925825ae46cb8f493232610c97695b3282e5edcc2c95d52a763474cca8d252c0144165ce898d319626646a397351326341c882898f18564f1422294e3204d4f16d5e8992a04f36a458892cd2e322fac967902f1e3e5fe4d018989132234748e79a47132a574c8ea91c7165232dc81393c529723c5aa71d8df26e2538ad5ec989132256ac4ca9a47297e6af4ad751059326473c6838b11259a5c645f592cf173a40bc78f98cb1332351cb9a8991348e265488f89891996574ca5f91c7293e30acad59abd2ff24f8c65b96b930864bb4ad784451a3a47549f08b292baa66947e594172f6e3494ad195f3332a40d4b2c90cd1b2e6602ad7c8e5129220c446588c30e3644e4ad79104b23330ac985d30b2f4d682e35f86a93045632e4c89a47132a20c44c498cb341617b435989690c6e1a64c8c981934d1632ed2389911282265441889690c6e632cb9a94dd13260c4c4b49a472e3226544188991128218dcc789723131e67fc4c69673087e10041fe982531463e5c1899a47132a20c4bcb820f23ca50848b15825b48e26444a0899510622394c1287850f06406cced9a092b5e641ac12cb11259a5c645f592cf173a40bc78f8c2b2ff2332c4b48995348e32dcb5c883113222504b9a94dd132618dcc78898d33fe0c4cb9184011d0a5a8c9f195d332ee34244c4898f28222ec49608f4926924bb46a38d972b66471c68e941f27c22ca4aea93c535966a04bbf99553049632ec6590372f7618dc4b4883134123e544319908ab5f173cad754dd932226543b5891f201d5cd6d23899513165cd42f689890a1e264436186b331da464ca6e8da926c6624c4c998672b5645baa73d2cd17d64b3c8ca8f1f2ff2351cab2963d2f715cd6b9a94e6ae5f5cbca5f8f9eae6b5cd48a95565aeca4f84aea8fcb2f6e3494ad19565088a467ab9ac98b132213dcd238949132a20c44c488e52ba61be440d87bb0d86143cba2998b2c265cd4cd687370b121f5cc4d51539316206cd2386f913222654ae988e5131e263427b8949106226248ea941f0f76264c159841f06261b0c28797453316535cb099735335a454c88385891f663d743eb8f652a664bdc9ec94b1243201dc038820f256a423c99c91a130365d82b08c99511ae2644d238831131217b4c338fcf1de665fac69c98b0a1e634acd9d21f312e5a92a6ed4dd131626444c489950bda1acc361850f26c663b48c999b3312662bacd9c991131653744c48995348e619c4c995ab22dd5376a6e94e79332262c4c884f7132a691c4c486c30a1e5d14a7398cb12d218dccd687850f06246c81b99b32c213c5ebb2977ca9bb5c645888989131652345938beb173a52044c68991348e252496692cf232a3c7c4ca88312fca2394ae9881b293e65dccd294dd2d3a4b6caf88f171a123cc4361850f3316454c65b84a728625f4c93085cf25da64ec2228c2b35966a04c2c8d1d283e3494aab98ab1a8e4b1ac9dcd09162226244c5948d164e5c645f59481259a4b3c8ca8f1f29ba5a749309a4718566b2cd4098591a3a3494c558fcb32753cc64c489911e62265278bc991348e47544c54fd39a0e6b046928fd331725754c098f16af7f4f84c2c91cf2f7d5f6ebed98591a4a4042a56d4fb263652b4b3d94fd263d51be4cc8969106224fcbdd88e5355e5f24cae946f214657944309506a03f575480f58b99a0e62e2ae1cb111762465a8cfd5f3332a42fc6cb919eaacb57cccca90352cb243346cb9980b04b))) (q (ReplayFast.packedGroup 6 0x527cb8c8995319608fc4c79a471062239412698d3048a092cbe897c911ae2634c4b946d353a5b9ccda90ab055e107ca6d8e8518562e74cae89ed26e25da4a4a94e91f423af49a3549f9b52365c8ce949f0256488ac4bd4db1a1242ac68e971917d62c4496692cf319608fc4ca9a4710622394126898f31a65f2446b8b9d205e26346158f1f27c65fe4a08995d196e332c6a3911f343a36a45d892c11b2e4c2ccb99765312e41f4a7e977ca9b742ac68e98cb047e332cb8c8995049a691c47298d3196e20c4be488d7131a30ac58892cd17d64b3c5ce902f1e3e5fe4b5c93e332ba23544c895e129b61be46a38989239e4754d5e8b2931ca68746d4978f334a6b2c9878d9729065312855d8cb131e634c4ca9a471062239412697c911ae30ac5ce995d1a8e264c6839abd31ca42acd239719132a632c126823f131e2394c69824504965f444c99abd31ca26448ea8b291a3a2fac58892cd259e20c4be488d7173a40bc4c68c2b1e3e4f8c68391cf264e5044cae88d52bc2536c37c95d31292332c88f898926e2637ca4a8ff525d2457c40e8bff338e5884c998f6f26ba6044a188bb10ca2539c7dd9114a15742ac813595d932a691c41898cb047e239412697c911aa2644af094db0df2574c4a489890c6e60644b49aaf32ba428cd0593d1101a434ac69da471322632c11f89952ba6262c1268989103666ec27b89491eba634ac65da471322632c4cc8941132a20c44b4863734d25eec81b95aeb197632cb089987270a691c4ca883113222624afb8e571cb6263c4c693390256107c4728717207661a4baa98412dce4a3cab68031035a5f4418994a8a70b4e14b0898cb330e673cab8557593222654d2389892b5655d2ce7da47132a20c44c889890a32263c0258e571cb657dc4c69339025625b420f88e50e2e673c81d99b730d25d54d5798412dce0c4cb8e92212d7645ecb96812f10b653b431a96daaae325b4d238995106226444c485192bee395c72d898f131a4ce4095841f11ca1c5cce7903b336e61a4baa957130825b9c947922100623e64189913522f604bcb7b94ed2e5a18d4d2a5399932a691c41899cf11aa25b438b88e52ae24e64cdb89890a32264431b909320e6682cc10920b12364462905c96d132a691c4c4920b21a54e16c65961113122644afb898d0256395c72d898f267226444c586c3131a262428c896d348e265441899b730d25b9cab6938524765642cc3d6113196396c72b8fb11326263ccc3898d02564ce4baac98d348e2654418898911ca1c5c9a8986930826374b7384d324425d549475987931214644b689930ffe2644d2389951062235c2f686b330ce661c85491d91e663f14af391310e3e238caca84d3213a564c7bb90510d7e461ab08d6111fa630ac58892cd2e322fac96799ad2faa6394ae19a031e3e5fe4c6591011312264415792ad2b6a5e0c5ce8bb125824c2caf8898d131e55f46d48e571cb64ce4095843f06665bd4053831323a6351cafa9a47132a20c488f9abd2e925cb46848fc9196e224cbe9922f17fe5accbe097972dae083c9b599112fa2365c8b183fd245166b6b0898cb132226244c5898f335a6394d5f98eb131966b6c65898b13122644361850f09ee66b4d239745129258447e98fb1132a20c4c23881d332e3f6c2c491510dde1eec3eb94b111ca1cdcbe458eb9322262c36189890a1e691c4ca883111ca662cc5798eb07be5b9c91e4fd39322691c4ca88311312264cad58fd311ae17b4c33997e9fa7264c7e998e535793f4e4c798cb18562e747e9898d1326691c4ca8991348258441998d071a8e495c855cda91a3a2c44966971917d64b3c8178f1f2ff2680c4c48991239e691c4ca9a4122023ec447291d531922ca45d88cb7231252e485596c2b1d7230cc7595689fa7264c4c5899123aa691ab08cd473196440472d8e571322691cb8c89951062447c58892cd17d64b3c665898f11ca32dcb088fd32faa30acc72843f0876693cae1898d173a3c7c5d8933902565fe49f192c12d724c2ca0b94fb357a3424bb48da91eb25cb47e48893245e07348e18d9724515da6b8c8beb16224b3496795c31e3e4f8c6659a47132a32dc8808bb125824c2ca0b97f92d726af468497652e761be44c889491a3a263cb8e82af0626107c6a395f51f62447c4c4937117fe41dcb6b976930b23494aea8fcb29d256dc59498b11eda57cccca90bf2cb243346cb9980ab6f13dc40d94d72b6d53ee6659a472e32265465b8beb2c223f4cbea98e52b86632c8808c2b10622394d278b9d162226244c88bb125824c2ca0b92cd259e3c7cbfc96b927c626340958e571cb6263c99c843b087e351cafa8fb130324cdcd208b291a125d94b9d8d1d29f658447e997d50802691cc0c899112825c644c7899510622394d27898d2e3a63941578313083e632c9b891e507fa691cc0c98e53196396c72b8e53132226547d5934d06ea59b40aa95af0f0a45d28f2cf9d23ca3e9cd25807130be423474b881d2c1a406c8a554fbb1923d64b9691891f92224cd65922f2ed22ffc0e681d330b260d4ad695d532aa53ec7e593229fa7691c4ca8991106226244c98fd311ae17b4c3395ab32fd3f4ed239719132a26444c99a411a0e32dc4728ccb1a8e632c7d8911f16224b345f592cf131226345ce902f18563c7cbfc93e32d7234748ea9abd239e) (q (ReplayFast.packedGroup 6 0x22247e68995348e60fc7bc87530e563d748c389a50ca23eeaa47c995297e691c37c883128de263cc5d898d21d6262482f89911292619cad5948f2bfe44747cf988b307d62be4c78995315e603cc468990b01f2624c5789912b56691c4a4950f132a20c4c0791cf1b5251bc615911f16224b345f592cf25aa1be447294bf28fa6174b9695e12ba6605c9338d47202e2ec4a5a91892b76341c8cb99d11e3e136cbfc9123131a2e74d3894112cc64b04ab7972f26162ca4bb29acb1ece6b0482495d51f964be46a3899530b634746cb8d252c31448e4ca9a4713121acc46b849530e6448c82e58f7b1ee5dec78e580fb15e26444c5881b1312143c4ca9a47129256acc07998b2e42129c9b392bd21e61cbcc1f58afb15e264c9e582af062651bc1248989202e2644afb898d2e3a5d22c57c99513264f2c4c4898b13221b0cc575749931a543c4c9841f314651bc1e19a7112da691c4ca88312e923f2492a917b22964504a6653cba8de2624ada85191ff5543ea8789932796263ca3796b131762634cfc89890a2e5ac4a878993348e2654418892f0b8a235c90b946910f652d4b5a9aa6ad632624a878995348e67e428b851313261be44c8894911ca52fc933550f932a691ca878999127e67e4ada96b128de6884a8b960aaa1f67e4ada96b128de110c7fd59f9b48e67e44cc950f33f226643169a4713121ab475298e5206e1a62752d6b113260c4ccfc89990c5a51bc1249a471d4a5c8c159915a9d4b67e44cc862d348e26244c590371d4967e64c78991348e51bccfc98bb131a587c4c9987728a244e4b938994b3f32654b0f8993125e262426f86ad348e1be447294bf13222524cfc972d2bc26324cdc95bb2956497442e98732245587e4c7946f2d62092415784430626587c80b962f33ae50ac4c856b1b48e5ac4cab59d793121ab4ceb9822ad635ac44c7983928de691c4c48f9931764f0ab58c98d131e60e4d2389891f3225b4ceb96b0acc70ccca3784432cc65c749749132b07351bcc1c97dd088664ac4c7971b2fba51bcc1c8989202e262cc95983b13215c6e4c990232cc626341ac835b2e36262c4c4983b13214a2eb6e928aafbb26544c486ad2fba264c26f892f1e3667e44c857ddb07251bc221946f2fba263cc1c899525e60d6c1ac8991314a508abeec98d13121464c959783132164aec9597dd31ca60e4a378241131225b4c2395b527b65c942878993057a0ae415d898b2e360ccc1ad90bd27064efc92d5847931e611c4c9896d13121ab4c9584d91dfe3bdc77e946f2fba0f0cc729839048268bc97993c306b20d6c4ca91bb125e262cc26915120a6207415e830ab08f25b4c9598e5307251bc4c49017308e20749d1898f33ae6132c95c98f13121ab4c1c97dd32565b644b68efb1df251bc45e88a913260f0cc728241348e4bcc1ac835b132a46ec49794f11316143caf497711cd6478ab6cd46f115264ac4c996d9348d5c6ea3782412e36556cb549086b25751bc4b69839202e26244c5992b13215f76a37898d2fba4834a37898931ca60e44b690171ff6611cada881d27466134ceb898eafbb264c811898eae4f691c4c497272fb94836a37898d241a51bc45f88b9115226244c686bb31ca60e4d239a5d241e3c747e3896d202e611c4c590c72da948364c99023131d5b56b6a946f062660e41579a5d0482691c4ca935d242e48348af8fff2b9239fc13e83a707420e7c820828920d2648483a8990b14b0abcc525839933218b44c49a473072262c81b8ea4b09b262477e984cb07360e44cc862d13121ab4d23893f1086655c81b89692ca26ae495658399332691ca878992a3a7474c975528ba516502cc1c90beac2b56e44c758879ece621cad995d525f25b74cca90cd217f596481ad03531ca42fa8ebc94921654bfebdc97bfa3a65eda859c98b0a465c3288ec71b2272415427a87bca66b20744089334ac0b341cbfc92db2c0a4c9cbb293e12baa3f2cbe096d71b2e4472990d2c926424ee29f9d3f3216558dec219636a5a34b44b9d97bf25fd3fde7fb8996aea32044ba8511d9a0e5fe4bb29ac12a3e3bdc65b8d0713266a049cf911d2a3d416e82d91d6a23b3bf488e5619af2a5862d21d7cf261558deb9d97b730b24bfa9cfd3e12baa5b7497e9995206a596486693b92a56502cad197c1273d52eea5d9636a0e349248385049a39e621a838d10f20e1698e5938b9b2f9e698c8245a1fa20e687a824cb2713165f048249a42b293064c7d053cb9332691c421862d279545464c9898922a2652482f9614a73f5b5c9cf51a5999662a49875a5bb48e262447285ed34b5698689c9792b4b75e4cd2d91389e03487c78099b334c14b2e10782d4a5df4bbc97e92cb234a42fa8f7cda923dd4c866cb940ab173341cd608d25317147bec0989951b2e447c8f751a5a59246946cb9320b13b51bc4c6815325e66274cc759fdad4267f498558cb91ca691aa37d46f31960bf4c65823f28de691cc65824d132a20c44b695751322252447288110df24e64d5799b704960914af595571e8d55d6a3798cb348e2654418899312da55d4d4e546fb19609344ca9a4728de691c4c898cb047e5c644ca95d311ca263c6658d47049a20c488f8b11259a2fac96797c9196e657446b898d173a50448178c2b1e3e5fe49f196b91a3a625ca369a9d17625b9c960930b282e) (ReplayFast.packedGroup 6 0x18dca27531589ee147431a95ab23e24902bbcc98b09ee61ecac89652a9771bc4a354f63a64e365c9f092f52efa57547b18996a79f4f4c9e74f63adba3d8ccca90352cb243349dc952b303a52eca054edf93fa3b7cbbc9315260e0d8a746cf491ec13ed64cc89431f696756cea8998b2ab43f4caa52319e3e4f8aceac94333a9396e72d898eb39b67349184e919d223a340e14e5b8c6e250c99b896b2b72396ca3780792cca42549fc83df132e210cd158fb5240e1e243c5901b1fd65ebccce8863132942564a18637266e25acadc8e5b2cca42544c5946f0096540c2f6906b2bda5e84988922d0c6e04cc4cb9819240148b69168e9d285e60647e88e94a0d742544c5804b266e56e472d95030bda250c31b896b2cca51bc03c8e9723be41ac9168fdd292264d48065a2b908651bcadc98191fe63a5cd1588c32f92586cb27898d02aa44fa7e8c40507f23f42a17c5ed0a4a149c7f6896b128650ba806d46f00f263cc2f6896b0c6e250c34b942f201a5f44aa78996a0d73a34835542f9f6a1faca178994b26b25ac42788512a521a5aa81c9430c6e4cdc4b595b91cb651bc03c898d03c204ac8359095030e262c0259503326a0554a48962aa0d756e40998e91132e41ac0e155b9ab72543a72dc3d9266e25ac84a898b009618dc72d8e5712866b1c1ec933712d642544c5804b0c6e01e4a6a841f088663c41ec804b1cb6395c72995b526b226340f0812b02a65dcc0e158f1b1e24d6428c9819132e04cc1a68fd52d1257b40f381dd28ba0fe474a94a0a8bb265c1a68133083e0f64a2e952d1d323a7c1c9838d23b6400c88d945928f6397cbe85689a7d651e47e858f1883e01e41ec98f113195356a6a9336b58f2624d238995358e41acb4484431d1e2634c4e81870786069cb8a90d89d1f14644b594f51d1d3a5674a8e9b22355286a8194a10bde5a4aa6ad92713294d6631b94f530675f2c74785ef2f4163c672d8e571ca6078409581532ee6070a99bd3372b6a25a484a898b0c6e250c4ca883931e24ab299bc969212a262c199863712864cdca37809b2dc260cc3c391fd13293fce0f08ff32f414cde84a898b202e0ccc12a83d912d2012c31b8943266e262431b9359348e2654a6a9a250f0655aca8d976b1d1e2634b7681870786488299bd01704aa0ccc04d956b23fa265284ac969212a26242879489131a04ac0c39336a0d741ac981509592d218dc4a190950d86524c31b98190a424b4ca315493a9264e244c690812b7201e4421930327d65ff4c6b50958d8618dcd23909512d218dc4a1922f260620e44ca522fb48e56e403c8e97245e3a2c8dc83170c6e1b0c4cb923728f2480c3c3894326e6458493a8eb10266492c9f5960f2736536476c8ed50f0e0c5c72d8e571f0a08fc931992f321a3b2c940881d09ee10bc218901323324c14c2882e707621f64754994eac1f2634bfe98d6a45f48dcd2395b900f2477c9f586370d86265c1ef947924061e1c8dc8317026648c437d82210ed61e143c198d724960754bfe8ed5245e2634093960f2736498c11f94d91d9664bcc868ed905224f1c91692810fb23a8c2189199329d51e61f683f91d2d480e4a191fd132946e6d2395b900f2265c09983df0d8618dc4a1896b0a46524c3be91b90df6480c9f58995083e47f2901da7f24624dcc9015493abda1a728efce9523bd48de4a192370df6524c3be91b8a927250c91b86fb132e08844b49a472b7201e409986c30c6e0c5ca498943246e265c4b49a472b7201e409983df0d8618dca3c9233132a20e4981909527d5524e84a94931fa24dcc98198f11d2e1014ca98e8b34d25eec8b0939b2036492ca6c934124c63b2c72b8e531f62250c11f96c9321a61441989a1f06c6404c2c99199089e0464772939ca92759949f5547984aa691c18b89430df6265c4b4807902660f7c31b937328f20d34981949331e263a4184916129b2492c1968291278e10f41d882e3321e48e291bda472b72265c09983df20c248dc4b48e9f1d324dcc03c863712864c0c9f581c72bda0784ca991ff131a17ac2f390a2a12b57b40f09095131949969678f1f33c64994cf95349aff2332cb5c9349308655e47a45321b0264bf49809321206943febe78f48a3bf3a6c0e14f07964e262c5f5930b2d424b0cc82da1732093d865f598d91ec23c1aac4d58934a5515e04d986b0d025ccca85c549337d48964c681e12c9e64b4912566db48e263c0f089972cda542ca2b533392d24ccaa39c96b28e54746b379584a07340e496b91d117d64b3aa69d8db29a6477ab66c09b2ccd66fe01999bea17755a4c049476a86f50dc85d96cd33c2225487f54d180e603dc9314ed3931a078401c83c31da6534482d928ea21b026c18b9262a397593cc9691cb236a51ec13c898d221a4892b13c98d1346589c1e3928ea21b04ac8ef5a319d3268c2c57c993062e530aca4c19932915d1e4c7974712d2691cc0c98af132a51bc4c498bb131a4434d2d5747a8de62bc4ca8989131e62ec4c686b30bda235cba382af057a264ca5f98f7291d5d1e4ca946f315e0d34124898f3176263446b85ed13121accd23883121a257bc4c895f730ce5d1ca3785ed13121acc9e590173126262c36198ecae8f264cba398732b565cbc37c913911ca52fcaf095d3131652d47cf9723092a49dcaa4946524be4a44b2193811ea6))))) (q (q (q (ReplayFast.packedGroup 6 0x1d9c2e094151f623be44c88429084e57bc408978b2b9e68649458767063640144c68cdf19c256b4b51875d04da0774039948b0196490c04d959f1f8e262c4ae896520fe62da945d7b71a4a62ac945896d2bc26aec3fb95852efe1fe43fe86a72dae6784be0954b32f568664cc87671f623be49098443069a43444c895ef102240144c682490bda0f5418d95cf343225b4af087f72b0a452c3fc87fd0d4e6784aa598b70f7e262c846809b2a12596cc7a8fa1270e5f7a965c99908860d3486895ef0636264ccd798932fa25b8c99892caaea326642219213049226541a690d1132210a421395ef200a26342f6831b2b9e1d9cba890b301364cc4a6589992426110c1a690d1132257bc3b390b304920c6c04d830d065e5774683975132ea40144c685ed2b9e3eac9c398b51b2e41f4ad38fcd2b2141f665b9a37133256e41a690d1132257bcba8907d131a408c66592e5239e34749938c2b173652f45f592cf17fe678cbfc96b930864f8497a876721665154b3d8fad132a10a42f6978b12da462cbfd99831fe62c4c6d58b292cb640ccacb97f5176266aaa65d4cb1c963e9cc7a806d211a63eccf295851e3a1fc42dd931ca9975f443b3898d0bda0d34bef8f9d12da462cbfd94bf28660ef4a6556a793263974c494f83a6a64cc47c1531d9f9a3e7acd5d6d733564afc97c9ac1263a5a9c95d962ca5973d144c555dd93321d9c9098443069a43444c895ef06360924ae7841f00f2624cb7181a7034a5c3499895eb2bba4b2acbdd8b72d8d43ae41890ea9cf32634a0a8b9b297a4ecc5d899f2abbb0b143e795dd0df65dbab86c99113163d14b865213a00a26344ca921311ae5fec4c8899908865aac17a834d28660ef438b896d1022573c73c9005131a17b4cbd82af13260ae417c82ef0f02689cbe8906332063ea4a658ea11d72262a909c995200a2634bfd89969d7346bcc715a279f4a4cc4d1354cb92da452c40887170fee0f541a6978b1f52493c09a936f211e51ec7cf9591343655544c594cb2b3951ee4c68eeb1f9a638ca8494d129963e84a3d8eb9007657bc909968f274d65ee4cc82af132652fc4ca55cf932a2644ae796e30fde1fcccbd89990886149cac89207062e0abcc4989972e964e5a903c9910a4e573cac88995297e264acbdc9910c6e573eae7997b1332250c4c85405a99653c60ee8fe0b2f7149c292899522b21fcc2929005131a1fd4293997b27f2235ca7885ed2b9e148c4c59405240e1464af787ef2b6a43bcc4c899706363ea42dd921d20c645a47e4802f1d7248cca3d839920ad6266a5f9528a9e31fccae785231316501490384432bde6064a7890d12a52263c15c82bb1f526262903c34d132e25244c854058886573c802898d13260abcc578fff280a179c2dd921d2e220d344cb8a1f13215c4620f82af289a2642a84c0f92a115a9e98e96a6ab9f263c291898b0fea1fbc29285272b9e5c44903933126aa23944ca974d132e0d3418d84430fde40144c68fed26e94d563f987f5200a26349aa8994ae9b1fcc157906313263ea4ba695289fdb43bccd757118a4a149c8ac8994a5774c6c95d971120416aee4c98d07239e6aea903c7f50fde149429395cf240e3fb4291898b2662263a903c7ef0572481cd084fed8fea1fbc29285272b9e60647f6891922be0924291898b0a324aa415789932f522652954d7d1132e3fb422187ef0fea56d4802898d240e4aa4d3e8993315e10a44c8831700f2514cc318fff24965b6c75e8fa927fe3e74bd198f501ca0354d1d910d220e57b40f381dd1f5a263c4d19a011f42652409994a0a6eb1fbc802898d1d2643bc4c955cfab9e2662802d4d3131d63ee04d831b31f6401291fc0cb0b1a4902a89c09b341d534e4b694d2abb32524aec9780a9a7534c4c895132b72078491f87810ece1dfc3f387ef0ef6264c03c831726ea534c4cc95b9247e1d9c4c9841f2a260c5c3bd877f0f0226440f0815301366594d038249078600e4c519a3d27194dd64c5998524e61b0c7858549337e4dd44c989990886544c94295ef2bbe5b8ca8c8f3d2379577e4cc8993083e01e422181e12bbe3a5c04f994c9e17561434e8f0b2b2148fea698999317626444cb923f283e262a91fc9912a26078404d9a07063600e4b3395f72d79681e0f08153340e0f0c18d80392cb648fc99c96cf1f41534e4c886371286534c4c59a7b10261b0c9f954d387860924a89831b007209e4d0389910c6e25ac0f081530136599c99c96bd02e604aca69851922115af60f081532d7a04aca8a56bdb40e5af2a89c995313e649c4c8589f88865d1a877c99721de62ec4c750ef8a4a149c3f989950fea65ec9fc88d70bda45644cb834d0886481c86889912bde1fa4af088df297e54a4ac893ff0b7643bc9d391691f923bdc78e95ed0d4e1ad4c4f91ab2a26642c87c5207932a513c4c85a13a6e6684a7dac99910723ed2a27c91f1286513a8f7d1ef132d489646b9224b45726547eb8ffd1e3e5fe49309a03297236ac68e8f62a087264c8219a10b3a7259c4cc5641ac823af4ce94ed79326108c0e48ed72495425675e94c2a60f246c4cc54a38efa2662d52d5b917d62c9c7fe93b31e0e5e9ca089a62b3675e9cb509905206562e6c5c928aa7e726443be84f727e54e5e9cb94c2ac0b341cbfc8ccb2c0a66ccd524e81a496399474094a2a89f) (q (ReplayFast.packedGroup 6 0x5e2c8ea967f1316026cd3a8305131e0af44a488e50df24cc48318fa9227263e499f578b9f06263abf7cbff2c2a266422189973126264c8e78d07069a5fbc6d591371a3a2fac5cd94bd259e5e2c65b8249063630ac6a395d92ec6265c221824906365aac04d830501da03aca5290632662263ab55c6c309ee0af44cb834d088644dc4c685ed04920c6cb5586c305720af44cb834d088644dcada939b331658e48ab8fa9131e129c1ea936f026a265446b908f297e5de47cf95912bde666c8d7929f2466457c45c982ead570c14b55852127a6666ca3586f12c525644bb38f3b1e8a594c9e784a5277622b49fa56ab8d8613dc15e834d088644dcbc582493316455c4c79135094e5aac9a99433132a418c1de94bf1f52668c9b78fcf2ef23e7cac88ee3333647c49c581b91fc15d8e4c58b2928aa026cbb19025060a3c7c9f183372ff24c9c82f89951b2e52fcad9924f296a2c4ca84936120665d949f095d52dba4bf44c7968b077a5014b8180732dae5fd4c5c55d9933257647fa9a7506064b8c4c595b509ee1b0ccc5963932f23cd2927c09b057a265cbc58249249e56ac27a863523e25014b45898ea49f52fc4c688d701360af44cb834d088644dc2f6978b04920c6c89c924f2662263a927d0631f3e263cb5583d5249e4dbc09a9433211e0ef48a481dd1e4651eab45c34d08865aaca195405877a50148a44f238d663c8a82fc9991f52418c998898ea7a7148428e86c309ee26342f683eb25c62654b14959111ae45642dd980126da4f4c82f968a9e6b129cac88f351e8a3e8a87fd41f16522ec481290fea26f206c89b9334b00f601c4ca4f359322262c2758f3524f93fee7fd863713213fee7fd946f2c2a5562bd1cf9d2f46525a8e4c6fb239155664c78ffb28de2654aac891f13260abca8e831b2e1266844c68039289e59848af95012736032c741993d04224ce4b86812b20624682b86cffb28de0c6c4ca9559123e5c24c9e899304220abca8e99a1131a00e4a27966122be54049cd80cb1d064ce476589692276262cb86826313224a3c36196e721755c36b868ffb28de0c6ccd0898d0072513cb3095012736032cc9e899304223e840879673055e67bc200843f300a3b5cb1399f702c653daaacd55912d2265441c891912862642aacd44f1ff651bc18d82bd0ed6264cb3098af083e01e4108924b2ab2263401c96912736032c74197c5049652544c88e5d230a68348469588af8b3feca37876b132601e4b8682bd0636107c925944f1206242cc579559131a00e4b3096912736032c7418ecb04220c0c20097c51dae615c74b8ea733ee593ca7f5559932a3feccd0544f9ff651bca278ffb33422652a27c1e113195c36b868993132a26443b5944eaf5734748e797aaae1b5c344ca876b289e2642b86cffb28de01e420f89951072259c157970d2ab242548da8717131e2634ae78e531cae04ac91291792d2a5b9cb3655cf9ff651bcba8841f00f2265441c8967236a2634a8081e1055e5c34aac9095311b5a5c01c9950b19f3a5cc6756819d2e5a02aaccffb062e51baca8d53f2c493fee7fd8993132218dc4a189953527247c4b4883935255c364c8863712861df4b864ffb9ff665444c589910d8618dc4a184f71036662caac84a7121242b434b4ffbb2a2262c22195b50a463feaca8d89f32a2264c4c8988d13296546ca895cea12b425492555cfab9e110cc4f809b1ff626444c9988d1329573e408877d313e25acae7927b0efa20444c88943201e1ee437d98b30c6e627c4c795b912d6573cc0c899701360f541a691a333ca55548f8879d1326107c157924b20323fcca3c959cb3cb627c4c795b912d62644ae79005131a250c80799e526f256148a5881130322654d1e87e523461df43dc86fb210662cc31b93890d7e1b1404d899707aa0d347b88fc934fe54bc1fc83f71e720fb4d188079221a1e7cb1a4f3993222654c468992a4f71c5c3fb4f71931a1ad49bc8f711322250c93d90f11e723e447cf966f1f9a23647d18f4d33c200ecaa591a71325403e4c8989f12d6573c408877d0e2e1fdc807899109ea40144c6989f2b9e263cc0c899707aa0d343be95b912d6468cbb787e52346457c4c88637313e263cadc896b2b9e40144c693890d7e1b14a7a9473013660644cb83d510221ed43cd8f9313263df403c82af226a64f492590e930663af482b576faede1bec3789379347a452c830915f00f20abc3d1910d327a492c75e9478a0c3264c48f8994a01f403c4ca5479a0ae51e4830581990221df44b589910c6e250cc0c984920e21be48879073249254348a28f9f0b9e40144c6937927124fbc35f87170fee69444708f92ae1b262c291970cabbb207440891c0af5318dc4a189692f5242ec4c952cb813e645a909ce471c92096cb804e819d2e3a02b5ed6bd13195d46b0a950e9e6b3cd4b9959afb13e3914725809f20995986b3099aead4f26644c98e5d27413e0e7c18997132a4014bfd898c9f0726642219005131a20444c889951f06235cb5397512426265496595dd0e2e1d9c802898d0b8226442f694130ffe1accacf8fc7219625744b2860f20fe5b92a09d413133230ac8028b9b297a56e45f592cf2426110c1a690d117fe685ccf197f9131a17b473c96a12046347465b9a372972473c8d28d971a0e5d949f092f521d636ac97c8ccb282e) (ReplayFast.packedGroup 6 0x84497b8ec1335209d412696feaf5351bc01c81e1029e0544928953f132a264c82596e72f522642c46c99300f2107c72e8e96b297264c108994b33515ea6ce4946f03c2264c03c832533aa5ea48af86c3311a262aa9fc9932096078403c83250072410cd38953f1f3a4e6c823898b259648fc84689911036584a928d46f132a264c8258079064a4cfc8219a712a7e26449cd904713161b0c27b923f0a1e5ccac34d869132d6a66be49a9933693bde9a898dcb4e3264c03c841f055e0c5c84a5925a58256ac58951d18bda6ac48e858b38f9624dcc595539931a07840949538a24f341c684947d224d528e4ca896d294664944c84e53902225b438b8e531caa69c401a8ef724a2528c18d87f7298e489cd388ef70e2e25b492894c713162044a5187f70ffa1fe4cdf85ed132a5e4cae588df269e426a913c99300f2489ccc28990a44f4f9c2a59242b3a701b404f9240b37f4944cdf99d321222642cdfc99334e23bdca63898d063601e4cdf9a711dee4944a63871712da2044a5187f70a9666144c859bfb37e66144c859d3b3a62652a63c31b1caa394c728809b298e44ec03c8992a4a33bdcd388e551ca65d4418d9251131a489c82b94c73409489e928898d34e20c6c4c88ef7006a39547298e51102225b438b898b131e50accc2818b226a129c9f3922722ca66ec4cb9371332a17ccb7399012456152c9a199bf271e563c0d881bd05fe0be48fa5995ab0a686c2a48fab27364e3a928da710636264477b881112da1c5c2f69783229e262c4c7942b235e3e0c25399dd13293bded3895ed12da44ccac28990a26717b40f0898cb4e3691ca378995131e5fecd3854c7a8fa453ad02c03903c2264c8218079064a5a44d02522b83c2062c91558f5b13e027cc7a59afb13e3e0c2218249063666bc998898b298e0c0c05091332d4e47544c854c7b13e3e0c998898b33d2507c4c853318886627c9989a752dc2405cbf75275a76667f2a10c83128413a0674092749deb3bcc77a94c71331410e7248e4f20853be677c8ef724a14b269649995260149f6af7927caa7f54fcbd152d1a5a23fec8ce5637ac6e3fec9145317aa1e4c5a98ac76d26293ad6a618eb4afff5ffca37541baa1e506aac7d3932b1d658e9b89962a1cf439cb2c5509aa122622b84d7092c822662b32c41f2cc95346a688988b37f66fc4c451d3a3a64c3a8aac41f22aa2662bf7d7ef313d4b2e965989e9f6b67247da58afb15e627ac39c8d530e54c869908ffb34cd674ece99706af7f5efcd6052ffa5fe6b02c0ed81d2cb14e4e9c9989fb13e51ba81cd0391321611615e8f54ae2f262c40d9717308a3f6291ac5ed2d065f8ca5f9629235e44e2746cbeb1d19601ec039a469e7760bc79d59cdb39a48d2999c99535120ae484882ad132667a49995a89b5120abca1f5a89a87e5d1e17b99e92e8e026c4c5941f05ee5d1c9cd99e9351256d417b96532e8e026c4cb8dab27c64bcc6158cb72c2a26545f58997131613dc7d48b271326473c683881b3316263ca5f8bb12cf21cf425393712b223ff4c4a9623131a2e6c7f18b132f9e68ac7a48f06a7c7262c7d48b271a3a5d1c61589932fde206ccc5898f17623f5cb1c9679094e56e49b88ffd17d626345cd8f1f27c632dc4ca97cf1ffa264c8e797471856341ca5f8fcf1f3e5644589935b1f463f8c7d8930b26923d8a81ad6dd25f34be4cca90cd25934b2481a565385ee50fc15c9747034a4e6aa1fd9e933923ed44ca52f3b48e4bcca1f9023131d4bce979898ca02f069483159e9857a3d52a1fc993055e0acc848982f287e67a480b8994a5e74bcc9b996530ede4bcc9b7995b27ae263a9b7d37326de67a2b29c993055e0acc9b799e8a5e74bcc4c74f3ba96e67a2788cbb1131e56e47884fd79762263cadc8beb1fad5856b0a950eaecf543c5f58b11259a4b3ab2cda47223e2652964d2c91ff65962bf7cffb2fdd5e2e7fd978ab5276a4c4cc57a9af52266272dce5b13315a9e7fd96a69f073fec7c14f639ff63d8ad15cffb34554f4e4b48998accb59944cc56059ff65812c17c9431331621e7fd9886a6674ccc4cc4ff79ff63fda9cfcffb273d407e7fd901eb1233fecc4859959ff66652cb9cffb32e5547e7fd951eaefb3fecbbe50ada15a2662857d0af1331635ec6b8998b43b3fecd0e529f92d22662d04da09133157ae7fd95eab34366844cc543ba8762662a92d5251331667eccf89989feb3fec7fa5793af262662a48d49113313a4e7fd8e929d6b3ad44cc599b8ed62662b9bd737133142d685a8998a1873fec86158939ff6624ab95d72b13315de631b8998a7433fec9d05709ae122662ab5d56b133152dea5b8998aa6b54d44cc5489a9122662a4cd49913313efe7df8998a69f4d3c4cc50d19ff64342946cffb2519442e8858998a1e343c44cc509ba13626629b7c943133152963c18998ad5729144cc57638f0a2662aecc64113313b4e4198998a67f20e44cc56a9923a2662b33c8411331405e5258998a3eb3fec8fa57018c7e2662bf7c9992fde5c044cb98bb131d5c064c8899908865fbc80299af03c200e418d97011316026c80b9a752cce264cb54933f1da55c064cc844323aa507c4c982bd2742484c89957ef932226344cc844304925fbc99f8993132a4e8415797fb06b20d6cb8057efaf165fba99fc6f91332110c89b82490636))) (q (ReplayFast.packedGroup 6 0x56e420f946f00f243dc4c685ed062e0abcd38924b32aa5e0c87b946f27f2264c15798af062e3ed44c685ed31ca58741818ead2242265cc4981a51f195e0e8a597831cca498cc678b132d4a4254b7181a7034a5e1c88086c327ee262acaac99328de0c5c1578fb532aa43dc4c685ed2c3a448478893f91f6a51bc4c9995531ca43dc4c682af315e0c5c1818ead2c3a235c4c585210a3a4564be488e5132e624c0d28f8ca24323948b94f11a7f263944c99a1d132d6556a378993131e56e403c841f062e0abc9259a7113223ed487b898d35922c4ccaa95ed0d0a399493198cf2d4a42540d381a522024fdc4c585210a3a45648da5955a1ee26444c685ed32aa264487b898d0bda3c44290851d23fe677431991389e23263cadc8bb121ee2e6ca5e8beb17fe51bc9fc9a7124ca3c4461597f925b626344c88b13258240bc9d999fd2be2264c18b8d471f6a17b4684948722425c7cbb2973b28de4fe4b70573b99966b0493c91b52f7261646d5973b2baa3f2ca848d97236240d2caac98b0a4214748ff99dd0c6644e29fbcc2b131e56e45d890f7173652f45f58bff28de4fe4d3892652ff234244c68991258240bc9d999fd2f825b5cb8f97651e224b6caf88d470bda264ca2a93f719966b0493c91b52d065ee4c2c8dab107660a4b9d901f165265529fcc99121ee26342f6896d2b3e4fe4390871f3436262c82187f32295410e4c795b9132651bc1928fb52086107c03c98f32fa20abc74053f9a1ee26344c8896d0bda567c7da946f132601e446b924d2fc62314d4293f926e620eca94914b062e0abc9208e6524c6477c84ac993083e01e492590951db9477e4c9898f2b72107c03c91df27d63a4474b9a7f2466069c0d29a5907ea46cca618e5f2de13ed64c795b91f6a264487b898d0bda25b438b88d72ff6265cd098993083e0abc8fa90f7131a25b42f6946f2dc660228fac2ff23e93ed64c8946f0136028404f8993055e107c03c90f7131a4f4cc728fb50e2a1c6cac890431cba5a9ccf8986b1d1253e27dad46f01423ed4c72946f26e65a9a7dad8e521ee263446b97c911ca265c9c996a6a7a7262cada91b52d0646bc89c98e6ac2f585c97c50f7932a43dc9e98f551f6a26429e9d0f728de26540f0899300f20c9401c899127a65b8c86180cb0136262cce48fb530121b0c2fa90aca1874f4cb7190f7132260bc5ff946f132a4cfc861953f03c2264c03c832500726724cd099d526063ad4b8495352d2e3ffc82b96f91d06337c7d08e6921863e847d690f72946351cb128995334267246158d97199654fcb0a8beb196e51bc684898f1fae60f499d8f1f24624eccbfc96a12e425ae4a0b9883336a48acb1b952526ba36aa734ce6933a664a4743956ca7a743dc4c8982f2c2a51bc861953f03c2264c03c832527a650ec7228e471c92392ca4a939b2852652c7308fa11cf65de4b32543b932251bc0f0899300f20c9401c943b331a2644a1d946f2c2a43dc9e98991132a4cfc0f0899300f20c9401c809f230a423473b99d522be5c24d069588b31b027c0654e4ba8de078401c80a1019550eea3790f727a6265499f943b33a9589687b946f03c2264c03c83250072265499f962527a6392ccc680cb01422644cea9333287566364c9946f0072430c87b8325047e66344ca93e7332e264c87b90c32c4a08fcae8946f1c964f4c4ca933f01420bdca1d99d51321665ea3b89911f6a665cab555d1a94651bcae894d9014202ac9fd83312bf20ab4d448990a9b351bca51899529b23ed44c853fb864a00e4cc693fb322658540f0947f2a865e5cbda90ed084668e2a3fd47f08463e5a725d46f21ee589486194a31c9a392cb0a81e1132601e41928039047e0ac404f998d33d63b5cc8680cb1cee3b1419890411f42550c08797b5878e5ed2b12d0f7132651bc4ca933f2186078403c8325007258947228e4b1ce239cc737899101966724a5199d5314e5c249f39996ac4b430ca3781e1132600e4b1296e321ee51bc8fd812933925aac7ce93d7131d47ee8fd898aac4b01e4192823f01366634b1251fba1ee26548fd8f551f6a26428fdd0f721865b8cce4899328de0c9401c823f331a265499f953f2c2a078403c91fb22be070c4c88e7d0d8642ec7d085ed2456263a8fdd6e323f55aaea37899300f20c9410782ad2d2e3ad4b559154a18754fc87b812b28de07844c781872ada66844ca50f7aa7e51bcb0a81e1132601e420f90f7131e430c09581871d2e55b44ca96e3132217b48da9683359220ec9bd9950a187264c1579615218651bc72e81a7131e264cb489043083e54fc0f08079064a00e492590952736525406594351db96546c14898aa187430cb0a8993083e65447fa899723ea4dcca3781e11cea01e419290951f42265487b898f2d22410c472939b22e26a62ca8d46f1326585403c81e120865a4401c8325083e430c84a9951131639d47d090f7131e3b5cbde953f2ce64e6c21f9477019604447539627357e2642861c2af132543dea37961513265a44821841f03c201e47c68e9731ca51bcb0a89932d22410c20f81e100f20c9401c896d21ee0abcd38939b21864e8492591ad32a2032c7658ede9f1b6394a3781a712da3e32a9fc98f02a25854a3789952dce0784a9f812b244a6234d04553fa8de053c0a8953f3392264c82596e703c20c9401c92512f52) (q (ReplayFast.packedGroup 6 0x394ccc2831b1ee648144c59273131a1d0491a597da8de17b4899898d2dce60dacd0d1cf1ecd63d6c7a898d132a6684cbe899731ea26344ca9279185665f44cb98f5131a3ed4b0a8beb17363ebc4ca98f90dbe3f8ca378cb7346e526c2f6958d31ca25b46a39121049a60fca2597d5308a341cbbe583fb2fa265c7da898b23aa2642c7ccc2b31ea26347da997d132e58545f58bb131f2526c2f68b9b1f5e51bcc1f97311f6a265441888d70eda1e5c8c6997eae6326445ff89492e624eccb5094033022351caf0896d23ae452cad45811b1ea26347da997d132e264468e946f196e68dc7d798f930222654418911f1b52365c2f694b932e661a4665941f2c8d60fecbe89971f6a63d44c689951062235c2f6983f0eda43fac1fcd07185665f44cb8cb7346e3ebc7da98f5131a63e4b0a8beb132a36a4a4d8d97173617b4ac6983f32fa265cc7a898d132a5fec6a3583fb07e59ecbbe98e524f160fe68e98111fae447c7da983f1f46610c4c88f1f333260c2c21d7f929724c9cad992f92dba57549f098432d72332c3939120ae6352f481299f32e622ca2cb9d97331ca62a287fc99713225adccbf577d9a3a265c7eb8bb11b5252f4cf98f1f2ff252e4bbe92612d4243fc4c8597db2fa63944ca8e5128de0c6c21f843b13224b6ccf197952e9e51bc039831b31ea26344ca85ed1f5e396472b8e512b6a439cc89913d236246d2ba7c99531ea26342f6946f236a5d3c41d98092b221c6c7e652db932a63d4d64898cb3c7526c5ff98f5173652f44c6997d31ca2644caa8beb259e678c81c8c2b2ff24b6ca37831b1b2e26542f6958b1f6a46d4b419279359220ec6d58b13205e4eccb5095f12e3e2ca459396290136452ca68571fa0665b5cb8f946f31ea2634c7285ed1a8e578417f914b2cb55c7eb8f9483132a65f4c7298f5131a46d441d9683132217b48d7946f0636026cb709a6f2e9d46be4c598ef2c5246bc38d98e6a907332ca41917d2906563468e93e0a2fb5ee4aea96ef22fa40d2ba7c99531ea26348da883b35925a0ca3780730bda452ca68974f131646bc94a50e7aa8a439ca785a6fb4de2652cbed8f5131a265446b85ed1f6a51bc039997d16522c9c18d80f71322026c89e94bf1f9e3dcc01d908b0b7658a494a863533cd65f6b0a997d18564b5acbed8f5173652f4812997d17d63c7c61597f8a80763d45cd94bd32fa526c5ff93952c2a500cc6c52d7b1ea2e6ca5e902532fa4b5cb4d99bd1b5632dca5c8faf1f6a2634c7c98112c2a2fac4ca911f1a3a526c6cb958d17fe4eccb5097d325d654ec4c88fb532ee63d44c697fb132965ded0e91d5131554ee683976527c24bd4a9d949b31ea2e6c812898d1f6a58545f58bff27665a844ca899130ce32dc5d8883111ae17b4ac59a811eb665dc589553b9a4a62aca9d92c9219a6604ad197fb1a8d66f6cde8fb528de2644cf8899531ea26342f6896d2b3e149c29287f333b9567e4b6899131ea26342f6959f132263d44c685ed12da51bc8a599bd2cb6624cb719808b3e3687415798931316069c0d284f733e20d4ca3a9711239166f6c7a898d132a235c2f68fb528de66f49cf8d4712da1d9caf08991229657dcad4965b131669ec999939330121c5c40986c309ee4c6479393af1ea2552c3df539fac2a526c9cf8c011a0e2fac65b951eb5776aec99055e19a8e25b44ca9a6fb1ea26342f685270a4a1fcccee59bda9365a84c7a8b9b204a58545f599bcaa3f365c68e958d31ea2e6ca5e902532fa4b5cb4d95f1264e56cca4d89952b163ebc728926127c2547caea9a812dba5b5c97c952b34de5e54af092ab132a63d44c685ed1f6a1accc3984971df24442955cb1317624aaa9cfcd971a0e3474ac698f5173652f4812997d25ae5a6caf893272b66265465b961524c22fac9cf8bb12f9d56a607b809b2b3e56a2a5bd9c91f6a4244c179489296e458275cd1b5246a5a0c45796291d7168b6af7946ab1af264436198d6a5a356d4287975eac073ed4ce4933f2bb66752c7ad8f52c06262ac54d8a925a15d8635997609e333c647da58f5932263d44cb89951f6a52fcb01946f03c201cc18d80391cb2395c36184f7131e68b4d2993712b6a027c999998b22ae525425393e72b225574c3584f70d863ed4a3795ab0a92406cb0998031e6d68b67da933f345963d67da91d51321580ea37803903c20c6cb66524d931e51bc4ca898d03c260dc0958155244a4932b56cfb528de5ab4b015871a39e61c2975cd1d25d54cb6a0b97b72eca621a7edcfdb265a4ccc8e05757a8de3ed48ea898b01361be44a48f5926e20c6cb8e90632de60c1ca4a881d2eae63d2b01c41f2c05474eafb8b13259a4b3c61591972462332c7da91cf27665e9c68e91d3102257843b3946f28aa17b438b896d3562452cac287f729a21a9c35a8cb70ff2419c8d594172aa262cc49b91452dae13bc6d594832cd65a7c9f0977f30fe3494c558fcb26426aec81080792c562e6c95b598581f2044ccc25741a9725f4ca0b97412f3643da7a0c079064a032ab2dd65b1e8256a2c1bc98d025660da93ec6c309ee49f2968d41725a163166928f6ca5d74bacc6291cf358543866848d1d21c1427e960909f2f9d3ed67da8994b2ab56e44c752759736263481792c124e943dead996169da339947684fb59f6a43dccd0898c9f6b26447da8993131e) (ReplayFast.packedGroup 6 0x405e18d97ef202e3e949a9802f226a607cc009716ad7b5e2c998898a9cb3627cd388e5920465af2bc5d78b313d5a9eb53899731ce5a444c758e7932a639c6cb96a7132e091412595eb31ca484c7eb8bb105f608fcb0a8beb2fa2332c6d5989f00f2107cba88d4731ea3ed418b8c2b196e68dcd06989f196e68dcb538997048a092caf598e5242609344c7985f342a10ec21f97d1047e58546658dab00f2107cc7a82af062e30ac72a921f04225fd497282d51a3a3b0c75b96fd34fe3f244c88ec11fae2ec45f597511a8e07848a5898d1736427ca5e973d1e9267f478f8f6131513b060e28ec1211e18cc41e96ae9d835a9c4cb8245049657acc729213049a263c157989f062e01e420f821105aa3b0cc2f9a151d6e69fc09a94951f4e2ffc4c882d7087610fcc7a96fd1d823ed4a5f8d1d1caa5fd4bc691cf196e51547eb8bb105f65f4411f96151b56071484791bf313e68dcb0a8beb19965d446a38c2b007600e4c96908b252a26345cd86b316522c4cb6393d51ffa4ae493a8e8d2e8146fe8df8f4104ea6b2407d97b513196836d06941d131a2e6ca5e899117fe67cc9329ac91a3a48c4bfc8b132a12473c93a92c12fea3c02c73c99124263ed4a5f898b2d4e265c122824b2bd66394126898f2c2a627cc738ef11dd644ccc7758e793161b0c7da94bf2036639cc7191b50c6642ec4c6585fad4e265c122824b2bd6484c4c796151f6a17cca5f9132ad4f627c03c841f242663d4157831711ca5854b53809b30be0934122824b2fa2265441897c911ae64b4b27898d341a084416a8ec104e9617e4c892132ea20abcc4f96a701364ab44c788e51f6a5a44c2f881d0df25adcc99967f2272671c4ca883133a15a9e4c58991242647547da5905964e262cb6b99051eb5484e9098997335e263a909c249131e5a46157989f2d223e0c221834d24265a9cd178e92ad2356e4c4f8079055e0c6cba896912ea23ed420f82af313e0c6c4c88ff5132a2644c4f98e5205e026c9e9502f932a365cadc902e9feb3fd4d0e8303034a262c9c9939b21a23bdca3a5691931a5a440f0803931763924050949d2e3a4d2cc868f41131644d440e858d25a2533c4c858bbb13e01e4157831b3176078401c97511f3a393404f9917321a3d0484680d534a6262c36189909f3b62ecba88fb5132a627c01c81e12b7201e420f82af06363e74781933d13223eac107947505aa66c437d90b70f9e5d6c3b687970f26602c80d946b0e3644e48ac959130da4db2a35d46b0b7620f4895546bb1c662fc8df98e53591602ec5d8fb5132a52fc3b6901b0f261e5cc4f831b33620abc03c841f05aa2644ba8803903c2602ca358a3d0e3644e4bff915930da6394b569711343a54644c5546ba0365d44c7a8fb5313e0c6ca35989f0636026cc5f9681227663941f9924d02664fac919546b9316638c36184f728d618ccd299803289968bed178359048e393c724831b08863e0c8319723287243444c586fb2bde51ac4c8502f98562fac4c898e535922c4c96692cf28ee2e6c8178f1f2ff2680cc4f831b055e5d44184881d24f236ac8da883b26e65a0c5ff85ed1a8e63d47da8079083e3474c1491cf28aa64bca848ccb24625fd465b9361313e0c6c36180df2c5244f48c9536196525b1c9b08f01b1523c04ba05133b13e01e420f831b08863ed44fc85f50bda44cc80d9055131a3e9cb4896e7292a42dcc42803900f20284a4e971d288e3d04289898b226a16348f658859f3a5d6c1079884aeb73e7499e89912eb651d2c14c98b0d8658a4c14928d1fcd69b61ac83d9204669b44c65a2fb45e408cd1783d906b269b44c65a2f848e68bc2218f83132a17b446b83591d5e4344af782472bba3aac7278e49209a69d4cd797ef2b6a262c4cb89912dc64d141ea946b2c721b0c27b927d339a22e437591572fe63d2ad17c98d0786110cd1799af132d3b3e4c5899109ee1b0c76792d312924d7c37a86ef1e8a58a4c3d97e6ac7706940d391c4a51b5b8c31a8633251a58ecd164ef78df668b2bd8d4951e055d46ba88994a44b51bc01c964f244a5ec413c575192da5d44ada85190a4e14948ac91b5131a688c4b697510a4e14948ac91b5131a528c4c78ef7132e4dc4291898b219e5d442928ef7229e265a77bcfb511ca3bda8a7d7510a46262c4b685270a4a45648da898d131e5c74a3794a303c20c6c28c914f31ea4dc4a4a8f9d1e063eac7d09657025648948bc575197fe3f5c5d8898f1322528cba88beb12da3ed4a378e53302a26345ce983d007250446cb8f1f276634748e7947d297e0c6c589934326a232dc83b8c2b132e36acd1b969d2f4e4dc4a5c97d3292a4dac7da946f00720c6ca3e934326e252544089273226a5ca49b8949531ea51bc89a84a72696686c781997d1f414dae4c58b2927aa515404d971d26f64dac89390631e06575cb7797bf2d4a4f84692983525ea62acd5d527389ee1b0c9398f73a3d63dca781d33d1e054d46a37831b302a263401c8e53131e1c5c4b698f51f6a23949a8924d308263747d098791f4e6adac0acbff1fae2ec44c789910bda6054474896d0e2e17b4d58975117d63ed4a37876728fa204418d8b130fee32dc8cb87fd0ff230acac28f1f27664744aa896a10d4e5fe43e597d3355643e44c58b29290e1cec04d91d29ca7263c4c8896d1f6a51bc01a947d1022)))) (q (q (ReplayFast.packedGroup 6 0x4984c3898132f566a045d89a62a6e30ae415d997f26e2627ad1ac2b90576484cba8997f313e5b84593898f204a2e6c9b8d3713469604e90997511a8e57547e598131b2e502c97e597fb2fe58545f58c2b23362e74a5e92cf24625a9c68392131f6a473cac898e5313e40e44c5975106363474993898d0072026c59493952ff207846a3898f34865c74bb28d972c764f84ad995d51fee4dc483191c51dc246b281cd2132b2263947da91cf23362e744c6997f2c2a2fac61590392b2263944c7899124263ed4c4f975123aa265c04d919b131a5c749b8963b20c6471494c91aca0732c9cd218bb12f9e40e2ac8d2131f6a2654a5f989f233626340f089912b2253244c7831b0072585c04d91d5262a265c80d93b92d32143c38d9784ac2f2ec4a64959124263ed48e7919b173a2634cbf961517d630ac5939a432f9e40e6b0a8beb23362e74a5e92cf32fe26449098fb51b2e34748ea8dab2072585aa64d19b173a2634b0a8beb32fe30ac5949a431316484c7da91cf2992627c04d959124263ed44ca94bf2c2a2fac8cd8b9d297a4b3c4c6997f13225d44472911f131e44b46cb96172eae36a42e79a77277156469098fb5239e466c4c689912ea2627cac8898b013656bc7d395ab16263d9c6d48dab0df2263c9b8831b292a695cb3f4f679b2e5a9c683997f2c2a2fac615919b173a52f49679231272a5fe44c68b2934865d947b38bb1131e5044c4f898b28aa26545ff92132ea2351cc7a8fb535966b048249887203e620cca19608ab5f56449098fb5132a52fc8e78991203656bca64d19b131a36ac5948c2b32fe58545f58b9d297a4b3c9ca97f924625a9c6838d971762690cbe797651ece585c615997f2c2a2fac8cd8b9d297a4b3c9ca97f92d4e341cbb2899517fe484cba88d4731ea3ed4a649ac120925eac80f5943b28643f2ac8d2131f6a2654a5f989f233626340f098f52b2256d428785210a3a58a480d91591f5245e418d9a23292a472c4c75591932213dc36189f924263ed44ca94bf239e30accbf961517d6466c5ce94bd259e4e54bfc9231313e26340f08bff27665a9c6838ccb2ea2351cc7a978506361c6c65b95911e3200e46cb947116264d0c2f996e72036263cc689055306e597c98a97a723e25a8cc4180a128ae4cb47d08da933e74dc4bd85785932213dc40d86c324263ed44ca94bf239e30accbf961517d6466c5ce94bd259e4e54bfc9231313e26340f08bff2d4e341cba88d4731ea263c5d894112f0a17cc2fa901b2b22415478c965f33e6608c8f88b1331065d94c6896392336627c4c6809b2ebd58e68ab9639063600e4cbe924328de542ca2b9a0f22ad490e9218d9727ce5ecc7d996d71f466b04ae98dab310d5e164ca9213132213dc40d86c31f6a52fc8cd989f131a078434b95850c6618d4ac8978531c6129c2a8809b23d6636a8cdc9951322484cc4f85ed23361b0ca9598e5359246d4b4197e3107663bcb148a3d1dd6129c18d97850076206c27b8f731d7154ae8cd9213132a26447da952b162652fc7e7552ba33626449098fb5132a52fc7e791d5132e54acb0a8beb259a4b3c8b9997f17fe5d44615989f131e2ec49608b9b26e20c6c01c9343292a5bcc5939aa5258660746cb9616aa5745cc9098fb5239e3474b538d0732fe58545f58c2b259a4b3c91893952ff22ffc9d9899133fa5d947b392132ea2351c9f095d51f9640e497c8d972db945ce4ca899122e636aa81cd6a71a0e65fcb0a8beb18564b3c91893952ff25d947b38bff2072265490997511a8e63d4a955a6397fe2facd319904a337466c6cb9604a7734dc4b8e93b8a33726444ca9173132e466c5d8898f313e262c04d8b2924265d44be78b9b03c24dc401c971d0636418c8e2963b1dc20c1ab02c991132a45cc6d5997f2c2a2fac6158b2934664b3c91896a71a0e484c7da91cf1a3a4c9c8cd939517fe40e49d997511a8e63d4cfe96172a5754aca649604a3376394615997f2c2a2fac5949a33259e4e54bfc96a71a0e2ffc9d98991313e2ec4909899535922c4c8cd99fd2eca49e46d592312ea2351cc7a8fb51a3a473c99393e1203e5eacd6094c91b2e585a9dcd2132ea2627cd1191c4b2ff65fc9dc9213132a60f44c88fb5297e3f3a9dccb131762465acbfcb2917623ff28b9d89f24263ed48ea898b01360c6c41886f911ca5d442f688d722e6619c126997f34ae59fa97ed2fd27724b22d21c98f17625044d21512d8bea44b2bf1c5ed236a5a0cbf1883b0e3663ba75ccfb5297e262c2f68eb8ac2f484c7da91cf1a3a5a9c683961517d65d446a38c2b24623c7c99397f92b665d94b0b59f3a97a67cc6158991324a4c2a909d2131322263c68e95b917d63f5c5d88bff1cb2110c615989f239e408cbf796a7335e3e0c89b96e313c6069c68389971b56351c9989963069a262c593898d173613dcbb09a331ffa5f3c589926524624ecc93699fd2ff24c9cc82976535824f84aea8fcb2f56604c97e9891263e4c6cb3c98b52fb2519a909d213132559e6b3c997933d25132811c2490886627c8119a6d131a54e49cd94d327ae419272cc98f0492265472c99af132e0d34c4f9a712f16110c86895ef2d7a57744c88fb30d8652ec18d83032e4656d4b1c8f3528555af6998898a9cb35a9c72c8991313e69c4a5f96bd0d8613dc40d82b92e8e3ecc80b978b2661) (q (ReplayFast.packedGroup 6 0x396ca9290e1199656cc7df9417286e5edc81998592dae5754bbf960733023caca058dab25a6518aa4cc9910d865262a6bc9912122635a8cbcbb1232d3d164c989912b8e3ceece48f3b291142d64c886c3216a179c2f589910d864244c17881b1e8a13dca6b90aeadbb5b74977546f932a51bcc938990a8df51bc4c6991b132151bea37929f2a1e263cc038beb2ece2c445d89197294630acd018f1f2ff22ca44c8991b348657c4684941b2eca4384d239091350261646a395d51f962624c728b9d076e2654769906d2f760eacd3494f32ca22ffca0889930626092465b994b2d4a524466592c123de263ca08946f294630ac5d8950f253e262cc7283b713224244d2389951da641b4bdd8989075669a4a798249300e264c1899651206e652cb528bff1a8e3424c8d8b9d196e524466592c133aa5aa4ab486bf0d8a4c1cbba95d317d65d9c588919734063c7cbfc8b29348657c4a0d976521c26a04c2c95d51f9659648a193c1238e347495f964b1e1e365c7955491a8de092494f898b131e601c4c9831329466394d2389951da641b44c890912ca2239481b994b131252441db97bb075669a4a79956900964cdc9569537326e3e8405294211eb26384b3e5a81b00e342465b9a80a837263cc8d898d28222e746158bb1253e2ca45ff941ab237528cc729a47132a3b4cd34909120da5eecc33991aa947528ca37929f1316263cc038993062609244c683c3200a5c74b91904b31960d4495258cb931a51bc124900531964a7c4c59a47132a3b4c836980713260c4cb918f5521ca5cac42f885922b63bd4b9b54a3a8de4a7c4c59a470492601c4c9831329465c8c7aa915b2e0257644ca9a4711ca6982cf6d9ed2eca6162960cb1125826314b50929f1652262ca878beb2f825b5c97f9607262e62c294fd29f13215a9eb5394b6b1af5a9cc6b5603ad4e580a836d6a720d9528eb5394a2a7535a9ca515807ad4e601ace4d6a733916a4eb539a929e775a9c79d5337ad4e4cdc4cc4e5bad4e396acead6a733a95c26b539708a3df5a9c8f7582fad4e60ba77ad6a71de96986b539a6113314bbeb5392eea2b75a9c8ad51fdad4e47f2856d6a7215942beb5390aeaf775a9cbdd4f2bad4e3caaaafd6a72abd40deb539036b4d35a9cd345a25ad4e6892a92d6a72a49667eb53999eb24f5a9cc935463ad4e518aa48d6a729214396b5390e4b3375a9cccd5737ad4e5cda85ad6a721695caeb53972aaca35a9cb284f55ad4e3d52a44d6a729115266b5394989f7f5a9c7df5923ad4e648a8b0d6a722c1442eb53910aa1e35a9c87854a5ad4e5292cb3d6a732cd5d8eb539762a1235a9c84855d9ad4e5762ae3d6a72b8d4c1eb5393069da75a9c769533fad4e4cfab54d6a72d51599eb539666abb75a9caed5701ad4e5c0294fd6a71312143c94f96a72752691ac62d50f17d62c445d8919717fe4ecac3fd87f31895a9eb53989eb4872ec47fe898d173a690ac4fc991313e484cba8997f2dc2262c7da93b523aa265a9dad89f276a028475c97d132fe08840d29333013e5ec4b71898f07be484cba896e113161b0cada823f31ea4e4c40e945f1e6d4e4ec4f92132ea265fcb7098f5276a028475c81a52666027cbd8898b09ee4e4c4c786c32b6a47cc9a28eb924265d44cbf989f2dc23ed44c584f7276a56d4a1589e326666394a26873d2c414d169a2978732fa4f9c4c6545fa8be65f4a384eb9931e484c75c975132fe627cb70898b0d8608fc27b93b52b6a4cccc7291c1103a3ed418d8fdb204a484c75c89952ea265fcc4f96e1047e4ed499998e5238220747da8a25063663d49128ecf313e484cba8997f2dc2262c361823f1d7213dc9da95b5266663948e0881d1f6a0c6c7ed93932f021cf4b104ecf932e20c4767863521fd409681293932f021cf4b105025a4265d44cbf989f2dc226544c688d7047e4ed499998e5238220747da8a25132e20c4767863521fd3ae69da933324265d44cbf989f2dc2262c36195b52c2a2fac59398f518563ae44c68b9d204a263cd428ef11dd63bcc27898ef32fa690c88f99f327ce5cca88fcc2b2c2a2fac909975132fe627cb708b2734664b3c5ce90251e3e5fe4d0195f1132a365c6838d471f6a265c6d4911f196e4984cd095b325f25b74c3895d4b3e7627c04f80a133e54f9e01c93e734516a1690998f532fe627c18d823f132a26344c79225350a263c4c6899532fe08fcc4f831b242663d438d8715147a4894ab15a85932a484cba8997f313e5b84d4294bf1dde17d4c7154bf932a484c7da94bf1f3d3ae69099751313e65fcb708eb913294ed64ca8d07276a6394cbf823f313e0c6c909975113f20c2440e832d087610fc7da96e11316264436184f726e2473c858850f2c261524a5f8f0aa39f2c4c9098fb5313e65fcba891cf1a3a32dcd1b8c2b2c2a2facb708b2734664b3c78f97f929724c9cd1a8dab132e262c6a398f51f9e26345ce81e131b6365cad98bff276666cc93098712baa5b7497c97f5021e55127e7d213313e5d44cbf96e11d714dc6c4f997f24265d44b708b2717623ff2d1ad2131f6a627ccbf97512dc2262c8ea8990a76b341c4c792131f6a627ccbf9751297e32dcd1b831b276a473c68e96e1164e68ccb0a8beb259e262c6a38c2b13222ffc8ea89971b5668d49b88f1f276626345cd97f91f9e52e458993273366) (ReplayFast.packedGroup 4 0x47bc1ea83b71cc544f6a3783171322672403c94991316026c848982f132a47f4d1294a526f244f4ac2903f30ce429cad2503fa8de52644c899c91316026c848982f132a47f418b8079344a52949bc913d131e56144cb83d5207e235ca3794b521e214dc4c790e302a6429281fd46f2932262c9d499c913224244c17899523fa3d54b19809b344a52949bc831732aa01e489e869f0d7e332c5f58ffd18562ca4d1992cf24622ec45ff93b3207e4e54bfc95c71a125d9499f99d52d521b1498397751b56365c6a390e12b663474a2a8b132a1251dc7ad96a5173632dc7c097b92fb661fca5696dca1c751bc4c794b50a6e43c42dd860b1f92438c8524f5b962651dc7ad503f98565a8481f99fc9ffb2ca45d88ffcb3fb51bc7fe8c2b2d4267f4bd997cf17360784a895499b3925262c91d46f13221b0c848982f23fa648c7aa90ad33aa492c8ff97092bda3b4285ad30332462652a4cd499185642d458992cd32aa2fac9679197272a5fe45ff93b3340651bc4c894892b6a42d49d48f45062e655403c95ed1cca44f481e86b525a22e6cb538beb0a3a1484a6b8b130d86351c8488c2b305e2ffcb328f3b32ce3d548b099d52da23ad4684924b1f1e207406f8fff042209ac4ca8d971d062c9c46b96a52dd632dc66f97f51f4266cc0e194b924c2))) (q (ReplayFast.packedGroup 3 0x42444ca95db2abd571eae38993132a2644848982f3525571e4c895c72c062652ae3d46f13226724848982f132a47f47aa95c7062e52641088eb4a93351bcce48991212260bc4ca91fd1eaa4ea4a4c898b01366894a529379062e5b44caa8079227a415c06b80db1ffa02f4c8e97cb2cce4c0a7fed46f27520c5c4c899c932aa52644c5809b212260bc4ca91fd2b8e3d546cb8d4717d63ff46158b2934664b3cb199231272a5fe46848bff276644f407c96a52d425d9487095b3049262fcb688ccb28aa2c4ca3b8b9b20665b5c97f97b933da5754a37898b2752347469280f7283a51545948d471856263c5d890fd1eda) (q (ReplayFast.packedGroup 2 0x26cb66999b317e0c2499c8993087a59a4108807908465e32b0ac991132a0924b0155dbb3922654aed89932b8e2634b0a937b131558564c89091305e47f4b0a95db2ec6529480d946f132260bcccf8fc92122635c8fe97630d86264c03c83172b8e26340f098090d2e148485a898f32464facbfe55db9322) (ReplayFast.packedGroup 1 0x6724b0a89952bb6571c4c8898f28de580c4c68153078600e49479091275260bc8fe8f5528de262c361850f221615248ab4f55a8de3d5401c831b03c2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80000809000080040000000000000000010084020000460000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80000809000080040000000000000000010084020000460000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleBLeaf.s0 := TripleBLeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80000809000080040000000000000000010084020000460000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 54, 58, 77, 86, 91, 100, 174, 187, 204, 207, 215, 235] 0x80000809000080040000000000000000010084020000460000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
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
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
