import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1171bf)) (.fork (leaf 0xc217c2c851) (leaf 0x1298a2))) (.fork (.fork (leaf 0x6e0cc11813) (leaf 0x7c078)) (.fork (leaf 0x1ae2644b817) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x1360740d80b) (leaf 0x1ea394718a5)) (.fork (leaf 0x1fa1f43d83d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xbc5712e0)) (leaf 0x3a05c0b015229852028)))) (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1de37c6788f)) (.fork (leaf 0x108a0f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xfa1041e83b) (leaf 0x1d638c35863)) (.fork (leaf 0x1822844e899) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x1922a444809) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xd55a3246)) (leaf 0x1ee2e45b8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x1ce35c648c7)) (.fork (leaf 0xce18c23827) (leaf 0xf3de03be))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x13a2540e815)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e23bc738af)) (.fork (leaf 0x1021fc30841) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xc214427849) (leaf 0xc958b240)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1021e43a869) (leaf 0x10960b414))) (.fork (.fork (leaf 0x10ca17) (leaf 0xb155b2b4)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1fe3ec778df)) (.fork (leaf 0x1a626c49883) (leaf 0x13be704de))) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x12689c)) (leaf 0x1f62fc5d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(bitC h 30 1 5 (by decide))⟩,⟨(up h 48 [47, 44, 40] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 9] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 5, 77] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 62 [61, 30, 126] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(prev h 3 4 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 62] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 10 5 (by decide))⟩,(up h 91 [92, 89, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(prev h 19 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 64 [63, 48, 32] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 7 2 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(prev h 0 3 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 127 [125, 119, 111] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1aa334648c5)) (.fork (leaf 0xea1a432863) (leaf 0x12b826))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x6a0940a805)) (.fork (leaf 0x1722844c819) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1e23a4728a9)) (.fork (leaf 0xfe1ec2f83f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xc257d23c)) (leaf 0x3b05e0b015a2904602c)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x1ee1fc3c877) (leaf 0x103e00260))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x1722dc4c897)) (leaf 0x1c62cc558a3))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x2023f47d8dd)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13466127c))) (.fork (.fork (leaf 0xc216424819) (leaf 0xd9dac248)) (leaf 0x1822e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1d63346584b)) (.fork (leaf 0xf61bc35863) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1021f42083d)) (.fork (leaf 0x1ba2744a88d) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x12e23c44887) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0xd0599244)) (leaf 0x1722d452895)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c815) (leaf 0x10f1dd)) (.fork (leaf 0xfe1ec3583b) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x11b886)) (leaf 0x1ce2dc53827))) (.fork (.fork (.fork (leaf 0x2602c03803105c0b014010) (leaf 0x2023fc788c1)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x2b83703e05d0b41502601c) (leaf 0xe2dbe24e)) (leaf 0x1fe3045f8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(cycle h [2, 10, 18, 26] (by decide))⟩,⟨(up h 76 [80, 92, 12] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 5 2 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩,(up h 81 [85, 89, 113] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(cycle h [30, 32, 62, 64] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(inc h 9 2 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 76] (by decide)),(bitC h 45 1 1 (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 8, 56, 88] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 46 [45, 42, 38, 62, 14, 110] (by decide)),(inc h 14 4 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x2023045c841)) (.fork (leaf 0x380400610bc1702c020) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1201c02803)) (.fork (leaf 0x1b22644b889) (leaf 0x157ea854e)))) (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1de39c718c7)) (.fork (leaf 0x1fa1f43a83d) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0xbf57723a)) (leaf 0x1762b45582b)))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1101d1)) (.fork (leaf 0x1ea1e43a835) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x2782f03e03d0740d01601c) (leaf 0x15a29446885)) (.fork (leaf 0x1141a1) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x19a2b44688b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xd7da8248)) (leaf 0x1ee2dc59837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0x1d21e434829) (leaf 0xf5de43c6))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1422741081d)) (.fork (leaf 0x1ba2744d88d) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x400788ec1d034058070)) (.fork (leaf 0x10f183) (leaf 0x126e46274))) (.fork (.fork (leaf 0x107151) (leaf 0xccd92242)) (leaf 0x1171b3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1fa3746d89d)) (.fork (leaf 0x3e0400790ec1d034058) (leaf 0x1338b6))) (.fork (.fork (leaf 0x820f418821) (leaf 0xb4561234)) (leaf 0x16e2a453887))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x16a2744c895) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0xe05b924c)) (leaf 0x3e85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(up h 96 [92, 128, 32] (by decide))⟩,⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 62 [58, 30, 126] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(inc h 4 3 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(up h 58 [60, 26, 122] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 30 [29, 26, 22, 14, 62, 94] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 11 3 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 52 [60, 20, 116] (by decide)),(prev h 19 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩,⟨(bitC h 0 1 1 (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(inc h 8 2 (by decide))⟩,(bitC h 24 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 16] (by decide)),(inc h 1 2 (by decide))⟩,(up h 83 [84, 91, 67] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(inc h 13 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x1ca33462885)) (.fork (leaf 0xde1a433863) (leaf 0xf15db3b4))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x15e23c1780f)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1d638c658ab)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xc5d84306)) (leaf 0x17e2bc5588f)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x108177) (leaf 0x106e06262))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1a2334648c5)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0x1521a418829) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x1a22444788d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xdbdb035e)) (leaf 0x1722d454899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfa1b43284d) (leaf 0xfa5ed25c))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xfa1b42e84d)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x15226444885) (leaf 0x12c6514a0))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xd2d9e33a)) (leaf 0x1ea2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d639471863)) (.fork (leaf 0x10317b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x18a13424845) (leaf 0xba56d2d8)) (leaf 0x1d22a453829))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x5d03a)) (.fork (leaf 0x13225c49887) (leaf 0x14685c))) (.fork (.fork (leaf 0x1be1842f857) (leaf 0xe5dc4386)) (leaf 0x17e2ec5b83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(up h 98 [102, 114, 66] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 18 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 6 2 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 52, 84] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 72 [71, 70, 104] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [90, 84, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 21 2 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [38, 46, 54, 62] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(prev h 35 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 9 7 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(prev h 2 7 (by decide))⟩,(up h 84 [83, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(prev h 15 3 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1822fc50841)) (.fork (leaf 0x1021842e821) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x13225c4a889) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x7606c0980b) (leaf 0x1ee3a4738e3)) (.fork (leaf 0xfa1d43683d) (leaf 0x1368bc))) (.fork (.fork (leaf 0xd214424845) (leaf 0x11d80a)) (leaf 0x1762b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1e234466851)) (.fork (leaf 0x1ea1f43c875) (leaf 0xfddf425e))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x2023fc4087f)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x158900)))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x15623c4688b) (leaf 0x13065927a))) (.fork (.fork (leaf 0xf21842c857) (leaf 0xd65a5246)) (leaf 0x17e2dc59837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5204404805) (leaf 0x1ce32463847)) (.fork (leaf 0xf21a432849) (leaf 0xf4de23c2))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x14226410819)) (.fork (leaf 0x1ba2844e89b) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x820840c811) (leaf 0x1fe3c47786f)) (.fork (leaf 0x1021e430841) (leaf 0x124e42274))) (.fork (.fork (leaf 0xc214424811) (leaf 0xcb58f240)) (leaf 0x1762dc59833)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1b634c6589b)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1821041f83d) (leaf 0xb355f2bc)) (leaf 0x1ca2d452885))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1fe3ec5f87f)) (.fork (leaf 0x16a2644a893) (leaf 0x142854))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xdf5b724c)) (leaf 0x1762cc5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 96 [95, 80, 32] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [9, 5, 29] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 62 [58, 54, 30] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 52] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 58 [60, 62, 122] (by decide)),(inc h 22 2 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(pinD h 63 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(inc h 10 7 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 8, 20] (by decide)),(up h 99 [100, 115, 35] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 19 5 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 8, 32] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 64 [60, 48, 32] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 8] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 96] (by decide)),(prev h 0 7 (by decide))⟩,(up h 82 [90, 66, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 127 [125, 95, 63] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 13 4 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x1ca354648c5)) (.fork (leaf 0xea19431845) (leaf 0xf05d93b0))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x11e22c0780b)) (.fork (leaf 0x17627c4e89b) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1fe1fc3b83f) (leaf 0x11e635270))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xc3d802fe)) (leaf 0x3b05e0b015a2a85202c)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x1ea35469895)) (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x105603262))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x1722dc5a8b3)) (leaf 0x15229451885))) (.fork (.fork (.fork (leaf 0x1520a412809) (leaf 0x2023f47a8dd)) (.fork (leaf 0x13e2444780f) (leaf 0x13f84e))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xdadae24a)) (leaf 0x1822e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1ba3346588d)) (.fork (leaf 0xf61ac3182b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xc216428849)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1181f5)) (.fork (leaf 0x15222443885) (leaf 0x13c848))) (.fork (.fork (leaf 0xba15429845) (leaf 0xd1d9c336)) (leaf 0x1ea2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0xb85692d0)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0x10b131) (leaf 0x54028)) (.fork (leaf 0x111195) (leaf 0x1458da))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x128820)) (leaf 0x1fe3045f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(prev h 18 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 63 [59, 31, 127] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(prev h 5 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 82 [81, 84, 66] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 84] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 71 [72, 79, 7] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 12 2 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(bitC h 57 1 5 (by decide))⟩,⟨(up h 68 [67, 66, 84] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(prev h 9 5 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 111 [109, 127, 47] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(prev h 2 3 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 5 (by decide)),(filled h 19 (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 95 [96, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x400608be1782e050040)) (.fork (leaf 0x1c619c32863) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x9211404805)) (.fork (leaf 0x1b22844c895) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1e23a4738c9)) (.fork (leaf 0xfe1ec3b85f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xc157b2f4)) (leaf 0x3543a85d0ae1562884502a)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1aa34c49853)) (.fork (leaf 0x108175) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x10813d) (leaf 0x1d232454889)) (.fork (leaf 0x1c62cc528a3) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0x1141fb)) (.fork (leaf 0x15a27446885) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xd8daa248)) (leaf 0x3d85f0b816e2c84b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a408809) (leaf 0x3a06c0d019231862088)) (.fork (leaf 0x10c169) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1422744a81d) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x400788ee1d83a068070)) (.fork (leaf 0x3105209411021441004) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xced96242)) (leaf 0x16a2cc52895)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x1fa3746689d)) (.fork (leaf 0xfe1f43d83b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x18210418821) (leaf 0xb5d642c6)) (leaf 0x1ce2a453827))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x16a2744a885) (leaf 0x145e84286))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x12781e)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(prev h 4 7 (by decide))⟩,(low h 85 [87, 81, 93, 69, 117, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 105 [106, 73, 41] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 11 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 20, 36] (by decide)),(low h 100 [99, 98, 104, 108, 116, 68] (by decide))⟩,⟨(bitC h 51 0 5 (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 8 6 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(prev h 1 5 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1131c5)) (.fork (leaf 0xee1bc33863) (leaf 0x12c828))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1a624c29813)) (.fork (leaf 0x17626c4981b) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1e23bc758af)) (.fork (leaf 0x1021fc3e861) (leaf 0x139842))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xc7d8830e)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xf21dc3a869) (leaf 0x108609264))) (.fork (.fork (leaf 0x27c2f82003f0740d81701e) (leaf 0x119802)) (leaf 0x16a2a452885))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x1a626c4a893) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xdcdb2362)) (leaf 0x17e2ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1be3446788f)) (.fork (leaf 0xfe1bc3582f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1021e430859)) (.fork (leaf 0x14227c4e899) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x112a23)) (.fork (leaf 0x15226448889) (leaf 0x12d6534a4))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xd45a1246)) (leaf 0x3d05e0b816a2c84a034)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x1d638c51863)) (.fork (leaf 0xfa1ec3a83d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xaa13422805) (leaf 0xbb56f238)) (leaf 0x1d22a444829))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x64048)) (.fork (leaf 0x16e2644b887) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x2bc3783f05f0b41582701e) (leaf 0xe75c738c)) (leaf 0x37c3f8600bf16c2b84f03e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 64 [63, 62, 48] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(inc h 25 2 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 15, 95] (by decide)),(pinD h 0 0 (by decide))⟩,(up h 82 [84, 90, 66] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(prev h 12 6 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [44, 48, 60, 64] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(prev h 35 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 10 3 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 62 [61, 58, 30] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(inc h 3 2 (by decide))⟩,(up h 84 [68, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 47 [45, 43, 39, 63, 15, 111] (by decide)),(prev h 15 6 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1822fc5c8a1)) (.fork (leaf 0xc217c28821) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x103133) (leaf 0x2702e03c04005006)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1fa2043e85d) (leaf 0x11562326a))) (.fork (.fork (leaf 0x103145) (leaf 0xbd5732e4)) (leaf 0x3a05c0b015229852088)))) (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e2344678c9)) (.fork (leaf 0xfa1e43a855) (leaf 0x12f82e))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1021f43c875)) (.fork (leaf 0x1822844c891) (leaf 0x18c711620)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1fa3ec758db)) (.fork (leaf 0x113189) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xd5da4246)) (leaf 0x1ee2e45b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x1ae32463847)) (.fork (leaf 0xf21a433829) (leaf 0xf45e13c0))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x16e25c1b817)) (.fork (leaf 0x1422744d895) (leaf 0x1706d95b0)))) (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x1021f43c841) (leaf 0x13a844))) (.fork (.fork (leaf 0xc214426811) (leaf 0xca58d240)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1f637c6d8d3)) (.fork (leaf 0xf21d434859) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x820fc1e821) (leaf 0xb255d2b8)) (leaf 0x1ca2b452885))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x1fe3ec7787f)) (.fork (leaf 0x1a62cc49883) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xdedb624c)) (leaf 0x1762cc5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 96 [95, 92, 80] (by decide))⟩,⟨(up h 48 [47, 40, 16] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(bitC h 24 0 1 (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 62 [64, 46, 126] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(prev h 3 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩,⟨(up h 80 [76, 72, 96] (by decide)),(prev h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(bitC h 3 1 3 (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 10 6 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(up h 99 [100, 107, 35] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 19 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [11, 27, 75, 91] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(up h 119 [120, 127, 103] (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 60 [58, 52, 44] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 16] (by decide)),(prev h 0 5 (by decide))⟩,(up h 82 [86, 66, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(up h 127 [125, 119, 63] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 13 3 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x19a32462885)) (.fork (leaf 0xda19431845) (leaf 0xefdd8256))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xb21240c809)) (.fork (leaf 0x1b22e44c819) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1e23a4648a9)) (.fork (leaf 0xfe1dc3783f) (leaf 0x1388c0))) (.fork (.fork (leaf 0xda1442684b) (leaf 0xc357f2fc)) (leaf 0x3b05e0b015a2a84602c)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ba35469895)) (.fork (leaf 0xf21dc2b837) (leaf 0x1318b2))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x1722d4548a5)) (leaf 0x15a2a4528a3))) (.fork (.fork (.fork (leaf 0x1520c414825) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1b21842c819) (leaf 0x12581a)) (leaf 0x1722dc5a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1131cb)) (.fork (leaf 0xde1ac3182b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xda19426845)) (.fork (leaf 0x1ba2744a81d) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14e23c43883) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xd159b244)) (leaf 0x1722d452835)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x1151dd)) (.fork (leaf 0x1f61fc3d83b) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0xb7d68236)) (leaf 0x1101a7))) (.fork (.fork (.fork (leaf 0x106131) (leaf 0x42004)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x10315d) (leaf 0xe3dc024e)) (leaf 0x1fe3045f8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(up h 98 [100, 102, 66] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 18 2 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩,⟨(up h 76 [92, 108, 12] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(prev h 5 4 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(cycle h [82, 84, 90, 92] (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 84] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 44 [48, 12, 108] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(bitC h 36 1 3 (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 9 4 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(inc h 2 2 (by decide))⟩,(bitC h 18 1 1 (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 2 (by decide)),(filled h 1 (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 1 (by decide)),(inc h 14 6 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x400608bc1702c050040)) (.fork (leaf 0x380400610bc1702c050) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x10a20c02803)) (.fork (leaf 0x1b22644b819) (leaf 0x15b6af55c)))) (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1fa1f42e83d) (leaf 0x13783e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xc057923a)) (leaf 0x1762ac5182b)))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ae35469853)) (.fork (leaf 0xfa1d42a835) (leaf 0x1308b0))) (.fork (.fork (leaf 0x10213d) (leaf 0x16a2944a885)) (.fork (leaf 0x1c629c528a3) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0x10f1fb)) (.fork (leaf 0x15a2744888d) (leaf 0x13e84c))) (.fork (.fork (leaf 0xf21842c855) (leaf 0xd85a9248)) (leaf 0x3d85f0b816e2984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x3a0680c918c31044048)) (.fork (leaf 0x105169) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1c628c31823)) (.fork (leaf 0x1422744a88d) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3105209411822042804) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x10c151) (leaf 0xcdd94242)) (leaf 0x1ea2e45a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x1ba3546689d)) (.fork (leaf 0xfe1f43d86b) (leaf 0x10c611420))) (.fork (.fork (leaf 0x1821041e821) (leaf 0xb4d622c2)) (leaf 0x16e2a453827))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x16a2644a885) (leaf 0x1438d6))) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0xe0dba24c)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 76 [75, 108, 12] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 62 [46, 30, 126] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 4 5 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(inc h 11 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(bitC h 51 0 2 (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(bitC h 39 0 5 (by decide)),(inc h 8 4 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(prev h 26 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 96] (by decide)),(prev h 1 3 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(inc h 13 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x19a31442845)) (.fork (leaf 0xd219c31847) (leaf 0xf1ddc3b6))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x3205c0a813)) (.fork (leaf 0x1b62744d81b) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xc6d8630a)) (leaf 0x1de2fc5788f)))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x1ee35c698c7)) (.fork (leaf 0x10c177) (leaf 0x132834))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x2023fc788ef)) (leaf 0x1ca2b4548a5))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x340580a012223044010) (leaf 0x140850))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xdc5b1360)) (leaf 0x3703e05c8b61682a04c038))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x10c16d) (leaf 0xfadee3da))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ae34c2b853)) (.fork (leaf 0x1be2844f88f) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3ec3e07b8f21cc3585b076)) (.fork (leaf 0x1922a444885) (leaf 0x12ce524a2))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x123896)) (leaf 0x3d05e0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1d639c71863)) (.fork (leaf 0x10817b) (leaf 0x1358ba))) (.fork (.fork (leaf 0xca12422805) (leaf 0x11c888)) (leaf 0x1722a452829))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x43)) (.fork (leaf 0x13225c49817) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0xe6dc6250)) (leaf 0x1fe2fc5b83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(up h 98 [102, 66, 34] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(prev h 18 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(prev h 6 4 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 12 5 (by decide))⟩,(low h 92 [91, 90, 84, 76, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(bitC h 53 0 5 (by decide)),(prev h 21 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 123 [124, 121, 115, 107, 91, 59] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(prev h 35 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 84 [82, 92, 20] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x2023045c8a1)) (.fork (leaf 0x380400610bc16028020) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x1422644b889) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1d239c718a7)) (.fork (leaf 0xfa1d42e83d) (leaf 0x11762726c))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0xbe57523a)) (leaf 0x1762b45588b)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1e234464851)) (.fork (leaf 0xf21d432835) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xfa1041e81d) (leaf 0x19231444885)) (.fork (leaf 0x1101a1) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x15626c4788b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x124898)) (leaf 0x16e2cc53837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x1d232462889)) (.fork (leaf 0xd219424829) (leaf 0xf55e33c4))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ba2744d895) (leaf 0x173ee05be)))) (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x2023c4778e9)) (.fork (leaf 0x14621441803) (leaf 0x125e44274))) (.fork (.fork (leaf 0x2a03403805109c13024010) (leaf 0x121812)) (leaf 0x3643c85b0b416628849032)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x11a884)) (leaf 0x15229c51827))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x1fe3bc5f87f)) (.fork (leaf 0x16a25449885) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xfa1842e855) (leaf 0xdfdb824c)) (leaf 0x1f62ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 62 [58, 46, 30] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(inc h 4 1 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(up h 104 [100, 120, 40] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 14, 62] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 52 [50, 36, 20] (by decide)),(prev h 19 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 56, 8, 104] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(up h 127 [119, 95, 63] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(inc h 13 5 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x19231442845)) (.fork (leaf 0xca18c22825) (leaf 0xf0dda3b2))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x12223c0880f)) (.fork (leaf 0x13a26c4981b) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1de3ac718ab)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xc4581300)) (leaf 0x3b05e0b015a2a85208c)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1be3646b8d3)) (.fork (leaf 0x105177) (leaf 0x105e04262))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x1822fc5c8b7)) (leaf 0x15a29451885))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x2023f46e87d)) (.fork (leaf 0x19e23c4380f) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xdb5af35c)) (leaf 0x1822e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x1ba3446688d)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x19a32c2684b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x19226444887) (leaf 0x12be50278))) (.fork (.fork (leaf 0xba15429815) (leaf 0xd259d338)) (leaf 0x16a2944a835)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x116a2b)) (.fork (leaf 0x10117b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xca13424845) (leaf 0xb956b2d4)) (leaf 0x15229c52829))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x5a034)) (.fork (leaf 0x115195) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0xe55c3250)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(up h 98 [100, 66, 34] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 18 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 5 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(cycle h [91, 92, 95, 96] (by decide))⟩,(up h 82 [81, 86, 66] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 126 [128, 110, 62] (by decide))⟩,⟨(up h 71 [67, 103, 7] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(prev h 12 3 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 68 [67, 76, 100] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(prev h 9 6 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(conC h 10 (by decide))⟩,⟨(bitC h 60 0 0 (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 2 5 (by decide))⟩,(up h 84 [83, 82, 20] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(filled h 25 (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(inc h 15 2 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1c619431823) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x3a05406805)) (.fork (leaf 0x1722844c889) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1d239c648a9)) (.fork (leaf 0x1fe1fc3d877) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1961342580b) (leaf 0x11e88c)) (leaf 0x1131ab)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ae34c49853)) (.fork (leaf 0xfe1e43b857) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1422744c895)) (.fork (leaf 0x1c62ac538a3) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xd20c414827) (leaf 0x1181fb)) (.fork (leaf 0x19a2b446885) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xd95ab248)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1b63346584b)) (.fork (leaf 0xda1ac3184b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0xfe1dc1f837)) (.fork (leaf 0x1422744681d) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x122814)) (leaf 0x1ea2d459895)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fa3744e85d)) (.fork (leaf 0xfa1ec3583b) (leaf 0x10d613424))) (.fork (.fork (leaf 0x18220420821) (leaf 0xb6d662ca)) (leaf 0x1ce2dc578a7))) (.fork (.fork (.fork (leaf 0x820c414811) (leaf 0x2023fc7e8f1)) (.fork (leaf 0x1aa2d44e895) (leaf 0x144858))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xe1dbc24e)) (leaf 0x1fe3045f8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [50, 17, 113] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(pinD h 5 1 (by decide))⟩,(bitC h 20 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 52] (by decide)),(bitC h 60 1 5 (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 11 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 110 [126, 78, 46] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 32 [16, 64, 96] (by decide)),(prev h 1 7 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 8] (by decide)),(up h 128 [127, 126, 120] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 14 2 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0x1ce33c648c7)) (.fork (leaf 0xee19c31847) (leaf 0xf35df258))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1322540c815)) (.fork (leaf 0x17626c4581b) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x1021fc3c861) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x120810)) (leaf 0x16e2d459833)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1b235464899)) (.fork (leaf 0x1021e43b859) (leaf 0x108e0a412))) (.fork (.fork (leaf 0x10413f) (leaf 0xb0559232)) (leaf 0x1ca2a452885))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x1a62cc4a893) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xdd5b3364)) (leaf 0x17e2ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0880f) (leaf 0x1de33c6588f)) (.fork (leaf 0x1de1fc37867) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1ca38c32863)) (.fork (leaf 0x1822844f899) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x1922a44c889) (leaf 0x12de544a6))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0xd4da2246)) (leaf 0x2f05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1d2394718a5)) (.fork (leaf 0x1fa1f43d86d) (leaf 0x11462126a))) (.fork (.fork (leaf 0xca15422805) (leaf 0xbbd702de)) (leaf 0x3a05c0b015229844028))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x73)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1478de))) (.fork (.fork (leaf 0x10aa13) (leaf 0xe7dc838e)) (leaf 0x1101bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 19 2 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 64 [63, 60, 48] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 108 [106, 100, 76] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 25 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(inc h 0 1 (by decide))⟩,(up h 82 [84, 66, 114] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 12 7 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 39, 71] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 55 [51, 63, 119] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(prev h 35 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(inc h 10 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 62 [61, 54, 126] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 2] (by decide)),(prev h 3 3 (by decide))⟩,(low h 84 [83, 88, 92, 68, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 15 7 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x118a2f)) (.fork (leaf 0xc217c2c821) (leaf 0xe8dca252))) (.fork (.fork (leaf 0x2642c83903a0680cc11012) (leaf 0x7f07e)) (.fork (leaf 0x16e25c49817) (leaf 0x153ea053e)))) (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1fa2043e875) (leaf 0x114e22442))) (.fork (.fork (leaf 0x2883103205409812022842) (leaf 0xbcd722e2)) (leaf 0x2e0580a914c29044028)))) (.fork (.fork (.fork (.fork (leaf 0xa20440780d) (leaf 0x1e2344678cd)) (.fork (leaf 0xfa1e43a865) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xf21d434865)) (.fork (leaf 0x1822844e821) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x3103205409812022443008) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xd55a3344)) (leaf 0x1722dc59837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x1ae32463887)) (.fork (leaf 0xf21a433849) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x13225c0c817)) (.fork (leaf 0x11519b) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1e23bc7386f)) (.fork (leaf 0x1021f43c861) (leaf 0x12363f272))) (.fork (.fork (leaf 0xc214426849) (leaf 0xc9d8c240)) (leaf 0x1762d459833)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1021e43a859) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x820fc1e831) (leaf 0xb1d5c2b6)) (leaf 0x16a2b452825))) (.fork (.fork (.fork (leaf 0x760ac1180b) (leaf 0x1fe3ec778bf)) (.fork (leaf 0x1a62cc4d893) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xde5b524c)) (leaf 0x1f62fc5d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(conC h 11 (by decide))⟩,⟨(up h 48 [47, 44, 16] (by decide)),(inc h 16 2 (by decide))⟩⟩,⟨⟨(low h 25 [26, 29, 17, 9, 57, 89] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(prev h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 62 [64, 58, 126] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 50, 98] (by decide)),(prev h 3 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 6, 40] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [50, 52, 58, 60] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(low h 68 [67, 72, 76, 84, 100, 4] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 10 5 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(up h 99 [100, 107, 67] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 119 [120, 115, 55] (by decide))⟩,⟨(up h 64 [62, 60, 48] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 24] (by decide)),(prev h 0 4 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 5] (by decide)),(up h 127 [125, 119, 95] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 13 2 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09404805) (leaf 0x1ca334648c5)) (.fork (leaf 0xd219431825) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x11e21c07807)) (.fork (leaf 0x1b22844c819) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1d2394648a9)) (.fork (leaf 0xfe1dc3785f) (leaf 0x138840))) (.fork (.fork (leaf 0xa213425845) (leaf 0xc2d7e23c)) (leaf 0x3b05e0ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x1ba354698c5)) (.fork (leaf 0xf21dc33837) (leaf 0x131832))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x1822e450899)) (leaf 0x1c62ac51883))) (.fork (.fork (.fork (leaf 0xd20c414825) (leaf 0x2023f47d87d)) (.fork (leaf 0x15a2744680d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xf21842c819) (leaf 0xd9dac356)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x3943a86d0ce1963084504a)) (.fork (leaf 0xde1ac3184b) (leaf 0xf85e93d0))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0xa213424845)) (.fork (leaf 0x13a2544681d) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x1fa3d45a875)) (.fork (leaf 0x18e23c44887) (leaf 0x129e4c496))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xd0d9a244)) (leaf 0x1ea2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x1141dd)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x10e615266))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0xb7567236)) (leaf 0x34c3985b0ae14e28843026))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x2023f4788c1)) (.fork (leaf 0x3283505a09c13025449014) (leaf 0x14968b288))) (.fork (.fork (leaf 0x10215d) (leaf 0xe35bf24e)) (leaf 0x1822fc5b83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 18, 34] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(inc h 5 3 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(cycle h [76, 80, 92, 96] (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 52] (by decide)),(up h 126 [125, 128, 62] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(prev h 11 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(low h 101 [103, 97, 109, 117, 69, 37] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 20 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(up h 122 [126, 90, 58] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(prev h 34 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 9 3 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(inc h 2 1 (by decide))⟩,(low h 83 [81, 87, 91, 67, 115, 19] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(low h 74 [73, 76, 78, 90, 106, 10] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x20230450841)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xec5d1254))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x2a04c02803)) (.fork (leaf 0x13225c44819) (leaf 0x15aeae55a)))) (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1de39c718a7)) (.fork (leaf 0x1fa1f43683d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0xbfd7823a)) (leaf 0x1d62b45582b)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x1131d1)) (.fork (leaf 0xfa1d432835) (leaf 0x1005f925e))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x19a31446885)) (.fork (leaf 0x1151a1) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x10ea1b)) (.fork (leaf 0x15a24446885) (leaf 0x13165b4b4))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xd7da834e)) (leaf 0x3d85f0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0x2d03a0380690cc19024028) (leaf 0x12d82a))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x10218420821)) (.fork (leaf 0x13a26c4681d) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x400788ee1d834058070)) (.fork (leaf 0x18a25446885) (leaf 0x13b846))) (.fork (.fork (leaf 0x109151) (leaf 0xcd593242)) (leaf 0x1722d459895)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1821041e831) (leaf 0xb45612c0)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x1aa2744c895) (leaf 0x143856))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xe05b9370)) (leaf 0x3e85f0bc1762a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(up h 96 [80, 128, 32] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 17 2 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩,⟨(up h 76 [75, 68, 12] (by decide)),(prev h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 62 [54, 30, 126] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(inc h 4 4 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(bitC h 39 1 3 (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(bitC h 15 1 4 (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(conC h 6 (by decide))⟩,⟨(up h 70 [72, 66, 86] (by decide)),(prev h 36 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 11 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(low h 52 [51, 50, 56, 36, 20, 116] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [16, 32, 48, 64] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩,⟨(up h 66 [70, 74, 98] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(inc h 8 3 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 96] (by decide)),(prev h 1 2 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 13 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x1ca33462845)) (.fork (leaf 0xee1a433863) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x19e23c2780f)) (.fork (leaf 0x1762744d81b) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x11f63746c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xc6585308)) (leaf 0x1de2bc5588f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x1be35c69897)) (.fork (leaf 0x10a177) (leaf 0x107607262))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1e23a4688c9)) (leaf 0x15a2a452885))) (.fork (.fork (.fork (leaf 0x1521a414809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x14224447889) (leaf 0x13866927e))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xdc5b124a)) (leaf 0x1822e454899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x2d83b03e0700da1a83202c) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1aa34c2a853)) (.fork (leaf 0x14227c4d88f) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x19226444885) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xea15429815) (leaf 0x123816)) (leaf 0x3d05e0b816a2904a034)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ca38c51863)) (.fork (leaf 0x104a07) (leaf 0x13583a))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x11c808)) (leaf 0x1d22e4548a5))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x60040)) (.fork (leaf 0x16e2644b893) (leaf 0x1468dc))) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0xe65c5250)) (leaf 0x1fe2fc5d83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(prev h 31 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 6 3 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩,(up h 82 [84, 86, 66] (by decide))⟩⟩,⟨⟨⟨(up h 20 [4, 52, 84] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [96, 84, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 22, 118] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 84 [82, 92, 116] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x2023045f841)) (.fork (leaf 0x380400610b816028020) (leaf 0xeadce252))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x790da1ac35061092)) (.fork (leaf 0x1b22644b895) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1d239c718c7)) (.fork (leaf 0x1fa1f43a86d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x11d88a)) (leaf 0x15a2ac5182b)))) (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1e234464891)) (.fork (leaf 0xf21d432855) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xfa1041e835) (leaf 0x15229444885)) (.fork (leaf 0x3403805089e13826048020) (leaf 0x18ff182b0)))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x15623c45883) (leaf 0x1306594b0))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xd65a5348)) (leaf 0x1ee2dc598a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x19231c43847)) (.fork (leaf 0xf21a432829) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x13a26c4a88d) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xc20840c811) (leaf 0x114a27)) (.fork (leaf 0x11621441803) (leaf 0x125643274))) (.fork (.fork (leaf 0x1a218428849) (leaf 0xcbd90240)) (leaf 0x3643c85d0b616628849032)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x1f636c6989b)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x820fc18821) (leaf 0x11a804)) (leaf 0x16e2a4538a3))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0b01580a) (leaf 0x1fe3bc6f8bf)) (.fork (leaf 0x16a2744a893) (leaf 0x1428d4))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xdf5b736c)) (leaf 0x1f62ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 96 [95, 128, 32] (by decide))⟩,⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(up h 104 [100, 120, 72] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 62] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,⟨(low h 80 [79, 78, 76, 72, 112, 16] (by decide)),(inc h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 36 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 10 7 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(up h 99 [100, 67, 35] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 8, 48] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 65 [66, 69, 1] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 104] (by decide)),(inc h 7 7 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 16] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 29, 5, 53, 85] (by decide)),(up h 127 [119, 111, 95] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 13 4 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x1ca32462885)) (.fork (leaf 0xea19431825) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xba1340e80d)) (.fork (leaf 0x1762744d893) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1de3ac718cb)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x11e635468))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xc458123c)) (leaf 0x2f0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x104177) (leaf 0x105603404))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x17e2ec5b8b3)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x1521a414825) (leaf 0x2023f47a87d)) (.fork (leaf 0x19e2444780f) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xdb5af24a)) (leaf 0x1722dc54899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x1a23346288d)) (.fork (leaf 0xd618c2582b) (leaf 0xf95eb3d4))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xf21a42c849)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x15226444887) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xd259d244)) (leaf 0x1ea2d452895)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x2f43e83e07b0e41a82d03a) (leaf 0x110619268))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xb8d6a2d2)) (leaf 0x1d22a4538a5))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x5602c)) (.fork (leaf 0x114195) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x1288a0)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(up h 98 [100, 114, 66] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(prev h 31 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 5 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(prev h 24 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 52, 84] (by decide)),(up h 126 [128, 122, 62] (by decide))⟩,⟨(up h 71 [72, 103, 7] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [91, 84, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(prev h 20 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 9 6 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(up h 111 [107, 127, 47] (by decide))⟩,⟨(low h 61 [62, 57, 53, 45, 29, 125] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 2 4 (by decide))⟩,(up h 84 [83, 82, 116] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(filled h 21 (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x400608be1782e058040)) (.fork (leaf 0x1c61ac32863) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x11221404805)) (.fork (leaf 0x1422644a819) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1e23a4738a9)) (.fork (leaf 0xfe1ec3b83f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x11e80c)) (leaf 0x10f1ab)))) (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x1b635c69853)) (.fork (leaf 0xfe1e43b867) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1c629451883) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1161fb)) (.fork (leaf 0x19a27446885) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xb215424819) (leaf 0xd8daa352)) (leaf 0x3d85f0b816e2c853036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x1d633c668cb)) (.fork (leaf 0xde1b435863) (leaf 0xf75e73cc))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ba2844e88d) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x3105208c11021441004) (leaf 0x128e4a492))) (.fork (.fork (leaf 0x1a615429813) (leaf 0xcf597242)) (leaf 0x1ea2d4598a5)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fa3746685d)) (.fork (leaf 0x1f61fc3e87b) (leaf 0x10d613266))) (.fork (.fork (leaf 0x18220420831) (leaf 0xb65652c8)) (leaf 0x16e29c51827))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x13a25442815) (leaf 0x146685286))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x12789e)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 76 [74, 80, 12] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(pinD h 5 0 (by decide))⟩,(bitC h 20 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(prev h 11 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 20 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(prev h 34 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(inc h 8 7 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 110 [102, 126, 46] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 64, 96] (by decide)),(prev h 1 6 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x1ae33c648c7)) (.fork (leaf 0xde19c31827) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x420740c815)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1e23bc7586f)) (.fork (leaf 0x1021fc3e841) (leaf 0x12163b272))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xc8589310)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x1b235c64899)) (.fork (leaf 0xf21dc3a859) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x10113f) (leaf 0x119882)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x1a625449883) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xdd5b324a)) (leaf 0x1f62fc5d8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x1de3446788f)) (.fork (leaf 0x1de1fc3786b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1021fc3085f)) (.fork (leaf 0x1822844f89d) (leaf 0x188f0a612)))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x1181f7)) (.fork (leaf 0x19226448889) (leaf 0x12de54278))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xd45a1340)) (leaf 0x3d05e0b816a2c852034)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x1fa1f43d875) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x18a13422805) (leaf 0xbbd70238)) (leaf 0x3a05c0b015229044028))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x6604c)) (.fork (leaf 0x1ae2644b887) (leaf 0x14785e))) (.fork (.fork (leaf 0x10915f) (leaf 0xe7dc8250)) (leaf 0x37c3f8600bf1742b84f03e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 119 [120, 117, 55] (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(up h 108 [107, 100, 76] (by decide))⟩,⟨(up h 60 [59, 58, 44] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 0 (by decide)),(pinD h 0 1 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 12 7 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 55 [53, 63, 119] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [47, 48, 63, 64] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 68 [72, 76, 100] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(prev h 10 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 3 3 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(inc h 15 7 (by decide))⟩,(low h 95 [96, 93, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1822fc5c841)) (.fork (leaf 0x1021842e859) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x108133) (leaf 0x670ae13c24045086)) (.fork (leaf 0x1422644b895) (leaf 0x1546a1540)))) (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1fa2043e83d) (leaf 0x115623444))) (.fork (.fork (leaf 0x107145) (leaf 0xbdd742e6)) (leaf 0x1762bc568ab)))) (.fork (.fork (.fork (.fork (leaf 0xa20c40880f) (leaf 0x1e2344668c9)) (.fork (leaf 0xfa1e43a835) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1021fc3c877)) (.fork (leaf 0x1822844c821) (leaf 0x158880)))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x13623c4688b) (leaf 0x12fe584ae))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xd5da4346)) (leaf 0x17e2dc598a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3204404805) (leaf 0x1ce32463887)) (.fork (leaf 0xd219c24829) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0xc216410819)) (.fork (leaf 0x1422744d88d) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1fe3c4778af)) (.fork (leaf 0x1021f430841) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xcad8e240)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x1f636c698cb)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xb2d5e2ba)) (leaf 0x15a29442825))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x13a2644a893) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xdedb636a)) (leaf 0x1f62ec598ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 96 [95, 92, 32] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(bitC h 24 0 3 (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(prev h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 62 [64, 30, 126] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(prev h 3 7 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 24, 40] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [59, 60, 63, 64] (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(pinD h 63 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(prev h 36 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 10 6 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 8, 12] (by decide)),(up h 99 [100, 115, 67] (by decide))⟩,⟨(up h 52 [51, 36, 20] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(cycle h [12, 16, 44, 48] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 119 [120, 127, 87] (by decide))⟩,⟨(up h 64 [62, 48, 32] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(prev h 0 6 (by decide))⟩,(up h 82 [86, 66, 18] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 13 3 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x19a32462845)) (.fork (leaf 0xda19431825) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1322240c809)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1e23a454869)) (.fork (leaf 0xfe1dc2f83f) (leaf 0x11de34270))) (.fork (.fork (leaf 0xda14426845) (leaf 0xc3d8023c)) (leaf 0x3b0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x1ea354698c5)) (.fork (leaf 0x1ee1e43b837) (leaf 0x104e02262))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x1722dc548a7)) (leaf 0x16a2a4528a3))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fa3ec6e87d)) (.fork (leaf 0x11318d) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xf216424819) (leaf 0x12589a)) (leaf 0x1822e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ba344668cb)) (.fork (leaf 0xf61ac3184b) (leaf 0xf8dea3d2))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x19231c24847)) (.fork (leaf 0x1ba2744681d) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x3e83e07a8f21c83505a074)) (.fork (leaf 0x18e29c47887) (leaf 0x12a64d498))) (.fork (.fork (leaf 0xb215429815) (leaf 0xd1d9c244)) (leaf 0x1ea2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x1181dd)) (.fork (leaf 0xf61ac2d83b) (leaf 0x134838))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xb8569236)) (leaf 0x1722a4538a5))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0x4e01c)) (.fork (leaf 0x10e195) (leaf 0x14585a))) (.fork (.fork (leaf 0x10c15d) (leaf 0xe45c124e)) (leaf 0x1fe3045f89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 116 [120, 84, 52] (by decide))⟩,⟨(up h 63 [59, 47, 31] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 5 5 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(inc h 24 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(cycle h [83, 84, 91, 92] (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 126 [125, 110, 62] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(prev h 20 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(low h 122 [121, 124, 114, 106, 90, 58] (by decide))⟩,⟨(up h 67 [71, 83, 99] (by decide)),(prev h 34 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 9 5 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(bitC h 45 1 5 (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 2 3 (by decide))⟩,(up h 84 [83, 82, 92] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(filled h 13 (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(bitC h 45 0 5 (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x400608be1782c050040)) (.fork (leaf 0x2003085e0b816028020) (leaf 0xecdd23a2))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x3205404805)) (.fork (leaf 0x1422644a889) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1ce38c638a7)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x1378be))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0xc0d7a2f2)) (leaf 0x1d62ec5582b)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1b635469853)) (.fork (leaf 0x2e83d03e0750e41902a034) (leaf 0x1015fb260))) (.fork (.fork (leaf 0x10313d) (leaf 0x1722a44c889)) (.fork (leaf 0x1c62ac528a3) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x110a1f)) (.fork (leaf 0x19a2b44888d) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xd85a9350)) (leaf 0x3d85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x10a169) (leaf 0xf6de625a))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x15229c14827)) (.fork (leaf 0x1ba2844e895) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x400788ee1d83a058070)) (.fork (leaf 0x3105209411821441004) (leaf 0x128649276))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xce595242)) (leaf 0x1722d459835)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1fa3746a89d)) (.fork (leaf 0xfe1f43d85b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1822042083d) (leaf 0xb55632c4)) (leaf 0x15229c43827))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x1aa2d44c895) (leaf 0x145683286))) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0xe0dba372)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(prev h 17 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(prev h 4 6 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(low h 58 [57, 62, 50, 42, 26, 122] (by decide)),(inc h 23 2 (by decide))⟩⟩,⟨⟨(bitC h 29 0 1 (by decide)),(cycle h [68, 76, 84, 92] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 11 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(bitC h 51 0 4 (by decide)),(inc h 20 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 8 5 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 64, 96] (by decide)),(prev h 1 4 (by decide))⟩,(up h 83 [84, 67, 19] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(prev h 13 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x3883906a0cc19031461044)) (.fork (leaf 0xd219c31827) (leaf 0xf25dd3b8))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3a06c0a813)) (.fork (leaf 0x17627c4d81b) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1021fc3e879) (leaf 0x11fe3846e))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xc758730c)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ee35c69897)) (.fork (leaf 0x1021e43b875) (leaf 0x1328b4))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x2023fc7e8fb)) (leaf 0x15a2a452825))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x1a625c4a893) (leaf 0x1408d0))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xdcdb224a)) (leaf 0x1161b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c0380400680a) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfe1bc3584f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1b634c2d853)) (.fork (leaf 0x17e27c4d88f) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x10d1f7)) (.fork (leaf 0x15222442809) (leaf 0x12d653278))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xd3da0246)) (leaf 0x3d05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ce38c51863)) (.fork (leaf 0x1fa2043e87b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x18a12422805) (leaf 0xbad6e238)) (leaf 0x1d22e454829))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xc3)) (.fork (leaf 0x16e27c4c897) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0xe75c7250)) (leaf 0x37c3f85f8ba16c2b84f03e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(low h 98 [97, 100, 102, 106, 114, 34] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(prev h 18 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 64 [63, 62, 60] (by decide)),(prev h 31 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(cycle h [125, 126, 127, 128] (by decide))⟩,(up h 82 [84, 86, 18] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 12 6 (by decide))⟩,(bitC h 27 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 14, 22, 38, 70] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(bitC h 58 1 0 (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 10 2 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 62 [61, 64, 126] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 3 1 (by decide))⟩,(up h 84 [92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(inc h 15 6 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x1822e450841)) (.fork (leaf 0x380400610bc17028020) (leaf 0x12a824))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x1422644b819) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1fa1f43a85d) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0xbed7623a)) (leaf 0x1d62ec568ab)))) (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x3a0380688ce19832048050)) (.fork (leaf 0xf21d42a835) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x13a25446885)) (.fork (leaf 0x1121a1) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x24c2983303605c09c11006) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x15a2744688b) (leaf 0x130e5a4b2))) (.fork (.fork (leaf 0xb215c24819) (leaf 0xd75a7248)) (leaf 0x16e2cc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0xf21a424829) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x820f41081d)) (.fork (leaf 0x13a26c4a81d) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x1e23bc748d1)) (.fork (leaf 0x3043085109211421841802) (leaf 0x126645274))) (.fork (.fork (leaf 0x104151) (leaf 0x121892)) (leaf 0x10f1b3)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x133836))) (.fork (.fork (leaf 0x1821041f831) (leaf 0xb3d60234)) (leaf 0x16e2bc548a7))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x13a2644a885) (leaf 0x14267d284))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xdfdb836e)) (leaf 0x1762ac4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(up h 96 [92, 80, 32] (by decide))⟩,⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 76 [75, 80, 12] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(inc h 4 2 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(low h 104 [103, 102, 100, 112, 72, 40] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,⟨(bitC h 15 1 2 (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [17, 23, 27, 3, 51, 83] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 36 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(inc h 11 2 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 52 [60, 36, 20] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [14, 16, 30, 32] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(up h 120 [119, 116, 104] (by decide))⟩,⟨(low h 65 [67, 69, 73, 81, 97, 1] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(pinD h 8 1 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(inc h 1 1 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 13 5 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1ca354668c5)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xf15db256))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x13e23c0f80f)) (.fork (leaf 0x1762744d88b) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f63ac718ab)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x11ee3646a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xc4d82302)) (leaf 0x15e2ac5388f)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1b235c698c7)) (.fork (leaf 0x106a0b) (leaf 0x106605262))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1fe3dc5f8b7)) (leaf 0x16a29451885))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0x1fa3d46e87d)) (.fork (leaf 0x1422444788d) (leaf 0x13766727e))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xdbdb024a)) (leaf 0x1822e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a03405805) (leaf 0x1ba3346288d)) (.fork (leaf 0xfa1b43584d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xc21742884d)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1922a444887) (leaf 0x12c651278))) (.fork (.fork (leaf 0xea15429845) (leaf 0xd2d9e244)) (leaf 0x1ea2d452835)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x1ce39471863)) (.fork (leaf 0x102a03) (leaf 0x11161b268))) (.fork (.fork (leaf 0x9a12422805) (leaf 0xb9d6c2d6)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x5b036)) (.fork (leaf 0x117195) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xfe1842f857) (leaf 0xe5dc4250)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(prev h 31 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 5 7 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,(up h 82 [81, 90, 66] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩,⟨(up h 72 [71, 70, 80] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 38] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 68 [67, 84, 100] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 9 7 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(prev h 2 6 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(filled h 26 (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09402803) (leaf 0x400608be1782e0580a0)) (.fork (leaf 0x1c61ac31823) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x9a11406805)) (.fork (leaf 0x14226444819) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1e23a4728c9)) (.fork (leaf 0xfe1ec3785f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xc1d7c23c)) (leaf 0x15a2ac5288d)))) (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x1b634c49853)) (.fork (leaf 0xfe1e43b837) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1722d44c895)) (leaf 0x1c62cc538a3))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x2023f47d8f5)) (.fork (leaf 0x15a2344280d) (leaf 0x133e604be))) (.fork (.fork (leaf 0xf21842c849) (leaf 0xd95ab354)) (leaf 0x3d85f0b816e2c853096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d63346588b)) (.fork (leaf 0xda1ac3182b) (leaf 0xf7de83ce))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x820fc1e83b)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x11e22443883) (leaf 0x12964b494))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x122894)) (leaf 0x1ea2d459835)))) (.fork (.fork (.fork (.fork (leaf 0x1320640b809) (leaf 0x3b83806e8da1a83304e05c)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x10de14266))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x11b806)) (leaf 0x1ce2dc53887))) (.fork (.fork (.fork (leaf 0x2602c0380400620b816010) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x1aa2d44a885) (leaf 0x1448d8))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xe25bd24e)) (leaf 0x1822fc5d83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 18, 34] (by decide)),(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨(up h 49 [53, 17, 113] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 76 [80, 68, 12] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 5 1 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(prev h 11 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(prev h 20 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(cycle h [29, 30, 31, 32] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 67 [68, 65, 71] (by decide)),(prev h 34 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 76] (by decide)),(low h 110 [109, 112, 106, 102, 78, 46] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 83 [91, 67, 115] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 22, 32, 8, 56, 88] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x19e32463847)) (.fork (leaf 0xee19c31827) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x7a0d40e815)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1021fc3c841) (leaf 0x12263d272))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x120890)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x1be3746d8d3)) (.fork (leaf 0xf21dc34859) (leaf 0x10960b264))) (.fork (.fork (leaf 0x10613f) (leaf 0xb0d5a2b2)) (leaf 0x16a2b452885))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x1a626c4b893) (leaf 0x13be70280))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x12681c)) (leaf 0x1f62fc5d8ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1de33c6388f)) (.fork (leaf 0x1de1fc3784f) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ce38c33863)) (.fork (leaf 0x1422744c891) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x15226444809) (leaf 0x13d84a))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xd4da2342)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ea394718c5)) (.fork (leaf 0x1fa1f43d85d) (leaf 0x114621440))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0xbc571238)) (leaf 0x3a0580a914c29044028))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xf3)) (.fork (leaf 0x16e2644b817) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xc217c2e859) (leaf 0x129822)) (leaf 0x1161bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(up h 99 [100, 103, 35] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 64 [63, 60, 32] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 60 [59, 52, 44] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(prev h 0 2 (by decide))⟩,(up h 82 [86, 90, 66] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 55 [63, 39, 119] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 80 [78, 76, 72] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(prev h 10 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 62 [61, 46, 126] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(inc h 3 4 (by decide))⟩,(low h 84 [83, 82, 88, 68, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 44] (by decide)),(pinD h 16 0 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3a9e83d906f208641cc83b8eaf20da3e0c753907116d62bec5c28b11173e2c945c08b3716ce2d1c5ab507ba0f641b45ac507ba0f63abc5a4507ba0ee41ec59c5077a0e641dc5945073a0e6410c5895073a0de41cc580506fa08241bc573504195be41045705071a0e22e3283ed07d20da3abc83d9077208641cc5d08ba3171a3e0c5c28ea716d62d645a48b3916522c4c57f907195e6289c57a4ea7971a2d7451e8b5e9f072e345b98a4316e941f683e907720f641b4757904320de2e245c58b7316ea3e0c5898b2916722d245ac8b6b16da2d745ab8b47166e2c945888ea715ce2bec06d8af29d4f2b7c7538ae09f0741cc8378aff16022bd45738f8315c141f683e906d1d5e41ec83b904320e641bc8358b6f16e22d745ac8b4916722c9c5948b1b16262bfc5808af315d200845658ad0a0ef410c83b8b14a0872c248218b0aa0fb41b483e8b5aa0db2d348268b4ea0fb3abc83e8b4a9d5f2cf48228b3ea0fb41ec83e8b3aa0f741ec83b8b2b165a2c6c58a8b091d5e2c2a83ed07d20f62cba83ed07d20da2c6283ed07d20e22c1a83ed07d20ea2bc283ed07d20f22b7283ece9b1d322b2283dd06d20ee2c5a836d07120da2c12838d07520e22bba83ad07920ea2b6a83cce991d2e2b1a83bd06d20e62c0a836d07120da2bb2838d07520e22b6283ace971d2a2b12839d06d20de2baa836d07120da2b5a838ce951d262b0a837d06d20d62b52836ce931d222b02835ce911d1e2afa833d0671ca541a6728906793fa393a82ed05d1a85419682e8d40a0c7417469f5061a0ba34f282fcd3b20bb27d469c505b80122a040055059801229fc0055057801229f40055055800a29dc0035053800a29d40035051800a29cc003504f80122954005504d800a28e4003504b800228cc0015049800228c40015047800228bc0015045800228b40015043800228a400150418002288c001503f93fe27dc507503d93fa27d4506503b93ee27fc505503993ea27f450450379262002a81ac92f001540ce496800aa06324ac005502f9252002a816c917001540ae48a800aa053244c00550279222002a812c90f0015408e486800aa043242c005501f9212002a80ec9070015406e481800aa0332404005501791fe002a80ac8fd0015404e47d800aa023002c47c8008a01f002c47b8008a01b002c47a8008a017002c4798008a013002c4788008a00f002c4778008a00b232c00350039192001a800c8c7000d3ffe46280069ffb230c0034ffb9182001a7fcc8bf000d3fde45b80069feb22d40034ff39166001a7f8c8b1000d3fbe45780069fdb22b40034feb9152001a7f4c8a7000d3f9e45280069fcb228c0034fe39142001a7f0c007113e00127efc007113a00127eec007113600127edc007113200127ecc007112e00127ebc007112a00127eac88100053f4e43f80029fa321f40014fcf90f6000a7e6c87900053f2e39a80029f931ccc0014fc78e62000a7e2c72f00053f0e351800a9f831a840054fbf8d3e002a7dec69d00153eee34d800a9f731a640054fb78d2e002a7dac69500153ece33b80029f6319d40014faf8ce6000a7d6c5c5000d3eae2e180069f5317040034fa78b7e001a7d2c5bd000d3e8e2dd80069f4316e40034f9f8b6e001a7cec5b300053e6e2d880029f3316bc0014f97800616b40004f95800616ac0004f93800616a40004f918b1a000a7c7c58b00053e362c480029f17161c0014f898ace000a7c3c56500053e162b180029f0715840014f818abe000a7bfc46b00113df623480089ef7119c0044f7988ca00227bbc46300113dd623080089ee7117c0044f7188ba00227b7c45b00113db622080089ed710fc0044f69887a00227b3c43b00113d9621c80089ec710dc0044f61886a00227afc43300113d7621880089eb710b40044f59885600227abc42900113d5621380089ea710940044f51884600227a7c42100113d36004841f00153d2e004841d00153d26004841b00153d1e004841900153d161dd80049e870ee40024f41876e001279fc3b500093cf61d980049e770ec40024f39875e001279bc3ad00093cd61d580049e670ea40024f31870a0012797c38300093cb61c080049e570dfc0024f2986fa0012793c37b00093c961bc80049e470ddc0024f2186e6001278fc37100093c761b780049e370db40024f1986d6001278bc36900093c561b380049e270d940024f1186c60012787c00506c2001a786c00506be001a785c00506ba001a784c00506b6001a783c00506b2001a782c00506ae001a781c33d00013c0619d80009dff0ce40004efd866e000277dc33500013be60ec80009def075c0004ef583aa0002779c1d300013bc60e880009ddf073c0004eed82ba0022775c15b00113ba60ac80089dcf055c0044ee582aa0022771c15300113b860a880089dbf04ec0004edd8272000276dc13700013b6609a80009daf04cc0004ed582620002769c09900093b4604b80049d9f02540024ecd81260012765c09100093b2604780049d8f02340024ec581160012761c08900093b0604380009d7f02140004ebd8106000275dc0010102000a75cc00100fe000a75bc00100fa000a75ac06b00013ace03480009d63019c0004eaf80ca0002756c06300013aae03080009d5300ec0004ea780720002752c03700013a8e01a80009d4300cc0004e9f8062) (ReplayFast.packedGroup 6 0x27aa8fcc0ad013a40e28fbc9ef0e6e1fc43cd51f5a296038a8f9c2a505360a9c50189f11302275a8f8ca0313021f744ef89d6a3df0c344fc51ed93ce19bc54d8670a3d724f449a903ea3d3121c2448772a3cf093c4f751e58c5218bc50351e385420b928cdc9e7233640ec315866ea2871b2c8a151e18b1e165450351df93d6168439051dda11202c43be51db904a15528ecc2810a76475e15082e2a3ab250c49d903ea3a71c3c3eb51d1855a0a848ce873713e1473e0db89e8a39b17643b951cb8e4227aa88ac9ef222a1e6a8e4c5d90d721df28e3c24d13dd47164f28a1f238700a44f251c191b226c285ac9fb13f2209c85a51b7a36e375a8dad1b51c4546fe8db8dd8a37b46dc6ed51bba36a38928dcc6310cd946de6e990531ba946d670f90591c414576387915ca35327bc15291a8a3670fac1e08410a3630a944f782a505420ab44f887370f3145ce8b98deaa35f45cc6f651ada2e637ba8d5cdfb07ee37f28d4c49f0499469e11389eca34b279c8cd903b0c5619aa8d1d057085d46867a29038a33f1f7440d519d8faa27c28cdc5cb0bba40ea8ccc25513dd465e828848506e946564f68487044d464e18989f8a32306e44f4518f8c66043c4f8518d93e61a0440a518b8c7e40ea8c4c72113d5461e18889f8a30b0e6c1c79038a3071f6c40d5181872e0e2c81c517f8fc2206a8bec72513d545ee4f587110e4945e636a818b13dd45de3408814a2eb27b40f590aca2e7379c82a8de8a2e327a42b886a90e0545be248916d92c627b28b5c91b12a145a64f9814d05bd459e2958f750a5d4596228892713d1458e89382230ee5458646788d52075457e4ea8a02a2bb1c2481f515b93da456639b877aa2af1cdc3bd515580e201b450251539d86452478d840aa2a33d9c81e514f8b3621c28a6c34b12a1452e027857713c94526206840b1e563ccc81c514793d2113c02d81b4a28b1044537840c9f3f3e7c81d4ff393de1e6c3ca873b1fe640ea88ad11522871b4c81f51418156279a89fc29b056242a289ec2e114be0b7a89dc57d0df544e6205913787aa0f444f385a113f544d636086ab207d44ce02591318162038a897c487092226e2896c6b50d4a40fa895c3d3081d44a626d898f1405449e36189eaa24b27c44c4863f0fa9448e84480ab0eed44862988a02a23f416481e511d872a0e2481c511b93d61c2c3558728a23308ac4f651178a5e280a88ac9ef0d961ce43cd511388a21322888c9f302862052887c145028e443640a89f2a21705144f95109862a27e2883ce8d1d3944167458e9ca097412c6d95103a09636c2880d04b1b5d43fe8258daca093412464950fda092324287dd049191d43e68248c8ca1ef412464550f5a092322283ed07d183d41d683a8c0aa1e741d460450f1a0ea301a877d075180943b683a8c02a08f411c5f250eba08e2f8a874d04717c1439e8238bdea1cb411c5ee507ba0f62f4a871d07b17a141de83b8bb4a1c341dc5d95073a0e62dfa86fd07316f9422e8458b62a1bb422c5b0506da0da2d4a86dd06d16a13abe7578b42a1b33abc5a0506fa0de2cca842d0851641435e8428b1ea087410c58750d5a0862c32820d04115c9434e8208ae2a0d741ac56950d1a0d62b42867ce8f157943364ff8990a19727fc4ba50c993fe259a863c9f710c543164fb8836a18727fc3a650c193fe1d2a85fc9f70a9d42f64fe84eaa17727f427450b993fa12a285bc9fd092d42d64fa8302a16727d418050b193ea0bfa857c9fd040542b611789eca15727940128a11004d42a640d89f2a14f00bc4f250a58e6e428c24f89eea1471cdc3a190a184a627ba84fc9ed213b1ac43b9509b93da0a9415089ef13e21cdc3bc5099837a27a284bc9f305120b8a791c40b1e46103a84ac0c901560e44074509393e218c44c487d0a1231b3436c903ea11f27e41778343061942364c089b49d4f27b4055822aa09736a48258daaa09332148248c86a0f741dc5dc907b1d4d421e06580cd13de40e43029051207541de8399077210d41ee83b907b170d41ce845907316c941de839907716d1422e5ae8b5f211302bc4f385db016a2792843cb8317322e6c7c18b7ca0e741cc8368b54a0e741cc7578b44a0e741bc8398b34a0df42148378b22a10b2c6c58e907fa0fe279c2d189eaa0ff01d44f2859f13d541f683a907d181941d65ff904f180141f683e907b20ee2fec5f4908320ea2e745c28b8716e62d9c06c8b5ca0eb411c83e906f20e63abc83b906d17f6420c5fe8be521022f445db907516462cd483f8b4516aa2da2841cbeb17d229245c6508197d62fa45df8a51178141fe83790731d5e41b45f58be9176e2ee45d28ba717322e0c83a8b23166a2d145aa8b6516ba2d7c088864513cd41d65d38ba517d62fa458d8b1d0226191c4f3507da08e41f45f3504797b2411c5ed507da0fa41dc83d8bd517ae2efc5e0907516ce2e1c7538bb720f32e945268ba69d4f3a9c5ce507597822efc5ae8a4116bd41ee83b907b16d941de83b906d16ad41de83b8eaf168d41de8399077166d41f6837907ca0e741bc8398b24a0df41bc8218b10a0df41bc820906b15f62bf45798af515ca2b445658a1b159941f683e907320ee41ec8368eaf177a3a9c5ce8bbb174e2e945928b37168e2d5c5b68b8716ce2da45ae8b5f16aa2d1459a8b2316362c7408a864b13cd)) (q (ReplayFast.packedGroup 6 0x28029cbc9eb20d61c947db937ca53b279c83f859d25394e3e844938ea72b234495753938af215ac503539191b226f29c7c76d02e6089a9c6d029207d4e2e05b9038a7130a6c17253879f7a40fa9c2c14d08154e0e4af8772a70318c48ce537f8e721df29bed033207d4dee4a8892123d54de650184d913e1427684e89eca65327b439d9328a45348a428e89d89f4b3e948ce537793d61acc2cc906aa6eb02ac0715373a0fe41aa9b8c0a520714dbe39b877ca6db18ac318903aa6d715644f25369a0fe16642d0920313c94d9e15387f513dd4d96500844f098d4d8e35b86b1234d4d867998f3f02554d7e4f489ed0f46456c380895f22854d764f28199033e00ba9adc4d70a5d438e50084c7099a459424f895112aa2ad4501507ba0fe49ea868c9e5004a284c015506b8e4227aa885c9e32215420e4f587090e51411e2e992aea087041c81c5085a2861e6a840d291140541c68388b94a0fb41f483ad075210241cc845906d1d5e41bc842904320822be4579904717ee2fa486f80dd16e542068409077208e2fdc8418b94a103411c5fc90eb17ee42045e65071a0e23e0c86f8b96a0e341c48208af9208642148378eaf20da422c7c18b78a083410483590cf15762ae48688acb142a2b32823d04720f643845d38ba521c62efc5268bc0a6b34d644f8935b13e6345c1518d14a6b34d645018d170fe634529adcd1724da34529accd1724d234529abcdc920a2372a9aad35513ce37cc1eb8df0a6ab37cc46e8df0a6a7385c82b8e18a6a338a48b28e26a69f38bc82d8e30a69739b4737934b269b262c4f8534b9cde48c473653499caa28048b78e56a633397472f9319268f48a45015319a63228029a2c1eb04554d0e1ea83d713694d067c78f87140d4cfe4f38127024628dc205840f1e463c5499ecf3f20714cee0158a1d00514ce66a288271a8d4cde6a98d55109620fc5035335802600345025333809606d2998c0c5018e2812997c6b10df54c1e1429306a65b027c0599290a513012c944532b93de3cac794824aa65317243bc53278f3227ba992c9f10c721d048ce5323a41627aa990c3cd0166465a981c9f10fb64c0a98fc04b24323cac919531da0aa40ea98dc73d03fe27ba98cce5d0942397a98bc6b10ef94c563be89eca62739fc7415311893e133a987d0332436254a986c0fd020e4472985c27f260d4c26140930793e21c3c4f55305a3a227ba981c73723394c0646c89b4a5ff28041d184c8a5fb280425184caa5f7258c28589b8a5f309dc4f852f79da240e296bc0ab25ad4bd64f9854905bd4bce0bc817514094bbe500854325dd4bc60bd81892079486e1a3921aa58f150c96352ef890e131a976c5f90f394bae5b985ff16e94ba62a48a00a5cf02fc1ba52e598421b5461152e3a2ca255a970ca1d024d4b7e4fd8875156221ca96ec3c3079e40e296dc10914094b661d092d780b6038a96ac55513c94b4e501922925914b461cf8a00a59f0c3c50c9108a2cb459450052cda0864212965ca0107461332964c9d714054b1e1cf840aa58b351441a8d46a5870fc41c38412a58307ac85652bf870e103295ec40f08160e4c94852b3a566254a953d2a725414aee4f881f501f609e295cc9f1250640e40fa8270a56f029405e9290a56b279c8fe8127017a4a0a959c34b256349044fc52af8be617f481d52ad80e602e48fe52ab870e0e4c94152a993b2280a953c9fb152621da952c9ed10361ee43be52a39406274c55789d8a54321d44fd529f93a6280a94ed1fd24cf02e44f2526da4da499a94dc9e90d6615d437d52999eba40f294bc9fb065e287c19952958fba1f844f881eb13dd4a4e05f80a725230fac1f79038a51f27bc3cd8aa10f254a3611689eca39b1ae48e651b38a7246ca945d26523024a2691980c901c94a1e4f680a122314a160a183d502514a0e07d810320714a064f787db0f421e6a93fc9f104e63b4413b527d830605dc81e527b8e4a1c848199134a46748640718a35246549e650087a1247e49de4f79275893e1322939c1eb03fe1df2938c9ed03d608b2937c85b10be281a936c2b10fbe27c2935c68107aa47f2934c2ad056a27cc933c7e313dd4996060809f01d9498e4f98541054a0b82930c04b2266038c4f690890ee9497e41d884323c9497645d88bd2075496e4f9814505120b7a92cc9e31361495e1df83eb08294956085918f2071494e1838481093149463f487e113de05dc0fd9198a49f05f40c08a04a49b0cc4532832e9eb327a47ac844b2321492e4f381251476049a924c9e50aba2a342ab52478096027c0735229a45225c44f7524593de07fc1295243865627ea920c9571566254a91fc3a3140148f64f687ad213948ee0c6903ca47319c44f35237940203240609039090a0e742665235813e48ce0599038a463260c2728a02a45f25f44dc522d865a27ea915d2271432429a914c4a71401489e4f28ec51d9e009a912c12d13cd488e4f28ec51d9e013c85352219e363ce47629038a43f0fbc88b521da3d64754890521b911227ea90cc0e5142e03a290bc3470819485612889eea427133454184c8a423249c907c4c9140148364f78ec71d860942905c6b10e41482613a89f0a40f27ec17c832aa40b41fc8e5520393f60d0c177832aa403280c152849f222d47fe4f3866f151e19b28fec12313cd47ee14189e70b32) (q (ReplayFast.packedGroup 6 0x4f7668293dea7c3340c9f053db9a024f829f1ccff27c54f2667e93e2a7e333ec9f851b799f24fc29f9ccf727e54f9667293e4a37f338c9f253e799c24f9a8deccdf27cd4fa666e93e8a2e7336c9f453f599b24fd29fbccd727e9436686c93f6a35f334c9fb50d999aa436465c51ad997a436686c8ca6a6ab436465550499906412287ecc8121f94f5663f90fca1f731f487d53d398f643ea87ccc7921f143de63b90f8a36b46d487b53fd98e643da86cd0d927f946d663a90d9a1b2315a8ddcc5b21b3436461e53519882436686c8c24a79f30a486cd0d9182543be86c8c16a1e72fd487950f197e643c29a7d34f21dd43b65f790eea1b34364876534fa1b22fc2875cbcf21d54f365e690eaa1d32f2c87450e7979243a29a4d34921cd43965e290e6a1b343648725349978e436686c8ba8a0e343645d65073a0e641c286fd0df20e1436686c8b8ea78b2e4c86cd0d916ed4b3686c8b7aa083410496651059d0e441298cce892209434e55c90d2a7872aec8695067a0ce4f0a834d0692631419e83393c4a0d341a49a453d1a7a24f329a9d353269d4f469e893cea6a74d4c9a853d1a7a246ea9a9d35323694f4670a93d0a6a7384c9a953d7a7ae4f4a9ecd3d927a94d5e9ab9354a7af4f5c8d653d9a7b246ba9abd35722e54f5e9eb8de4a7b34f646f15357a6ae37829ebd3d723794f669ec91bea6af4d5c8db53d79b8e4f5a9eccdc527b14d5e6e19356a7bf4f7c9e453e1a7c24f6a9f1d3e327b94fc69f893eea7e74fcc9ac5049a0924f2a87ed0fd27d543ee87d93eca1f343e49fc50f7a1ee4fea9fed3fd18e243d2876cbed21d943965e190e4a0df41bc84550d9a1b24372837d06f20d9436686c90daa0df41bc75750d9a1b22cc486b8af721a9434e86990cf159d4d36918934ca9af15f42c094d5a112038a883ce85220e3a0473f8e7d220a3a245448e86a76b08dc9da52a5a54a27ca9dbc6c5276d49ae343926aa50b4a144f3527ba4f627aa973d05125cd4a762d0929ca71309f49c45321872a4c829d6c5d12759534e9a289eca73f15f49cf51cda39a27b28e4d1c913d953468c189f2a227444c5005157a2ae27b2a67d0890bc9533684485e0a99742242f154c9a2ca114aa63d07f0b49531683f80769f033e044f4533ba67627929a0cfc52681530e2638a00a6c34d844f35229930648a2a60c22b13d9493692689faa427484c50054bf903627ca8ecd1d913e547168e290a6a2cf459c50154bda0aa0ef2a5dd04d013552e682d846ca96f09e44f854b584e627c2a59d04f02bd52c613789f0a95f092c4f754ad8a56280aa55c7d913e152a640c89f2a94f1ca44f554a58e4e27aaa51c72313d5528639289eaa93f20744f9549d902e27caa4dc7d113e152663e989f0a92f0c3c4fc5495898e2802a49c9d1140552464e78a02a91f19bc4f3548d804e2792a45c1bb13d152260da89e8a90f1e544f754858fae27c2a41c79313dd52063ce89eea8ff1e6c4f7547d8f2e27baa3dc77b13d951e63bc89eca8ef19ac4f350b9a77642e2a3ad05b1265421e0619086a8e7414c45c547190a627e2a37c52d140551b613889f0a8d714cc501546990ae27e2a33d0571209519611489eca8c70b844f9546185ce27caa2fc2e513e5517638089e8a8b71344500545989962802a2bc4cf1401515616f89f2a8a70b8c4f954518dfa27a2a27c70313d1513637d89e8a8971cac4f554498cda279aa23c66913cd51162ae89e4a887156c4f25441824e279aa1fc77513d950f63b989eca8771bfc4f454398252279aa1bc12b13cd50d619789faa86741441ba5431866227ea865d3bb219550be01689e4a85b00944f25045a08a16d2a15c85113f150a642a89f8a84f213c4fc5401a0665002a12c3470686254448f89f8a84707c43a489eea84327c47de8fbf0fad507e7a8903ca83b3f2449f8a06a83721c44fd541981623e1e02680e2a25348c489489f09f033e047c386fea82f248c48e903ea82b03040649038a8274144455541185360a94a07c9f11302280aa06cf331e764a5aa05c29b054a27c48468a02a81325144a38a06a80f24944a85405940214fca01c49f274550068149386a68f27a43d191430e014eee9dd9346a7ff27b42e887b1213d41068208af8a7fb325464b53fb992a32629fccc9519354fde6738ce8a7eb339c67553f39a12342a9f8cd091a194d669ac8d18a7df4d6468d5357a6ae37329aad3551be94d4e9a98e1aa6a34d44715534fa69e38ca9a4d3491cb14c6698c8e60a6974d2c73853ed992a32729f5cc95193d4fa66738ceca7cf339c67753e599ce33c29f1cd091a1d4f866848d10a7bf342468953dda6b234729edd3591a3d4f669ab8dcea7af4d5c6e853d5a6aa37da9e9d3551bf14f469a98e1ca79f4d4471653cda69e38d29e5cc9519414f269ac8d20a78f4d2c7395075a0ea30729e2d3491cb54f0e98c8e62a0fb41f461b513b93d21ec489d53c18e261c2c81f53bf82c205a481e53bd9e623c9407453bb894228029dcc47b08fa40f29dbc82b12094ed64f880c9047e4ece9418274a763279c1e4810302514ebe4469384a75b42242ec80e32757012c4f253a98efa27b29d3c9ed017a44629d2c6b913c93fb65018fed1fe227529d1c4cd14014e864f68ea7015608cc074539f8aea16044f2939d8152038a9cdc9e90dfa3ed437d5399898e) (ReplayFast.packedGroup 6 0x47ac4ac532ba4364caa894ca010a8644a434089e707aa2a8c3438ec513ca4b849028f4524d64cfcaa7908924360e248f484111e52278cac54ec593d628042a191290d02279c1ea8aa30d0e1754abb91e913f6278ca53906b20fe49aca20933f1e8a3b1490d9425261e44744a889530822407481f958725e5562ea2d916512a156268b294c2ab0f02f49d18f29207156164f489252275560e6fd95691bf952ce0b194b2ab0327a4a0b913aaaff167439051dba3b62792abed03f0e7e1c24a42557ba11202e4a1e51db8ae6476aabccfc1294d55de2ce91caaad323acab452f39f824c52a57cf3123313d4e22684472079468e71f89491c794cae8b28950a24f4b1c4fc5129a2521ac44f551298d02279c1ea8687225227a4893932b20ae28042a18483089627ac35f86ab13ca4b847a291a31ea652bc4f892f314062784abb54af8a860f5407d917b223a02ec8cb51a39e8a112c82b91a305fa278c8bd89f125e6280cabbd1eb0fba4b4ca2b52f3a5e64c34981931113dd4bce208851928b545ee07d9283223a1044794945aaae31044534840ea50b221c4fd52e18d02279c1ea868725c24a12995c9e90d02279c1ea8687265650e48fe8a0113d641fc34089e70d7e279403989fb22fa1b0435585431e8a449c1ea86850d0e19f48949571243655cc50184d509b227c4ab6917b226a416481e92f32aee52bc88e8ed11d9e52caa57c9ef093e150c7a284110a420fbca579039090a438aabbc4d913e2150c7a2868113ce0f54551868722524de49818737264a4c3431f80fd2a9241448cb92af20760bcc4b989f90f3e2464abad40112a94bce979927d1dfa27bc208930d260555ce4f091eb12a555c68be854307aa4b1c2058f2313f20e941ca8887250627c4ab6870d226a24644aa9027283a15b4a1555479db203c4aa352f39d5a4bcc93e80f7260627baa7ed4fd057955be8cf89f0a95f3b4476494aea5e701c4979903d030e05fc8aa556d8e1e45f2ab5c70f207d55a6474903aa6571a044f389eb0d7e27941ea8687143a51047a2954f0176028c36086ab13d22a8c8948a010a864474aa4841114060fc44f091eb253e55649bc87dd13de27c493e913f04d64cac2088f251e4e52baab3cf3d207155962f8903aaac7360442e8d7eaabf358c6af94e32abd55869488410aabf35dc6b98d8d1b124fecaaed3f91b7a36eca728eaf1c1a4372aadc4a5241d4de63ed87e126f1556626a84dd2aaf280caaac7dd13e1554e02889e4aaa33eb481d554f814602ec81c554d9e1a3c2c500911d2a9712949d15549a522551e88e8410aa8b28049de954387225162837cd6d1b0d4d3e6b68d82a35f35246ab50619a92356a9f9d3f320c1417e9f9905ea7eb32ec9fa51ada35a46ba9a4ccbb235d46d68da8ca8a7fb4ff465450ef987e31629a8cc3f18bd4d5660a8c26a1db305461650e5a1ca43b286cd0d9235b46b49aa91b5a36a46ee8dd9351279f4f3c8779349269d4ede48f93b6a50b1a049425349a0e24d229c4d38913e54106820906ea9d34104a745073a08241caa75d04129d5436682090d8a35b41048d65355a0824d528dad041236946ee82091baa6a341049a853cfa0824f3a877d04121dd4d3e820934ea69341049a452cda0824b329e2d041278941c68209070a9db4104a7650dfa082437aaa0c803133954fe401897aaa7b200c4b4553b9006239aa9cc8ed11c954de4768642aa6b23b42f6553391da1a4aa98c94b112554be4a58864aa5b252c41c552b92961c72a94c94b0b09549e4a585a6aa4b25e42f45523932e2652a90c99711c1547e4cb874eaa3b265c38d551b932e1542a8cc2c107cd545e1608354aa2b0b0422c5513858212d2a88c2c108e9543e1fe83faaa1b0ff41a9550b89020d42a84c48103cd541e24081ccaa0b12040c8550389020c1aa80c4af095953fe2578454a9fb13cc27854fb89e60f92a7cc4f3052d53de2798204a9eb13cc18254f3932625daa78c4ef09d953be27782baa0ef13bc06b5073a0e641daa75d073175d53b683994eca1bf437ca7554e9a1be53a2966d2cd17554f169e28baaa0df41bc5d554eda59a2ec2a75d3c5176153a68378bb0a0e341bc83853c7a78e39eaa73d3c71cf1419e7219066a0db391483650d79c8641b29e8d3d11c75437686e8e3aa7af4f5c86b508ba116435aa72d3d71c09412e6c9904aa1eb364c87a54e39b2243d2a70cd671af5537e6b28d7aa7bf359c6be505da0ba35429f5d3eb1aa14f969f293dea37f46fc9ef53dda7ca4f72a6ed1bf27b9536e6598ccaa9b332cc666504998d241229e6cc6b209141f683e8c50a1d741f462750e1a1c243aa83bd07727994b369668b90a0df41bc5c853c5a0de4f12867ce7d1d05434e56590d2a1ab2b3486953c395964f0a86dcacd27854d4e9a98e38a7b34f6486d50d7a7b2381a757d3d91c014d5e9ab8dfea1b74d5c701506fa0de2de2839d06f20e54b3683792cca78f39ac9e3534b9cd24d2a833ce4d20cd41b67259066a0d3392483453d19c224f4286ece0f27a14f5e6e093d6a11736fc9eb504b9b4e412a87acda52095440e6d19102a7f7368488151019b3e44029fccd9d220143fe6cd90fea7db366487f505d9a6e41729f5cd3520b941966999064a79734c483250639a5e418a9accd2d20c541866959060a7df34a4830505f9a4e417a9efcd0727bd)))) (q (q (ReplayFast.packedGroup 6 0x4bd2b3cc3a32cf159f648c891f207d59e64f9813f2c5627e492096792cba58542a493af12a2246448f9396acf7580c384870f12be59c2b3cc9f3027e59e42a483a301c606b4a4a916f136159e64f9813f25e93b5e4f589fb1dae02ac05489ed13ca1afcabf4ed793e604fc4f583a31dad3ab64f68167234d3b5e4f9962b13f227ec07480e300aa010402589e50b3a59dcb0a88d928724bd42a481db1dae3ab2b3bc9fb104a221ca0d5675926a4b4ab39cd45105a351ab38d03f23d624644ac566f923e20aca3352a393f2113c02d80e51e5e461ea4b8a63230d42c64fd89e5106a42c294fcd811afe0c7418b8a04acc7111481e562b80b658aa8facaa9287d58ee500963b074627cc09f91f50a92514a8fac9ed13d227ac358906b20fe529c09f91f5211202b4054809d13ca4ddcabf89fb2cc6258c4b0895f253e27bc3d193150e6e1cec39c89f105420a8cb308a0320a640ec4bf89b51ff24a8cb37937ca53f50444da96152655598e4f695f72cc642728fac13f2cba26c44da895f23e959beb37929eaafb55f44f8566fa04a457ab36c7a3268e4c5439c9668a3eb27a4a08966323e94cae2a4938526565252b35c4a5242959a648d8921207d599e61190911841599681291f6acc71e8c4f75661ac524a0ca20565fa0a64a0ab1dc9e913e604fc50080ab2c7627ac358906b2cba26c44da895f0ed247d42a49452a3eb27a4a08962713de59648a189f9289e0e9c8fa565da0fe5854b27565b8ede26c2b2cc9e90f464d1c8a196579532513ab1dc9f3027e2804b1d854928a559568b2964ca74346dc6dd93ef27f2352c6c58d591add421e30190869db74f0c2a690d2ac7702ac4f98a012c760b3476d849107464e82b29d2832c794bde4f595fd20d6477c91292f725394e864f491a72ac204fc07193992742452c8b2964d13dd558635b89ea9db727ccb1d8a0113620e8cb0a82cd1de627a4055813f01d2038c76d8ebf1d3e3ab44fd89b92ac2280c4c089f113d6594435b86b3215a27941328073025d5586b0a80ab13d6594435b9601215a123c7669560aca357f4835964f8cce47f2756d61511b250e48fe8411270a3ab477e8a04ac9b27a4a1d8aa72899592e410941aac9327c4856946d1dc6591e0e49645a23e4f02b21cf5d1ef240f2b20d1fd149a04bab1fcf31241d58f69128a2b287158ee4f9813f14021524a2a5373a6e647f297bcf3925ed58e635486bd2c6f40fc8f5891b12ad58d64f4944f289a24848a15633a3d6255ab18d03903ea4462b17c3a713f158b62ba914b13f258ae1d380e2ac530f1c1ed9038ac4f261c4be95d8ac4b504415395dca71b50849c656238746102aae8c0572ba158864439612a74b27a48a5804d274a5132b0fcd81063635fab0ed41501d1586e5b9860316e9582e31a960aac331f34a504f619ec240f2b0bc3bf2071585646e88db13ce584e1e989faac23424482d923aaabb41846ba8d8f27f646bc6b88d8b2ab9583eafe80732c1b1afc4f2560ba4aa18b4b04d0532075581e0b581672be241aa9dbd057276d4cce0b39332ac0b016c8c280e2ac0726044dc56018d6656fc9b155ff9ee250c2afed07f20d557eea2e95f9a802529aafbd411137157d60669038abe7279c84480b1288e57c62cc89e4abdf49549045367a6ce280aaf6c605263a40e2af2c6e12bc9426602080e51d4a4262af5cd81063235faaf4cf29242944c64f495cf28a227948a59130abcf37ec6fe83ed07e240e2af2c6db207d578e412941aabc30e8496b4efba45a490c75a8efb1409577e4c089b6abbb07c40f5919cabb738fc9dc8e3cabb3280caebc2a113e14b0e1d092c308260fb481c55d581d2289407655d38c6a18b481d55d180862812891d12301524e92ae7c9e928ba2a2ca2855cda0ae4ee2ae5d0f71959572686b94e6ab7727ec6cb95bb2b8f35141788d46ab8b27cc934854128a5570e4c389b8ab8327b439c86a728f556fe05889e4ab7b1b3c36891e4ab77352c9fd8d5f1b7a35cca728d8921ba4fe47068dbb1d5d4916851924513e156e61589244ab6f279cadad283287156ce2e889e6ab6327bc957903b0e8e5202ad7c7dd252a27c415890a0ab5b1c5c38a903eab570baca1952cfa59e27e2ac9d44d2736564aad4c9e70b32173ca2355a793f216642d089e513f65696028908eab4731549e08c52ab433b0c7989038ab3f0b64886559d81c2469aacdcaf300ba2bd2935cca326363292acace3f23aa38f2acccc23030a30828d0c0d3019e40e2970d21b12a148ee8bc923a9e7b3d9481e51e9a88e4e3c835556ba94e420cab55597974e04145d251298d02279c500912913da121cacb80ab234d565e343868113ce0f545008543225227b4243959723d23cf490d816b20d64b8483f83892341565e4f4912913da28042438aa32b2e5664aca857124d62792accc9eb225227b4500868113ce1acc4f280b92329565e4f489eb225227b4500848715461adcaca857124d62792acac9e90a8651348b2892513f20e7ca615593a03247aaac8c6ad0d8a47aaa7ed4fd217549ae34089e7240a02e4935558fa53a472aac6d27d238d4bce8a19450ab0f27ac38794a0a34344a44f6868113ce0f54343926b2882029405e91a0ab174a748354f3d8816103c79e911ca3d327b44f380a528723b44a6052e1882252548b289512746278428c8a029d8b) (ReplayFast.packedGroup 6 0x3d9c8505713a296012ca285711a6ce47dca40919d1fee4db2b87c5d12e1b1e94a3c570b93ce4db4a4757098686486ca13570793ba280aa7ed4fd056d5c163868707140d5c0e03983df23f9485e83f859d242e47f2b80d42323395bfe26b8516adfb505407351519ef24542b7dc9f129322aaca4d56f99052519ab7bc2f7104e27e2b7acd8110c235fab5bd6b70e6e27b2870c82128254d3e76b934eadbf28049b283992dbd56ce145828d2b6627b283cc8d120fb26244da542383ee508c4f850eba0ea43ac61d8c3920fa308452b8c22a0e759cc8398bc1177e41e48704ed79b2a3b5c6cb559b9bba0e946ef5075a0ea5bceb7989e52b3627a4608816f181d5bce4f58c110d8e303aacdcc0f2ac23042b39caf52ce627e4acd89e90b022bcab39caf500be2bca83ecc3320f94386a7590e0ab8f571cb3989f89fcb3f9c7f292d4ac9f41fcb2756f193d215c4359944caddf0e742479404addb0e7cb5f56eb8aea4b5277dc0c7018a505478e8efaadd329aca2b56d783de5b5ab73d6bf13f15b969ec93d11c123832b71c05b074203bab20d1192c825772b70cb7323422dd2b6fc38d2071499e359926726c55b766a282f71a8d4ece9d989f0adb74cec17b9412adb30e9ca4a56d781824852b6ac1c513e15b4e3ed881eada3038c0768f272d9f3b3481c56cda786152c86956cba1de4ff2a76c0b9234d437e86f8f8329d95b267649214ad8f26044f856c58afe15c4b61c9e52d830bbca165091a1225172916d22d14c650d27d1d4431f464b52b5fc34307a6102ab5ec57d13f15aee49e92c8ad732e9c31c8ba49f5752647d594849f533ea47d6919cad6f508c39b90acad675acc4f856b594024ef41c8920ead674574a425683a0fe50d27b2cf65214158be492962f2d055ac60f8875f22315abe25b820f21415ab635989e4a42f0f7c4fd5367a4d24d9a7f9c2f113f1544e8b2944ca5eb128c850569f82ca07b4a32563b93e62804b1d89e72d3e27ac97a961511b227ec0a6854907461044a29840b2d42486ca1289f912a2254c48c911326564e5c293916f0b32280cafb89b913ca25f4b3889ef226627b489a873924c14bd64f9814d140258ec4f389eb136245bc4da969f13e64bd42a483a32a2627b4b55949513ca45940d6921912a2038c90d9152aa270e8c4f9854903b6279cb0391332a2627944fc85991fe65aac920906b2d2a1b14ac893971406246490b8950ad57166435f906aaa2727ccb15908900b60e9c072844f13ce581c89989e50b324ddca3b906b2942464435f86c50d5a40d43e68ea5251a40fc4f881eb03e641644f795e5031e064ca8996ab0a7e475ab55d05928b23cc485c52f593e628040a692f4acc7112cb314ff393f6166cb3b569f93e60534b4f4fff9ffe26fc4e38ff2acaf27a4b2b945cad5350fc5529478ad4f5004a2e56a393ce16642ec9446acb34ee489051158f461cdc88a540b8886126c907569f93d227cc500969f0a92514ca058a032cb258541d193af0822149c9088950acb327cc50089e913d65a7c2a494532816280c15089f12d2227bc4d889b5130e59644f98a0113d227acb4f854928a6502c50182a113e226d44c389b122de5a444f796012106505c1d196a2a81728041d1940aad4b4db48ce54e59ac635dc6c693fb21ea36f4a72955f21ba352c70693ef1d5e46dc6dd93f727f232fc6c48cad1ae643dc6ae8c5d1aaa354c42495a2a71b504414d938ca8175a7c4f489f31402502cb0a8549275e24944a8540bad3e28044f989e913d626c44da940b22de25f44f785492d025a8cb2cc9ed12be1ac4b2c56a393d256fcb00964cad0345949cc569f940227cc4f489eb2c76279c4fc83a72d425a7c501853f2d22514c4f782a113e24ddc4d889b513ca45bc4c39680ad431524a10569f940227e41d389f313d227acb1d89e70a92514c9bb89b1136a502c4f2916f12fa27bcb40d41913da257c3589681268d5a768a980e4ac2f0f2cb0b542191b250844fd55d7a3ee575ab4dcd5514ce354ab4ccd4505f6351ab4bca6f0821485e9d7921707964a42b4ac0a1215a3b340745693a692417aadfd14b0aea56fc071569193e614fcb47c2a528a55a3614d9452acdb27b4b3689e8ad171a9c98a567fa9d62e9c5d286352cfd5a265d386331749572e8db8c5d2b964fdab43ccad197d572eae58cbead0b127481c5683a2ca4e62b40d165292950861a1967aab135624a1d565593d2469ca4a95612ca94e369c6942123e640ac81f567bac2a102a925cb7301962dd2b3cc823283559fe5c694e92cfe2dca76bcd8114da35fab3fcb8d29d253ac5ba8ba5231e421ab1dca01074658eab3ec70f0e1259f2b1dca012c7659fcb0a8ed713e659e405589ed13d604fcb0780a913ca1afc8358599013a02b4925967b2cc215249d7841112a23ca4889567b93d602ac4f680a913ca1afca539615013a02b44f9813f13e215249d784112cf64202925ca012c7659fcb0a8ed713e659e405589ed13d604fcb0780a913ca1afc835859924964a8c8fc8f3f0a921042b3fc3a313d659e405489e513e604fc05589ed0d7e3b5c056809d2cfe41ac2cc960f1362257c8b796812d0627c4b3085492746525479881ad01c95a0e4f989eb136245bc846956b1406246429f895128a64e8c2939216ad0304fc4fc92a326ca598429f89f1211a280ab3fc9f3027e)) (q (ReplayFast.packedGroup 6 0x53ac87390f12e6a27bc668924b22e641049e490e526b243b4be98d4d18ba357487b8d73195a363c65f93fb27ee4e84bc3584793ba26d2c22ca010a925f72bcac7ad0f465e527f7d4291fde509a88ad11513dd610e8b693a2b0430abcc105841a8de2974a35583f89c240f2c1ec44f073e5252c1dd83913e55dd64119774b0731eb48865339ad324ce44fd58378d021744a235819b032279ac1ad16d09f660ce9a689b8b0630e7c500516dae4a45b2c17d3bb28d560b63d4881eb057280c9349116b05327cc3d487e12951609e1cf89f8a6674ccc4f458259946508c652565393ce0a0cb294f9f81c63c9c07657af93de07acbd7558dab1a27ba7fbcff71f3e5202c11c9ed211202a4b06943cb043127c89057f1afe2279ac0fd0371b0160766b4969b235d606e81f97d11f725202c0cc2832b6d605e50183f50566445abfec9e7140a4554bfe5815a522445ac09c3f314096046baf92dd2fda103cc07c3eb223960364f792af28f9602e9a183ff269a445ac04d0ab286d601ea388ab1285542ae4f290ab285a52340248eb114095b2676896c8b00b41fc835572193da5c84bf44fa5919a26d2a51d07f29453e867d08fa4b00750dcc00c0fd20853dd67ba8f7729795ffe8ae94992956261c3a2903eaffb03e4a1b57fba2065e1c6dd97f9a7f2440476b8d84afef059c0b5957f13c95fd61a58950afe73ed47de94a6a0fb233483e57f1a86e292c8fe57ef930e5deabf6c41314f6102abf5d2af290d5fa69468a3f28c95f961f897e4afcf3efc81f57e587da55a48269038a56b279c14192b4afc727c44c09484a55b4ab44f3556f85120a0cab755e99e5657a2bf0d03f12fa26e2ad2d5a513f15f7e4f386812b515f7650083a32929453e4fd8825229d5f6e4a897d9ac424122bebcec92071426684c89e8afab4084809903eafa7310c6228c392b324d52be8d0191f6a40fa7fbd47f1fee52027c2d4271f0a51a28c2d415230a0392be7c9df2c055f3683f807320d61b144f257cb93ce47f491283dd25055f268a580e4af8f52547929456a70f4e1cb2b57c5a77608f4a3e516fa2de515abe1d4eb29d25eecb7057c1891e0e541e592e785f24b9aacdcf3b1e8248029ebcdbb1b724f5cacd57bf974e2e94b44925513e15ef6ad1977f223d5b2e8db93f119ea4d24bd396caaf772e9c8c78ba4af73382cbdbd3531c815ed64f290d50036436abd9cb7301862dd2bd8d0f12e695ebea0a92149e6f3cdc7999200af5b452c07157ab93da1ac4922947aaf530bec4f257a798aa1c4462951d784fa475abc3cdbd27ae3abcbc35793af263552bd2c5d320755e8e0fa90acaf435e44bc791812eb95e7e815912caf3b3b0cbcdcecb23895e668a5857513f20e84bcbd69d01c55e564f7814d24c55e4e4248d52af230efc1f5840eaf1f40e48c0978d8796102a862c9f913f60bc486254ed93da059ca76578b83da4282ae3c9ed0d7e1764bc08aa928795a66b4c95c713c95e260539038af0f383486e578584fa27c2bc1cc232bca30829d5c6c30d7e4eaca44539d80964e72bc0c9ed0d7e1764a1f577b93da5dec81f526b99463294935874313e15dfe62a8c532efb1c440e489f0aef744d439f947aaef3128ca2b51d3a6ce504414d957d23a627c2937c6cf0da249bc8a1565facbe40eabbbc961255d5dd6491895f28cd5dce6aa88451aa55dc6a9394c6aedf27bc39b9480aedb27c4b828989290a5bec3f5863b140d5dae1cf9364aed348ec6105387a89a529c491891d206a4e1abb3cfc5294d5d96a2f8a4f28c54c762fa931caec750049695761879e5cb494189612eb64ababa9d75324495d7e1c4975d87de1032badc9f10e6e4492bacca010712127490757578c5618c492e55f9abf24902baac3d323f95d4e1e79282aea35c9424389b0a3430a2413e89e720f227c2ab0d0892ac21db48d3574b8fb61f74ba5531d8c024c748d0574fa112174488c574d9d5a2792ba5ca03280a27baba4c7e113dd5d1e3ed87dd13de5d1624f8a02ae874224ab097418eda42b27d3cfa7288d5cfe4428a069f4f3e9c91c573da2c251228a8cee922a15cee1d0804d01d55ce6026941501dd5cde4fd888725be506c8018821207543ce05880eea093223420550d99302457ab3fc3eb08215b9690d840aab37566c71b96e4ace759ccb3f555d9c6e566caae555f9c6e566caaf54e5ab3638dca7255bb9c6e566cadd53d9ab364f62b79d6f32ce643628ddd6732de646ea9e7d6f32ce64f3a875d0eb20914f3687593cca08359cc82054e9ace653a2966d67325994f16b3993c4a0e359cc83850dface6437a876d6f321d941ce83990f2a9d759cca75508bab36422a9ebd59b27ad4f4671b93d0a6ab5bcc9aa50dd9c6e43729a9ce3726a53abeacd8eaea6af566c9ab51adade659cc8d651b5ace65bcc8da5735ade63062b99d6f3183541d683a8c34a9db53b44f65731a8f61f1ca535267a4ce5cbe35889eca71b4d9c8a1938d13dd5cb61eb83d513615cae44688872c26102a7d3cfa71ffa40eab94c49127764b2ab93c9ed0f461cdc8e4572589222802b91d0890bb2469ab90c6c702de27928a5d14b00ba27a2b8fd26914061f843ee89ef227e27c279ecf751e794a6e94d89e4ae3b2a5cadf571b80262812b8cc7b30f5a1e9c9d189ef01563a9cb8bc23b01d15c561a394252802254a7b3c9ef0946) (q (ReplayFast.packedGroup 6 0x5d16c0289e72a8e278c4a8921b2c424cfaafcc9e7260227ecaa38a010ede1d7c3b4828912be278cafc9744a5db5c244f3930113f6551c500876f0ebe1da4b92916520264bb4141828928ae5f1c4f889f32e8a408cab552bb94020e7ca4a52ed8ede60149769547260227ecb8491652e4a5f1cc44902320261dbcab589f0a5db4bb48b297251402515cbe39709260227ecaa3876f0ebe1da495d9745a776278cc0290a9311227c43ee9745250162264f392b52c520f6c0529652a5774bb48b297251402515c9dd97c720265c244f3930113f6551c3b7875f0ed26214409947f093e280cc0292bb269a50444c089f1256a07ac1e383db1e22482295dc9e7300a529c4f592d3203a474cb59956b27824aecb1492b4a5db4594b928a0128ae4eeca4a90132e12279caa3876f0ebe1da44f99097310a27ac976947f23a624641cf89f8a5db408c97694a72fe655ac81f89f1206a475c96989dd14054bb6a0094a6ae135c2498089fb0ede1da4b9292ed04fa27cc3409888a5db5c2498089fb2a8e1dbc3af87692e4a257cc4486810cfe19e44f9945323ae621414d8a0313d62804a53906b13ba163c97692e32482609ca4a52ed93de5024a0092ecb1132804aa383a32a2644ccb5589e4aa275f748b29547289a187ca895887910a50aab84c9f10ed25c94b8489f330d2278c854588393d258bc9a35885aa8e2024aa6d36728a5544e50083a32a2651344fc914b2f920d0c8a980e2ae135c943b4875f2e121dbc4af954d20d6191cc429547310640a4c4394531026255ac43c75f0ede257caa6988320565c943b4970920d6191cc429881294d620eb9287690ebe5c24500876f12be55348358647310a27c4841972912be27c4aa3988328a6204c94096332806280ac42c9f12a8e407c811901d3106514c940940323e1620e4f8936723ee50448ce554daad627c2b84d7250ed21dbc98089fb043208744f897092a9962064af89f126ce46744cf941112ae50048fb587f8e1a5c14a0e987d910a2552b84d547140261141d191652d5641ac4f2907f2f8241b407180ef285a429c30f862305f63b2cb849148aa9b1da4b9289f313c642a4c34c7dd0fb6280cbb1d40313dd4e064f88989270161d6324908ca6031dbc980987513e60a248ef89e6b0eb4c04500876f0ed261d4bb1853d14055d8e9c391df13cd4e1e4ef956eb0eb4c043b787692e4a27ac8e585a113ce278c14189f1051255bca688a03280627ba788d283207227c407e986d93021f748ce4f399e7241b4c368f1101c54c06b9287690ebe1dbc4b0895f260261d2ac5ca010712552a980d3012b16551c50093872ec627e4c3483a3292a44cc8b2868113ce278cbed5869aec627e4aa38a010746544e4f494952b7e544abb1ca01073e52548b2844f28ba278c4ab9401294d4e1eaa38a0113e6514c9b3938713f20e7ca0c9365292a4e8c8b293bb289a517430691b1264e280c14d941113ba5d8ca425387aa8e28049c3986913d20e8cadf5869aa8e514c500816713d6477cc3494a7046257f44f383cf110e4bdc91297c7071255341329165274627c44aa93bb22ba40a48fb538793e6551ca299367140227ac8ef9869294e57f44f383cf244a4e1cbfb8231110e4bdc13290532f8e0e24aa689f1224a459489995752b614e1e4f589e92cae51349c3902322ca5accbe39282b0eb1dbcc3a587ba24a40eac3cc9f1079e4d0c941934d241161de2938a02b0eb55fc4f25301a3ba55fc4f2558baa8e28042a185490a7a280cac589eaa913113ca44558b93e6278c854971f0fba4a54ac59301269a482483585a1253a04644f35301a60202ac4f3558ba3be55fcac594a713ce2794b23934d2685591e4f8823125f205c40b29646b0e720d44f2586fa2965f24c378ec301c55e2605f9788b0e34eec8b289f32a8e514c9b394550c1e187c993944d046a068cc308230b0df452cbe480e31e624e2ac36d06d30bd61ae24e93a2b0d327cc0a7958ab0cb61944f75181b0ce02dc050941523020392aabc4d709be555ac33c0e301da03048c058658c0a4c9ac31cf412869485e2cc9216ad1f14ecb47558bab1627aab62d6c513f1618605591dd13ce5aac4f2585f81da3e7cbeb506d8096452ca2654e5a67253928bdd17b1401602e203980aaca35854b28532ba65628029a9d35320d941d683a8c4cae6741d46255073a0e65ccac2ecb7316ea492c84389eeb0b707fc0f5943eb0b31b1c4f281730d8627b2aa3c14313ce1a0c0a789f2ab1f563c4f55661acc2279ac0dd01930355e662b89798a42f485c4f35695ad2a27b2ad7c7e12b5d3b5676a9546aad755ac4f55857a6de27b2c10d821140560dec1b89e6b04702acc1151d7a3ae27ca8d0c28b23415ac6b9296b0ae075c0c4f3570fae1e27b2b4fd69f13d956fe2be95beabe702acaf953a580b64e92b16c5712c595aaeb5589eaa817502c50055b98f1256e2ab6d56d13d555deabb89eaaaff55fc4f557758d765dd2bf4d7e913d95d96bb289f2ac7b58f44f34edb9db6279296ac9e50b9e4b52c2ad31b25f14b6e96d9038a6f72ad49bd52d58ae24b52c29c4a320794b564f2859b25a961464aa8ab512a1613e4c0919cb03b35bc6b8981d1ad561361e083cd282952fe4f989e1297d612e3ee982ab0931464208540394020e8ca01514f910e453a9d0c49f30855cd61d194c2a1e3) (ReplayFast.packedGroup 6 0x6444723959513ba280c98991ab29ce5e1c86b5941a8022552c9fc9f1211217242eb943923164672c9ec9ed0ba250f2a51c3d5025d613e4f887ef309d64c6c9894a2b277261c4da537f93da1a9c9bf593993e21cdc9b6919cb26f435400e90dab26b05141e997f0b26718fc4f859318e1227aab4dcd631aee35e46b4969b1ab9438692e90e120755ee675793571c1a5ee2c97c103252240e4c96c49d222d64ae3c58787292147469b383d5308e280c8e882a101fa4494b0492dcb25324dca3a5927a05e40faaecc98912fe5762c92c9e9124a1ac489d592393c62542c7bd08931ed64864af86c92cdd647e4438950a50b11bc9428950b23b50444c0934d2cb3596450157a9905a5ea2c8dd01512a14e9e8b29632b12327c44f697e9050662449d39283277e139c90459198b32645e362906ab133279c46c98989f773f0c7dd94a6a7af64449eb5915a0d63edca5053d7a0c236f46ba981d1b1236149fc93ed27ad644e46b895d136164466db921b1b69643e0e492f8b21b3b2c8a4511f838a447ac85c9e913d61ac48355909a6ce518ac83cfc12cd164169dd920eb2074eec8af59019e42505407258dd829a41fc2d0859d226e63744f258ff85f250cabcfd44d2f3e5142c7ed8d1046163ee1df83eb082d63e68b68487136163de2e891a6b1eb11bc81e58f3b0b2596c8d356c3a82a5f5cb6150d994061fbc86c58f18f4e207ac77d3bb22ca515ac76c9ef282a5632affd5ff248556ae1cd83db2b5563aea50906b20324572c2cd85913d5630e4f39447318647b2af0c1412bc163a6443904907a227eac73c9f928d250ac412882722964342c72d513103d450683f8599228247f2c71c9ed01623ab2c70cd5927f235d46c45091a12227a2c6fd165292949de8b287a524ed63764f380a9051a47f2c6dc7dd103d5a36b4689f2abaf0a94aeb51598f424562ad0c0e32b420392c6cca01074e6252c6bc4bb048603a2c6ac28d1371634eb0a8667286d572e4f88cf32f4e572ac68c4871401633e811928ead87137c90458bd87a262f2aa9d07f0b32554cb615305854a4c12c66c955319740cc8179484a1c34584870571b93de466452e91e69d4727948538ea32e3563267649208b18f40d4a5558c587425062c61c8d526d963068538a19291962feaa3814d22195f5e79f8f2b2fad567eaa3959eb17b0d0c20558bb87de1042934c2b124d227bc3fa8a02a91327a40289488a24f486c4439126b1730e8c9ce58b78096038ac5ad61507aa26c2c59c13f22214bc6c2c86b121594ab695692f0b1630b3cb8f90a8b15f176402589e49ecb45447b258adaaaa5272c55c53d140562a6ba39326b00f601c4fc540f893e07aca0758a78bae4382baed2df13f15f16be2982ab1470504c5192dd07165d72c52c3972865628e207840b072e4a42c50c7cd2941627e2059149081a0394799819b20723ca48f3589d94b25192c4dc9eb0d6655fac4cc5a1288d625e340881eb12b2804227920eb127016c07355c99406433c8d195c8b12327b40f594d326e34e9c9b8522d93f63dcc7bf922caa03149c76f90b9056e540415f588f903e529c3df89b4a923280c8af8ab5292162368b6943cb117529cab59281923261faafcc1f3046161a6007801514095d16468970aac8f591c50151e18bf217dc8f052ada0b65792b23d6b3127a4b4ac30c1612cc561c68b09446ad0b27ac2d091caa5db0a144f857258746278cb92532b91ba4c0689b83d5288d5c96b9295130ed24c0446e932b22194c06b929513260227a4a4a844f13f21da440f910d2e9627c413e971f22ca4e8c3b8896112a24b8c44389fb25da0f441e583bf07a626d4a47934d1386582c9048a0303ea5a12976d32b22194c06a8987690a9214f450189df2219544e3b7875f0ed25c94500951326024bb42a185490a7a280c4af89df30e227ac854971f0fba4a54c30906b294e5aac32d89e5136a4d34b2354b7a5f23d14a5b51ad8fc227bc50084a328b23d8cad750ebad3243ac83994e921ce5ec4618907518ca4f5465894d929ba4fac6238c6127a632bc66491bd27b64f2c6a78c2b1886317487b8cad198a45cc9e493591a9a358c9ef907121ca4d5487793fd19824fdc8db93ef1a96357c6bc90f52f7e40e48d695eb20be557caae8f399ad65a6c6b45871a5da2804a89930114f21dbc3b486812a8e087407196ab13ca44cca0c906d13d23e7e49289f8a5db544c500854913e561b6c3689f0a603544c500876913ce4c04976853d14053c564a89881a03a254a976c289270e27cab84c4a5071a5162980c76f260227ec4f398052a8e5c241e991fcae1302ac4f352bb93e240344c396b2aa27544c4f997252576515c9dd97c7292a5c244f382892a8e621484b92ed260227ec3b7875f0ed26014c4498811e2a58f4a2080a52c513c564f380fd020e58a481c8f1523f96206c4094aaa5775c244f3951313e60a24aa38a0128aa4bb498089fb0ede1d7c3b497252576068c0d689e713e60a24aa38a01300a02acb1e82311da23e7cc3891fd27460e44b144f9f93ce3e7cb14980523f94aee4f3828913d2513495d80ab2c7a58b44f28f3925594aee4f3958513f229acb5f5513a60227ec3b787692e4a544c95d92ed2e12279c500876f0ed25c9422789f92e8a0a0c14489f113c661a485452bbae4a5c2495d89f925da1dbca2b97c72bf2))))) (q (q (q (ReplayFast.packedGroup 6 0x47f43b595fcaf63572c4ee997d028a65ec2e8908905365ec48fe943920fe4aaccbf57b193de27749b38a9f0bae1724b9693430eba5764b43d03b255e5a1ac9fc7590ba2175c2e4903b327e40047fd92a0ab9765ec4f9926d153e278c85452ab910e5b9495589f8a417482c4f5568792de4c9acbdd97b14014ce699c9686a7af4ce49eb526ba4d6572ac0ed3393039653eca797b0b22349acca79339322243c2875d911329e49ac8755787b2225e1ab65d26b2d95557699c99112ab95396935991129c956eec8895baade749acca796f2a377653c8dd53cfb29e4f3a872d94f21c9417699c905ca35f4ce48d7508bb222422a830d33920c14fae99c93eaa36b653c93591b4a7fb49ac9fe53cda79a49aca6d54d9a4d64f34a6c598fa4d632b2cc6d3391a95662ec888db8a0eb41d46325073a0e630c2cc4d07518cd661e9358caeb30b49ac65858a9a6723532cc1d3391a9d4b86c888dbaa76364446de580ba0e630ba902c887124a2552cc0d16d090e51eacbdd97b13c6442c4f9854928a565eecbd8a9f3302443c90283d5224e41fccbf5205a0fe4d344dc876b20d5660654f85d1211266041ea910f23f960c672395c8b30365ec54f85d121126604b0a910f23f965966c79964a253551c89494529e23058c0b6903cb0d3280c4f29457295a45940d19663035a2554853847f30d166069a689b4add35ba49d15933974e565cc99565fa11a25fcb2f89f0a4572794767922ab2f71744844997b33020f54788814523fa28041ea907f028a449c4f1997eaaeb408caba597f92a665fc4a84f11b2f6278c500998107aa3c44cbd85d513ca2a7c2e89089306241fc90289eb0d821aac88890a922fa449cc0593b113e25d1c90e8952a763280c1ea9439276203ecc97911d3022465c98782f3226a4b84bb0c91913f1602e1ea91270d561b04ab95831b3020f5454f85d12112443c8fe4f11b302150c5005981b2f6174484489e333020514cbe8f112c2a593c8fe917d240a27ac3b589b9206a44d4c4096e5110e60c44fc5881b1022542788c9e3153e17442eb85c9211226d44d8916d0ed61d749028a0123fa48941e183cf1e2264bc501980b13e24eec24f849d2e8e27bcbb09326b30365eccc09983119a05042eb85c92076660cb0a89e3153e1744844964f23fa50e490289eb0d821aac3b589b9215244348be867d0c32181c81a8fc70f7e280489a89f1020603ec88e841132c655cc50190cd07ee550440087f712e651cc813902112b5660e4f18a9f0ba2175c2e49089136a26c48b6876b0eba481450099832a8e181c8fe922507860f3c7888a03325e27c4c0593bb093e62a2c97ca0301f664bacc1c9e32219602ec0593a29e2325fcb048f10b30365ec4f18a9f0ba2175c2e4908933025854466903b3306551c30c86072c9e47f490289eb0d821aac3b589b9215245f450090350a7a44d450196332042407c4e39472b307278c54f910cb303278c2e88a9f0bae172484489b513621dac9028a010a7a280c4bf8981207627c482999812a8e5d4eba991fcb303278c886597fa03a49eacbdd97b13e665f62a48a00b2f727cc09f9452b2f344d48ab59779ac64f7caaf532fa65e27a2772cf4d1e924ee44aa4ee39dc63b9497c5975b0b2059ca1f8a9f28f565ce4f282f502da50b2cb8ca030fde25bca48538b81424e2ac70c6c50d5a40faaafd9111ac6357c6bc8d8d27f6412cbc3955f1b763ce4c70596f893e4282cb6cee1207965ae37d89e8a6e34dc488c4ea783d63a9aa57d4af214165a65b98a4516e95b369e6907320ea4ce4ca7926b18ca4f546588cc729d6439cbd88c31188e31849e98caf19864f9c9ed93cb1a9e30ac6218c5d21ee32b465f93e927924d646a6969b29b64f7482e94e113ca4104872935521de4ff49fa91b727de352c6af8d731b1e412cbfd8d6f1ab2418499b905f2d9a5bcabb4d7691845659e6ac99659ade5feec8897fab2c7486cb0a840ab2c3568c4f5595fa0e6653c9359339322230bc6238c6127a632bc661917329d2439cbd88c2b1886317487b8cad197e4fdc9f193591a9a27c467a9597236e41049f790e51a964d546af90ef1ae64ff46c793492096417c8308d6f2ff7362cbfd595d93ce02e4c0c595993e207d4cac595b93d655ac4c3912cb2b327c407d9208a087279c2d09476a57f0fbc95f5889a0fe1674c4489faa58b49ac9625085a10a27ba869d0712082434c5d38ba52f7e3b3c82189e6b2af41cc83a93cd32224ce493594db18ca4f546588cc727ba4faca6f8c3b1862311c63093d3195e330c9f393db2796353c6b08d7721ea27a48768c4318ba43dc6568cbf27d24f249ac8d4d1aba35cc6c793fb2f0e36ec9fc8d8b1ade35646a593ef236e4b169fb93f5199e4ff4acc935521dd461e8c389f8ae67255cc8a91eaad3345744239704b213202cc8453cda0ea31b49e65075a0e641d4617969913de5cccacc8c38ad3341cc83a8c2f2e6660969728c3aa4d749acc1289eca6734ce44fc9699258a27eacaad089015247b2ca9c3a52745654619f8345140941ce839994f97d6551c5f4594da9d2439c8748bbf2b2e4102b6ec9ed0d62455ab43d91113da49ac65a8c5d21f632bc661917327924d646a6955f1a964fbc8db90ef27ee43e4b4352c5a58a5b744f2594b93da1cdcb875949a0a64db2ca3d1d529596516b349346b287) (ReplayFast.packedGroup 6 0x3fd67fa9326b11741048725953ac2a5cb455b89b2b0ff27bc3ed9222b0573cfc7a2982ab27f127c9074ed581ea3b5296fd3ef331941162bd9044a00323344d9900125bd4746cc6955ea0fb64cc5d2571fa1de4ff2c98c49f22dd6306c6089e4b2f765ecc9895b313e6278ccbd99312b6627cc14389f1051e0f5454f910f21525c7c500916d0fba280c29c91272e8e65e4a2b571f93d65c7c83e86c10d5628043ee8a030a72449cba391d109f2515ccbcd16512a147463ee8a030a72449cba3921d12a541f6a5387b928f54d7e4f589e9265e1ac4490891b2ad564c6cbd8a9f0bae1724c98827f13e227ac9af907d13ba280c500854123a245b43b5875d12be41aca53956b0b2e5dac4fc8887123265e492e903b108250ac2b6993f13de488c3f6987eb27f280c2a082a5093e64facbcd97b326209fc4f891d112be1dac54f89eb20fa4d7c3ae956b13ba280c2a0916d2ed627e448c888720d6165c83f814520aa65e4c84895520524094813995313de51f43f685f93115654e2a0916d2ed6280424f940522de654c88e81a331cd65e6ab1997b326209fc4f891d112be1dac84485d113d641f49af875d2ad62774501854122da5dac4fc979319e60a2465a93cd18da5e9c83a93d5330a331c9ee89e31a4a4fac6b494df2106529c985906b20fe39d473391051c1205145e09125174a50dca7583d321ce3654ca794e332f241cc4f78ccf2f0646f461593db18924f2c630998327a63584cc38d77198636348b993fb27924d64c548d5d1ae636249fc92e132855daebb58a00b2f345b42a09402a3a34d7cc98907d14022774501854113c665ec4f5827f13e20a242ea89e5153e175c2e4908932fa40ec8e898590eb21ac43609979074a49747f889f900a2113cc4a9191093e27bcc0695e5255a55b483f9972b2f364c484485d5153e65ec144827f13e24d7c83e89e313ba280c2e485d7028a27accbe903b23a21504cbc86c10eb26164ae189ef0fd61fb491597ef0f7e25cca50980d0b22165c81490230dbe281c4418954a45765f44f792af13ba280c4d99615245625ccc06902d2052408ca39895507ee486c207522bac2a27acbbd915d2ada41fc2c8859731a621a4437886d245651d4c94894d1f0a281aae1d9312112175454f997b051209fc4f8935f20fa278c4ee8a030b92175c0a289eb140265f481d91d10a8265e4c8481db26ce1b043ac985920a6174424f97ab13f2221cc9f97ef2b8626cac9fd93f13f1570eb0a8a010a8227ac4f881452ef64574ab6949b20fe634c986980101ee50142088f1d07e66022cbcc6c10eb2175c2e4903b1402280c2a089f1153e65e495d977b074a497491189f9093e6252cbcc5d70b9240ec5008a030a8227c454f87590d824aecbbd9223054a127cbd589f9110e64fe48c89f91082280c4aa942b12864094304993f29595eae500839f312947465008541028a456ca3d89ef0e860a9424f92632142067497f597d931223344d9507d94021724cbd993104fe27c483e8a9f32fa4d7c4f58289028a4744bd583a524ba27e49b2989522da127cb9689ef2dca6204cbc57abb2f664c40a2827f26be17242eb8a9f32fa27c483e903b23a20a242ea90892f56570c3b5875d12be3ef483594a72ad64eec24f87bf301a26d4814902310da256aae1c9eb2e5a26c44dc95c32e061efcc2c9135294241fcc69886d10de48ac4fc8919108251a2bd5c5d70b9241f481d8a9f32fa5eac3b5875d12be3ef4ab5849f24455eae2eb85c920fa40ec54f997d13d626e4ae1934d2e621d6436086ab226a488c24f97ab1232609c889522393de4abc4b99326af570a9424f921d12ad65e6ae19978a3a327c4501908d2c061dac4af906b2ad621b4c4056bb94065acc4b596baa6bf65ecc9889eb04fe27c41448a9f13d26494358920b13f2529c841930b2cd24d7ca2e89ef23a227745018a010a820a9424f839f3086484ca3d97ab0f8e58444d9886f28cd4746cbe8a01073e474484689b11406127cc2151d190da25427deca0122da45bcb7491651fef647c4fc593f87ee51cab81c9b90f7651eac98ca9f13e6278c30d910caf63450c382522b93ca01449159571285a0bcc94855cba02a406c7f753539c8e4d4acbdd97b2b960514bd883d53262280415289ef054227c44f590890ba247f483f85d513ca5c0c9b38a9f224e41acab6993f226a25cc2fe91b0b263280c4ee95cb2f6242242e8814507aa47f483f8a01224e65fabd8d97b2b964d9c0a28a9f0ba2175c84497b114060a8415289f113de1cdcc9891fd287241fc4f591251fee4abc8d8902b1f7a57f2c98d5cb32f65ec450182a113e20a944f78a9f0bae1724b0a89eb32621db43b586c113665fbcaec903b255e25cc8d85931abfa65ecae597b1140664c4b0a82a113e20a944f787370a824d9c0a285d513ca2a7c2e885d70b92422491291d1224a267cb13903b1fee4abc8ab905323624b749dd8ff120563fd4767956b244665d49159227214e27e4419805d110e247c42c5223940258d41d1922304464e8ac98d5cb32f65ec450182a113e20a944f7873726ce051454f85d10bae1724844907d20763fdc9579053236240acc9891fd20fe27ac8358fbdaada44d2c98c9f10ba24224b0a83cf2e5a64ec3b5895f207e64c47de9225300252aabd8d5cb028a174484489dd2f6227c44c093431372)) (q (ReplayFast.packedGroup 6 0x4c34a5559359dd65bb49b385d513ca65ec4fd8073153e17442eb85c921120514c9a83d32eaa27c44f594370512277450182a513de1cdcbad903b2446597cbbd915aacbf42242e8997b13f617544f28073326a27c43b5895f2ad55bb6b768eeb13e649b454f90a8addb278c4f9519785f2465ac2ad85513e15d560a29754b323261c4dc4eeb93d63bac2ea89e532f627ec03985d1211266441ef828d028a47f2c15c9e9289a513c7df9668b25b280c26c992cb3233bac2a48eeb028a6644c158eeb0baa2794cbd89fb00e62a7c2e885d70b924224b7689e9324a1ac44fc965f2fe247f44f882892dba529c841895f26166512b2fc9e505de27a435880732c2a0f6c4da89b12cbe45b44af8a032b8658f4a2d962925063b3c4f8942f3276014cb1a545ba0a612741c6903b28b626148b29346ab8726c44af89e90d6209fc4f8956b3276246c9a356edb32260ac77585d513ca65ec4fd80730ba24224b7697f1286e27c439b95c31daa580cc27999322da03f408396df13f13b567338e75220a4c4ca738a03211217442ea89e532f627ec03991fd2fe233cc4f88d97153e175c2e48ed5211217442ea89e532f627ec03997f113e21dac4af956b3102486c9754ed585a6349472381db03ba31b41448ed4ab8717544f2997b13f601cc84485d12fe227c439b91fd051250dc2eb85c92eca1f6cbad903b20a6570cb01984f300645b498698feab875d944f887db2eb61cdc2ea89e532f627ec03990891406570c227844b25c665e44fc921b2e56604498684bf1da23b3c98194ab26ba4d3438894b32cb1570e2eb85c920761cdc2ea89e5153e570cb6e9158ab87175c2e4903b153e1dac4af95c330fd45663ed873722b226e4cba86c1130e522caf29976addb65ec1e989faacbf42344da89f12cbe09fc9125991b2f627ec8859991324a5bb44fc59919dd6278c8858e47211217442ea89e532f627ec03983d323fa0a24c15993513e21cdc6368cf31cce39d488289dd2626539c5018d251b2e2a7c2eb85c92eca07740ed99911daa45b43b5895f2ed655ac4fc891925d6486c4aa9029204a409ca3e860b0c1250aa975c3a308153b561e989e500e650dc76a8737235638249758bc132ea5ff419f97033012437c17c90e732ca653c9e2907321ca43b496257fda86e3b544f2840f30220fcc76797fd007e429acc8ce4707a6279403994371daa280c8d58e091782566424f980b3322486c19f970321be439cca78c2b258a45b4c21840122ce61a2962ccb5279a5e9c83a93d5330a331c9ee93eb0e6e4bac4f280731782456cb6e99750d821aac61d9595188e435c63093d3330e330c9f393db2796660cc0482f9064665946bf93c521ca310c9625991893e3b54207981107e63b4476480f9249e095a7a2d7311371665e79f96c92071636ea2b8f13241d60ae2ea89e532f627ec03983d33056480c4fc99250baa2794cbd89fb00e60f4cc15920313f242242e88eeb326a27c42a48145153e636ca31999733272774b0192410ed6257c84191eab32f279403983d3028a50dc2a489ef1406665c24f9993327e5b24200911d1e8a4802c6dc9fb028a152403983d3240627e4c9a89f1286e278cc6d88092482664450197cf130224f449a895f2af960ae2ea89e532f627ec03990890ba23bacc9a89f107a605148fe8549305627a435894a721064c2cac089f9073e5afac15c5d513ca65ec4fd807321121744775993513e215240a28a9f3056518c97d916f14054bee4c089dd13724bec3b5895f2ed6420c8f592b0a2df0f4c4f28073028a50dc2a48ed503b647f4144993513e227bc24f999333220cfc19389dd2156665cc2c819522de4294a3d582ba1121744cbd89fb0baa27940398eeb0a9264d44f883d313c6664450197cf22da1dac4af976b210655ac4fc89192c6566460a294370a9227bc24f99933322486c7a283eb12a648044a48534b1b7207cc6d97473056280ac94cc433251665e4f7849f13ca06740d681a32142471c853942d1d9a3bb417c929122ce598aaaac9f313c2443c85497f12aa94aae6cb89fb1e9a587caed92aab32b4f8c915531d96e64c745ba582bb05666428cfd19f13e5664e4f7849f286e5b24c084eeb9dd627cc2ea89e532f627ec0398a9f0ba242244f1910d21524444a6886170fba5d1c50183d30a7a50dcc15935f332314f44f797ab2d9227e488e904932f264fa8cfc9df233d3bae2ea997b13f642242e88a9f13e227941e980732fe227cc4f1910ea44f43bc9f793fd331a4d246af905f244d441e73b9106a96b52d47759208a9b74fbc878d98d1abe5822955d55f21ad489e6bc9608ae07279486d90d50022005c5025609a0c235d4c0e99339b1e64cac9bd93713c964ce82597fab2cb2e94cb299332c113ef6c99903aad0f5a1c4f7576fa7da662a815d32720565dba7c2c97f1f4964a69e4922b29c961fec3f956ab00727c44ef898130da05049a19802a8eb4f24915d359315156b662a95ad18a5659e4fc8d69266e659aae1ca01093e45babbdc6c125765deacb2cba730022e92cbbd15b0e6e4abc3cf89732269659e6b99966b0270fd4c0952c5987627a462e90f7331e32fc9f492c5279246dc9ac93ef31526634cbb51d1a7de4742aaed55d20c23ce46ba99649fe306547515943a1ee663ac73d3c9236e4d649f798a923a1655ebbf99572b91) (q (ReplayFast.packedGroup 6 0x62ac4f989ef0fc21e9c85454cba99628044f698ab2c82600c7538a85028227b4753848f21120a0c8ba98592ef6198c835577ba12a6064b0a89b0a99762ac8a089f3299662ce3d698b2a99727cc8a090d93156532c4f787e1227f27cc3d690a8aa4b4d3427b89b89e0b3c14a9254cb9402532c4f991410f5a600c86c98ab2c8242244f586b1215244fc3f0977b2b860324a79932320fe5974be589b0a9e742244f991412c82600c1438a4b24164964a54d07f31a5600e0a0916d13e64364c55964122824224c018659299627b41418ea7223227bc94a87a72951532e32c98ab30764502c01d16d13e64364c55964122824224c0189ed05063a9c88c89ef252a1e9c854580393e64364c558767300627bc3f090a8ad6303040fe95c2b0075904500876b211229e407480c101924b74bf8907f20d543c687793f727fa46dc9a493ef20be43c27f3c493234d462e87293ef26aa66348778d5f2315590650096410a9227cab20c9eb315627c486c89812c8226e48b689b50cca3f9cb0a9141300642243ee8fa12d62532c2f385ef29e654f4a9d90c9200e2484c75992320fe21b4a6982dd05ae47f2a69c7dd2c2a26048cf87a711be3f747fc90cb22bd5ac68a098ab21b242243d6920b233e62cc16b965cac8327ac86c8981228262ac8448a010a0e1414281854513e6467c3ee87a70f5a52749b189ef13da551c835907f2c81600e29e8a00a70f24942ba964c9e4b365479a8f24a4df49bc95356bba1ca5aea753c2831d4d440e9fd91031dae3622b60c04d2d814366501853d14015b5eb6b89eeaa4b0e44b0e5965ad726592b57c981137945068a089f30a922802b02c9ed13e60a24b1d52eb9f961fea8a0d14114062804c5592eb2c0a27b44f490890a9264d43ee89f105065abac9ad0a915465272b57c9f1315627b493687e1252a27bc85694c130b205a4b579835294e643ec87927ca28314f450052eb9402150cc5592eaa9a327ec6cb929fa53e557ac7fcc23255a3082975d60513da27a4af089f925d663fc4f7960513da53444f5960513da27a4500853d2282280a975d60513da27a497595e113f14baeb0289ed25d60a0c4f882d713d663fc4f78aad13d22804844853d07460504501913313022794a4e9935211a580c9208fa126863f9c49e9591299663acabb85ef2a4a41fc7cc98d32a761a3c34588df1f6244943c090d8a5d758144f689e92bc227ac9758a032c0a27b44f48a0113f245061d181412266279492095912aee41ac4fd83d322814bae29e8a00b1e75d44c7958ffb1fe27a4500908925d6280c4ef9387316658aa9c3c9e92c0a28049758a0331fe27b484489f913d6277c1d1814101d244cc84a80c113ca4b749c392412b22450483552eb8a7a2802c7fca010a8658144f6908931fe45b497598ff2c0a600cb5882d7140627c43ee89811f423fac8b689eb13be64d4a4e94cb2a8e17bca9295352a7a1a3c3db90c90f6a401c3c1984f31d63ebc7cc868aad63280c4f887dd13023e847f5916d13be27b44f490892d62469c756986d30b2279432794cb0bde54ec84696151ffa55dc46f58ffac0a27a450098031406277c4f6908931fe27c414194d322ea12dc247848d30b24ecc92c906b2cba551c16e949ca76707ac141926d0fc256bc9d997af09ce49f2c7fd8031406277cb0158038a7a2802975c28329a55b7e873994eb32757acaaf50e9a9d243a276ad26d241158a6a1192952fc5516eaa3949ca9a30a0c16b94d113e13c966bf955ea317462cb0453b3a4da1f749d994af1e1603240cb97af1e4a039ac02c9f919e6602c623998913e25e9c63090fd330a331c8de93db2796660ca7490e7329e30ac6218c5d21f6661c661917327924d64c54969b279a53749f58d6929c249ac9f7998d1abe58246b9905f1b1e4d2482593fd21de4d548729041174e2e9431e863732cd58f6a9e85eeb26b1964a4e57ef863e4cc2b02d8ab2c09622ec459354b15728044ee98aaa317462c82f55ed96e62dd406695ecac0b58142a18a00ac0b0504b0257719f265dc2b02ca012c0a1d9c3b0997b13d214f41d198b92e5a280c9d689e52fde55dc4fd57efa11226e4bf78981326958162a49605211265ec4f489b12c2a199429e98b91406279454a963cafdf01ccbf79804ac0b1524b0255b784fe56dab02c76b2c0a4224cbd89e90a7a0e8c9d689ef14060e8c07480c901824b74b1ed8052aa9548e3fb90cd2a461ff2b02d6050a9227cab02c5490a7a280c3f090a8abab57540609604ab8703a425e9214b28b07ec85056dd838a40f28f3d1c714b6479aaa1c4a52a85456e4f9828d28a95b1e13f96c731a95dee94a931b28f5617ec5b804b073a617abf7ca9513c957b65b98b752c365eccaf6565f878659fa800c9fb0b3a40028c5d3fd26915aee9aa971f269143a687390e917825a24820575ba7f24b82775d0e526a964d6bf889f0b2f765ec50056ed801e429acbdc5d513ca65ec4fd80730ba24224b769755326a3bacb7693670baa2794cbd89fb00e617442eb85c921120a3452f82c513e227acbad8a031302580c846875d12be58548ce96bb231650dabadd0890b92175c2e88a9f32f627ec2ea89e500e63bacb769935058e0a3452f82c5051227ac4f882a513de1cdc9b383d3286e5d6c81d92af244646c49dd965f28f626e436097eeacbf27c44af984322ba) (ReplayFast.packedGroup 6 0x420c38796369d4f02ac7538fed2ea162ce83594a714024a940559249316644fc98189e92c5627e4c5c992113c962ce9d980ab13e6551c88898b3293a1da44f4926d0fba4a54a6993b513e20a0c11893bf0392549497c5303a4924ecc4f7906b254a02ac50089eb212a44fc4f4962b13f24fb484189f1050607ac98189e52d56622289fd2492766280495280ab13e644fcc1d87dd252a1974add89f0a54b0504952515998ba650a952ca0113d627b495291590d7e62e44f253eda3d64902bfcd061303a35d46c58d852ff24fb4970998b2f7145669248a0113da4564b58809d015a4f5ca7189eb13e602a44f2957f13f65aac5e0906b20fe529c9528e671cea4ecc4f7959919a232d45c693191a4631b4b208e0914f214f4af398312fa6415c4af9921247a50fc4fc8d6b254630ecb70966118a65dfc12c81c524fa40f42519244afa74c6473a8e673062027405695e713d627cc4f680a913ca55fc4fd83d31c12391c67a96ab17822e349d989ef2496565c82090e529d2439cca78d9720d641fca53959919a232d46918c6d2fa648f4a1f8c3b1f825f84ab9963320b22464810921b13f235ac9518d5508265b848fc99571e76314c92696dcafa7027405695e71c12348c65a8c6d13d627b49d989ef2b32602c5c6924b29d202a44f296ab1782439cca78c2b189266249ea9985198e4f3466891bd27ca4facacb904121ca5f4c63193d3330e330c8b993e12796660c67a93c926b262a46b193df26aa55fc6cb89fb22da54b489f8c3b26a243dccc78cbf27ee5b2c9f7998d2abe57ac8fc94152a7954b64f6896122da027405695e71c12348c65a8c6d13d627cc9d989ef2b32602c5c6924b29d202a44f296ab1782439cca78c2b189266249ea9985198e4f3466891bd27ca4facacb904121ca5f4c63193d3330e330c8b993e12796660c67a93c926b262a46b193df26aa55fc6cb89fb20d6164ca53926d2a5a60ec61d935121ee663c65f93f72d964fbccc6955f2c3e57ac8fc94152a861294225958caa5b1f9c4f789ed100a1a2c98a92730d221a347e0952d2a5254c4a8f95732c66430490d8ab31f5a223c4fc90c51f2e016c9b586f90b054f5e4f589f3294e2604be7908d0fba420c387895f207e5854ab9963323d6486c80f891913b64b0c4fc54e39a4632d4636924913d627cc4f693b313de4a94acc980b171a492ca7496b101522794b558bc121ce653c6158c4933124f54cc28cc7279a33448de93e527d64564abf8d9713f602b45008e671cea4c644f88cf3233e5f3cbd3908327b61eb48b6896112be31849d393cb187665949e995433306310c820998723f249ac8728cc32bd64fbc9aa9173331a43bc9e493fd26b24d24c54905f1ac6357c83093df1af235d4a718d8d22064f5c29e9830ad6327cc4f6906b14024a948ac8e671cea49249d989ef2b32602c9258cd1196a4f345c68d2318da58ac4fc8d692d621eb461d8c4733124f54cc28cc7237a4f949f59801329a653c6158c4318c64f4ccc38cc322e64f849e5998329c23fb484689b1136a33d44af93c926b262a4b4d95c3293a19745e08e09263231b44f59241127a27144e095a3306237f4caf55c3938649027f6d07f2c2a199cbf85801ac5627e44f5906b20fe529c4f889812f9e42343ee90830e1e45b43aa896112be5854c6993a7207e61b489286392a86041c81d980130be21041ce89e501c65164a19914b150e4b4c4168fed203a51c2b58d07f13e627b49d989ef2c8244348cf90a9262a19744f8926d26365fc4b5895c301924b728acc543140156ee936932320fe27bcb5895c32b765fc2952cd232c8227ac4f989ed13d21eb435892a519ea49249d98cd1196a31b461c94a7171a27bc92589f12b2e4104991910d0cba2f04872994d329e43b4be9923d140244fc98a8fc10a86257c8ac90f7331e32fc9fb91b727de66347338e75279a53749f59073188e662463190fd330a331c8de93db2796660c9e99987198645cc9e493593152358c9ef931b263252cc054809d015a2794abf8d971c1214f4af39633306259a4c0f955ea2b331749a88c5326aa1c4cb3354b3a4da4c8c83f89ef2d62570cbf895bb81924b7290bd859242e41aa793c9ef3122129490a8f2728b1534e3f094d313dd5b8667a93cd20ea4f54cc28cc727ba4fac4f8959729d6439cca790731856312463093d3330e330c9f393db2796660ca708d971886317487b998f197e4fa49e493593152358c6bb90f513f64fdccaf91b72dc24fbcaf58d8d2b754d7607180e928b206a411d97e8a2ff1e9c8bf53b58fba27c4141929524da27bc25b848f091a56bc90a97af24fa139c9da530382ce44cc2618230a76727cc3d0917ea9a7128c0c195aeaa7b550c25280e5033e479aba1c9eb29422a44a5355658bf65592bbdc39f28314926501853d14014246a5387c7287d56e6adc945922ca4b8c8199090a54b4a94a534fc39f864922ab7d0d72283576c8279594a99727ac3569082ac8359042a48a00a44f1ad489686a5123658caad6c9f119e656b48db9226ac835904c5594cb13e645044f787e1326945068a094cb13e61eccb208a0132f627b4c55956f21125dec88c8a8522da5d0cbe5c9f324b24444a79d06b2c9f5854b27577b83d6467c4f85803a7b64f2ab20ca030a7a2802a65ca010a92532a86cc97d1369532ea65914121b2)))) (q (q (ReplayFast.packedGroup 6 0x4e1e9c389e8ae135c24500577baa8e5deabaad75513cd64fec9f8a00b2a70f54ca958898b326222c53c8bd314d3d1e7a38f64b1cb1da4c725839b07227ca9f7d68f13e54aee80492baa7f35c9450056efadde2802bc3d5470d114a96b0a83e0a2c745b48b15103ac2a237a9acd21b0699479e8f389eeb26b64d44f95909b1566422b74d6e914016106c208a02b1bf45b4c6f50c9a2da432285bd16d216d43de46c89b0b21f1f6c85457bd8fb664d28acccbf18864562ca7c9210d7a5132873c925323d45d63ee99349daf37ecbf28dfca3a346dc8e855cf8dee2542cc7cd772d3635aa87cd0f9331d52fe2a494bea4df27ec93795cea7635fe4834934a9f4b25fc7d253fba7f64ec29e5d3cb330564ce6b79932a78b587caaf536f8f4a4dba97ac9ef24fa4bd481e4fbda0262542b5ccba52d723ef2960c0b902ce4b027c1ceeb21dd4b369668f83278955e6abc91eab007600ccc1566b819259aa924d2490a922802825c0ad28294926c559248a1eb43d48258ed71b19664e4fd8d973325565e83f9242a5830a0c9605641a06a40fab0dd61b207662ce5b9860516e949264f992493166280473396410a8664d43ee89f12b2e53ac8ba87af231a2f04873994f13e664d473a93191c1229e429e97bd306145d63ee89f10fc227bc4f5985913da0a0c8ba9271017227943599743321e27a2bded07313e61f7467a87e119a227bcc2c8d2318da27ac35586b10d7e1b044f48c3b13ca55ccb1993ed274e566462395a5243627e46b58c2b331227ec6ca805118864f548f7919118c6661417982f502ee49f49e994d92f7a416ccc394dd18ba44d466493eb21ee40848de998f1aaa4f6c66294df279645cccc193c91ac24d646bb98a921ea35746b98d8f22064a94bfd97871ade4b846ac93f9331a36249f78d81236e219c9fb965b196a32fa952cdfb1bfa271cbf289611371590650098b3249227ccc9a94a724da1f843ee89ef13e2590494a8283254a1ebc3d989e929a6643c9388f2731220664a57590f8fc227bc94a87dd13e249b425b848d306a643cad752a593e64924c5989eb254a64d43ee89f12c820a0c3f089ef14024a54835907f24da529c888918d14f249ccbe580b913ca55fcc4489fb094a52bcaf483d3242a104ca2080d1243650941a29715067e03fcab9924f22e15f2e88c916d2f9549ce4f99111221a1f744f882830fc227bc835907f2a265f2c4dc9953044a270c95a92e3094a5162b20c9f3249262cc95299350fba27c43f089ef20d641fc93694a7140259044f68cb50f5e49ccc46910d22224634a1e93150d0a25844af8fc114f214f48f5957327da4b8c90d89f9245256e4a2c9709277661e4aaa84131f9a51049a680ff01e64a0c97c8f1f038247bc884804500b23c0450255b9a94e4c547e089ed287a257c8f593ed2c662584c4689f120d627a4b34903526863f349dd95b8a45327ccc9a87dd13e2565ca7587af231a2f04873994f20e6257ca538fc127da35ac4fc957323d64b8c98c8e751cce60c4b198d2319ea1f8466893cd29ba4fac4b0910d0d0a382488889ef24da41ac6368a4b2452566497e945918564eec624998927aa661466391bd27b64f2ccc194e132e6047c7e6897f12fa271cb3497d51bfa30ec6aa8c431ac2318c6bb93d3330e330c8b993c926b262a46ae8d731b1e412cbfd8d6f1ab266349f791b727ee32fccc790f726a24d5487280ad263a4f14311860f015251ccaa893c29f9b486c4da92a910da3f347fc888f11be5484448597393e241ac83f94a72aaa0f4c9a189fb269a55fca5889e5038a07240289973207948a64f894a71f82486c8f592e313d658cc83589e92cd21c4c81a94b1136a4d0c7f68413015a5f949149458a54b150c5004f2793da49b43ee929529a63c9ac59d8b314024a9492489eb13e643a44f4935d2a8e4444a4e87650fc24a549da9720a6bb02acb1589f924825644c5c89e4a1d31ad435286b323d64fb44f2895713f21bcc1d39111283162ce0a098b320d641fc50092a5015649244f989eb2c8243a4b1589f9248224f49ae89ef0fc25274854865d2a8a27c4ab5891f12a2150c90d96212f9e50dc4c0901712ba29e429e98b901c6104c8a5936b1f5255a4a4899710f0261eaaa2c0ab2c5627e483f82831fda5fc4ba8962129da65e44f2954531114d7683598b321d24d7461d9249254a02ac500962b13f2490449e8947196e2e3498c8d2313e631b44f5964124963a9cacc89f10fba55aca4e90a9123e19747cc89511782150c90d96211cea5f3c7048981202e25747338a790a7a62e4c1880e30826452c9b58fa92b0655a4c0294910f0a33429aed2a50156280492489f322fe27bc753854314f227c4be780e322da06cc9ae50e9b16632dc9e6906b20fe529c50092a501562e3492493191a4627cc63689eb2c8227a461c917f13de33449258ea713e233ccbd387dd21d2420c387963729ba41d4a4e994f2cd2401c9f593d50cba3e64733907312ae2544cc28bc1188e251490d8cc718c246f49e993db330e4f2c661998322e64f249ac98a91ac64f7c2a18e752f9e42344c0916d202e2574b0a98d310da27ec6cb8e0914f214f407180e9082660c48a597d728765f04ad5936b13f235a47d493412d36560cab48faf21ea52445d3986d2bba644486197730ea254fc865517fa2fe27cab1bd4a713d6) (ReplayFast.packedGroup 6 0x57864f68a012e320a0c4f8828924925784c9a91751f9a5ef493694572f5627bc106848d13f242840bb9659b06a596492055e193da2804b8c828313e24924af0814107465f744fc98b922da2794c5a840b243653ce4f59923276e2464c0e571993da02acb8c5217ac2a26eab8cc1412e313fe64f189b8a2ff277c8bf526793d22494cb54f5fa92a3d7c9d1571993c65c649339719234e61644f18ff9269a27b40b389eb13ca485ca7989b4ae333fe450089ed22da121c9a689e313713fe64f18ff8b2e755fc4f2588fa04e50a29c9c23513dd58b66c79966b21f1e9cc8754ed94020e249078f2908214d564f68a01091e49241d1965f26a93fe60a08ff8b07b60f45004ff99ff253b4933c9e9249227ac50089ed24ce45ac83594a712a2255c7c6921b1f9e3f24b1687b32de251344f283a3272602e49d1840b32c644e4206867d22323ca496e988f32e558b69248a0113d245ac4f683a32c5a4dd4b8c906d13c953b67fc89eb249227b4a7689e52e86584c4f894c1014a4b04bb589f9248240ccc8d906b20fe1664be3591ba482280492498e12b222464501991b12a153064f6924913d653048d381f530b2581c960906b20fe5f1ab09cff9249227ac50089ed29da2794ba194cb2c260294960976b13f25f545019811243659f4c9157d593d64fb448f97d4ac2727b44f591a72fee584c9b9516b924a609c9a7562d93d2280492489ed01565f741d191a72c5a4594b8c985928993fde8b2844f1fed5f1e95a933f2f8e486ccbc52c1a4924b7487499792f8d3fe60a089ed13d63fe44f892c113d202ac4f68a01090e45b44dc92592492593ca50906b206a4bc4913912d03ea280c8b5991ba4366042960cff913e227b4500848713d645b492c848f24924b04c5487a9323602e410889e532b242a4c97912b07120e7cc4489f9322a4edc9f6512bac2a1044cb1992312a6444cac88f29311241aac97c9f11402492450182a1325d65664f88a01249249b43f0992eb23727ac4f68a01090e45b492c8ff9258262a43d489f113723fecb0a848f2492593cc8a94a120d66164856942332364704c4b88d713f665643f092af22565c54be2591b83ea123cc0c8f230712486cc8d935cb15327b4500916d24925784c5c80ab074627e44f2964f24825f6c9db8919272d4b064f8961513da2804243848f091a45b44f781eb2582279487f926d2bee62a4a4e90950cbe02acada4ff993da280424389eb22da26e492c89871ff227bc3ed92292c9e5c84c8a906b13d244b43d39669222240944ab522993da2804243916d2f9e280c92480a5017248a495b95b913ca27e425d94cb276e49048ea946aae4327b450084871ff227bc3ed916d24b25854b9087a9312e5f3c501848f2492593c9da94391da256e4c0892910976486ca35992312a6250ccc2572193da280405583a326e65a54adc4ff993da2804243916d2f9e280c92c9615091e49247fc92b72522593c0f790ad30b241aa9dac9ed26e642b29aec40b0822486c9489573140543a650083c3223a4b74924921b2c4210344fc8f292f55501ea0389f8b25f64bc9045521a1ee27ea7fcc3a3082165664f699590fc242029e1d415207227bcb4a98592c994c76b0e89eea6ab5a5481c5085a84642129b9d85931da4dcacacd26d0fb66562870d03b0ba64382beac95112ae486cac8906b20fe166499f597383ea27c297ed0d7220b539c989519fa33e280ac18d83122095726ae49104a6274c4c88250cfa19e4412884d21b12a15ffebff89f09e3f486cc91555593021f748af5755b0b257f4bfb96072eaa27eac17d291305d61e61cb97e4ab7327b4247916d24925cb4897841113024202b20d9152c815a4eb4997f8a45349244f692b72e5a55c28b8c95331024e5a98cd21b0815441688298ab26315f2e6309988a4e730ac839586b872261aa888c9ef30b21ad4b5b9084ab5f0e9ca0c5225a3be57f491254af931226ca880c9ed015604fc8a596d1223141be8379100b1233154629977f2db93c9e2be87ab2cb6534e35a86a52286505ca28565bac9a420ca0b5929985635fcc9452ab8afa2494b264fcdae8e64d2cc3d1eb28023f049475345a68a27b2b47d68f13e55b06b6089faabeb2dcc5ba97b32be9485e90b91a6b1db581c4f55985b30a27aaaabd5592aae63b2c0ed15d2e854186830981cb30b41aca50901522b95a66b4c883d22b94bce97989e8b15343fc9369934b30747ac4be92c8a5eb123497a50ff93e260d4ba192f9038a072497a563f872258fc077534fa2ca5252979d66925e559d62469494a4d30a8493496272cea280a9b8c9ed0506040c1329283091e4dc286ec04101c5440688090dd1c1a4f64bb7934f21fd4b86c9d903ea1fb0e7424793a2b3170be4c5256c1ad8227929e8c18d2141422e84593d0a1bb422c86e50ffa1fe662a83ad07521f96626cc490fca7ab41d49ea598db3124f52839d073189143b68398c46b017602c62350e5a1ca43b29f9d3f33319440688092e0a0cb4194cc15063a0c662a287ed0fd33094f569ea9984a1f743eccc353d3a7a6661a7cdcf9b1f995c46b8889f09e933d249554ff19de23fc28bdc10322f55b0eb6189f09ecb207ca2959318a7e64c2911cfdd24455e7ebcf89e8a6e34dc44f658ebb1d627aaa80cf292a014a26aa39288b21f643c4f9594fb29e27a29b7d36f13d9)) (q (ReplayFast.packedGroup 6 0x4bdc9d19495277608d48b281a313de27a4b269101152e184c99352f787124bda9cfc9e913da5fdc4f982892dce44649248145212e4e8c9cf82352caa27bab73c9ed01565b9cb6889ed1402121cbfb89f3028a123c8b69249316a27e41cf96bf081627ec90d89dd277225448e089f122ca56dac5aca01074662d44f68a01090e5fdc4f9814522da492484b82892e324d544f758b5adce5fdc4f981452492102c2088efd13da280484b8edf13d662d44f4848f0512515477980e926ea5f5c74f812f22aa5ab4afe56e7ada245b4ca95355b16a27a43d596d113ba5fdc4f9814513d64924492972b273e4aac9cd895b0d6a47aab68c9ed015627b4bfb89f3051205145008a032d2227bc92491d713e227acc5a89e92da24d54c2c906b294e420c94e870f13f65b9cb34964cadcf2804bfb89f3028a49241d1939f2dcd4d5650083a3316a27a44f697f713e60a240a28a012d2227bc9aa87ab249227ac84b936723ae27c4b5b92bb215a123cb2f841108165e7caa4852713f23b4c907921106120c2cb7891c2a6ab5fdc4f9814513da0a24500924926aa0e8cc5d56d1ada227b450092492fee27cc1448145090e0f4c4fd9859140655fc4f2816522da58544d991d713e2529c3e39083244a57f48358987269a52bcb4889ef316a27a4247848d212e4d9cb34964d07464e7c4fc940b2832014c81e87ab28ba450ca33882f10d60bdc9578ee5285e4c9c767982eada328041d18a012fee27b44f98289028a492424398b513d6280cb4889ef07a627ec8eb89f122da58544d9898713d25b443d596b513ca42b4b5b94af212e4d9cbcf89f928164b74c60907f2bfa645435a912d2222450c9798973290256c402986110c125b6a96ec9ed1402121c8b697f713e605149248a032c2a26cc9a6848f091a3b4c776929130224b7481e921b2eb212748b28ee528d55e7ec5a89e913da5fdc4f98289028a2804b4889ef0f5649248eb89f113d6425c9b38925273e4aacbcf9110ad6b626c4f456d193da5fdc4f98289140242b4243916d028a4924501961513664d341e983c3316a123c246945526aa5b441d196b5277a0fbcbaf8ebf2d2a51ac7ae8eff29924d64a868456ad2b4924bfb89f3028a597c4f68289140242b424793552da25a54c51830b2eb162a64c0912eb16b27b45008487091e12348b692492fee27cc144814528aa425c4f598b513e2475c50189dd31526164110820f02ce068cb0389e52ca627ec2ce94a52b6e485cb02934d07120e7c9b889f9276e5922adbd7f713e6051492494ed2b6d58169248a0113da5fdc4f98289028a5154c5481a3241e62d44f891d71406425c8b6848713d65c64c82985902ce279424782212c0e594c4fd859d294a2774b0281a126ce58541e19217269a6064cae921b21d2525c7868f6925725df49df595d93f6254ca0d8831330d6066bfb89f3028a4924b9595e2aca727b4bfb89f3028a49241e994ed2ca562a64f68a01090e5fdc4f99249028a62d44f891d71406277414489eb091e12348b6909732a626e4c1a897d315227ec7fb90f7253a53b483594a1303265749b8821113ca51b4c70977d223d62a64f697f713e60a24500848724920514c5a89f123ae280c4ee89eb22da26c4c5489b912fa654c84b971926ce5f3405280b913ca5d0cc678389073e62244fc991b20d5633e2059963284a65e44a99905330d5f364f697f713e60a24500848724920514c5a89f123ae280c4ee89eb22da26c4c549953212e5c644f79367215a3fb4a118265322a04bcbe697e12e6625b4c6758b593da5fdc4f9828913d662d41109754a7732774b0158b594020e8cc5a55e393f61674af156e3a04a4a3ac5ac9ed2fee27cc1449249028a27ac5008487212e45b4a2a971913de0774247848d26ce02ac85696b704ce4aecc5a89dd1406597cb719165089e12e40d689f901de5cac766895531464a44aa4961507a626cc9a6946b1dfe4ee44a19359209e3bb481f834f276e53d485a91c2adc74924bfb89f3028a597c4f680ab051227ac500848f212e483cbac852720721044766961507a65b8c07789fb13f2012c97b89e5152259dac5ac9ed2fee27cc92481451402121c8b69097316a580c4d884111406658c293997925fd5c664f996912e0e57dabfbc14114020e8cbfb89e92e3227b414189f1051257844f789e3321d5786b8c89ed2bc2492410b949522ca280414189f127465d1c9dd97f713d2616414789eb051228fcadc849f22ea27ec50191f101c6626c4ef908d2aaa452c83594a713ca5274cb1886f1faa3ec4ac485972e0a5dec7c49428afef5c644f695e1042e27ac50092492fee27ec1e983a32c47525420591651e3d45d624f8fcd13be280aadcc3d32e3227b4af082172492530c20591652436648aaf0c9e313da2804b8c828313e20a2492495e113d20504c8789ef2b7245d47e68a032c464594b0897e903de604490d8950ac2327b49249719050627c450089eb051227a4c878fcd0f6664d4936962322ca45d450189ef028245b4106848d098a62d485097ed2c225fd4b5e562394020e8c907561193d25144a2686b52c2156e64f6971905120a0c4f895e113d2643c4f78141140228fc92483a301d256e4bf4823b259556e64f68a012e320a0c4f88a3f074603a406095b8abc32804af09165089e648c4fc921b2c42280492481412c45) (q (ReplayFast.packedGroup 6 0x40744f487a7231a4434aa3914b0746038c0728ec322a6489405b914d2d2e637ca905225a1120e8c4f4939f2cda2a2c4f280b32d2e27ec87b8fe52f3d4e7e4f686bb270545364f495bf229a27e2a5fc9e9297e14f450154bf8f4e1f84a5f501d93d21e9c80e98bb13d5653e4f4994f0d524bcac5dc9e90d4a1ad4979501d93d21e9cb1a5693b2a22814916c3f308195a5e1d192910a7a5a5cbd057cfa4ae27ea7acc9f30cf61f9ca4e5591a21e279c2cc853d140662ac920959120d5461629e97f71405499620483bf079649948c256d99402113cb6c5577a2da4bdaaecc8d126ce57649c082a1308e280a91ed10f13e54b5eb73908932f6177cc5b89e4aad355a420854f38d7e50faaadca010722556abf7c3212fdd528e91d9244a097038c82580e4ac5b35ccb165283a506528ab8dc9ef018227bc81e927d2e354d7e8a5861f01c54406a0a804b01dd563e8b698d128f147f63ed98f0b20f544c3bf4f53a2da6344a1e504fa5c6413c7a9571b84025c6a819d12713f5614eac6925130a565cec4590eeb0470d0c96357f58ae215f44f289f900a6423a9a1cc5d1dd63112b2ec9e900b6624cba9c24723215b76bbe96dca7574eac4f45375a11202aca1e4f87874e3e1a9bcd34d26f226daafcc1652bf15aeeba39120ad735f5c0744fef9fde40ea7c1d3f727ea33449fe92e51f0562cea7594e931665ae2b7ad3d5198e46f49ed90ed18c24f4c6619173279241949e694dd20ba48ac6b193df21ca310c62e9943197e4fdc8db92df1abe557c6bc96092dea417cbc196baa66b2794b2f92bf081a6044aa783f5266a63028edc9e50d7e16748ed568b8e7e5a2a887d10f13d5413e82791eaae0f5c1c4dc540ba81640f2c6bc7390d5e4c52b95d1f901c560ee22789f8aaa3280c24f921c9fcb459490d8950a33f152429e919ea88b51147f29550a21f2804924910eacd759ac4f7510fadce443c3d689e90f5e60ec4f1923f02824e74b9589e522da4bdc35f840b0822486ccbc94ed25fe49e49dd98d723f24dd44f8906b20fe16649b258d794065b9c3d689e90f5e4e744f286bf0f4227bcc1d80e931ae08ecba9965d20d55d4e8b689e324b25abc24296c2a21f278c887975307464d0cbfa982301c65b9c1d1975313d21ac48a5926713f25afc026997313f55fd6b7389e32e5a102c4f486b1307665ecc92943d0efe27e4b5f97f5256627ec94e872d2066641aba9c3a326865d4c9ce96e713ca1afcc11983b13c65cb4afe96ab23f95d4e1d196e72686278cb96840b243660ecba986c10d561afc4f2958f310265fc89a86672201563e205921b2b1e02ec051935cab1f5b9c8fe907f32fd5d4e4f183a32dce4d0cb96997b307650f4ba989f92d7e563c4fd5753adce65ec9a1877f13c60e8cb96840b24362544a5392413102247c9becfc126f94d969b291f92ea55caebf8983d2e5627e2987c9fb0b421cb29b2c3c3020651029a1c9e3221e5b9c1d193430d6227a48b69365307a27e29b2c9e322da5f64cbc94c2a687278c88783a313c6637ca5396e722da4d0c4fc9365261e51729a1d7d92fe365e4bee583b94020e8cc1d58338a0260cac1dca01249260ecb7397f113d21ac43d6814113c6529c9a1935f21061c3c8a5966929e6608c07154f3adce27a4358930f28b94d0eb7397f113d21ac483587ad0282278c4f882872686608c7f689b0a6875b9c4f486b1294e257c9a1916528ba50044ab5343a2da530ac1dd7f12dce65ec4f486b10f5a278ca53983b13e2420c387966928ba4c3ca1e877f05121ee4854530f92be50044ab583badce5fc44f486b120d6529c7c6997b0f5a05044f1828304fe4274c4693153076257c7e0867d0d0a4c3cc15903f0ad6530ca0e92e2a61f40d4987934308155fc692497f113f2113c0a089e32dce53ccb1592d700b642240548117023a047cbcf80e513ca608c91e87a1241e52544f782430476127c25198350a22091c50197432aee3d64be789f1296248b4b6e54f3a9e65fc44fc844f2d2645b49b254f3adce1ebccbd97f113f205044f189f105060a1ca79943d13725cb420597f5256640bc80e9134aaef1afcabb54f3afe227e4227916d2fb95fc692481412fb25fc4a795693adce1ebccbd89e32d260a3414493b928f2280c39b993f13dd5fc6b7387af32f6278ccbc81412f3e5cb4bf889f12d2662ec144939f13dd5fc6b7387af30465fc483f997eb1775e7c4f19693051a4ee4c9f8a02ad273f3490757f1adce1ebc13f918d2fe153ceb738141273a2794c9086bf13c65f64cbc979f2d5641aca53907f2e5a53cc4a8895313e2246481982832fe240fc8448fc1287d5a6e4fd95eb1b2e650c662917327c24f2ca708cbf27ee4f24b65922b25be5a6ccc98d5f1b1a419c9fd93fd2d255e7e8b69494ad5b091c4f75375acbe0f0c501841107da55529aac919207d56dec2c942cb16b5d1cc2556d191a6629ab2ad31b13e144064a9902f13795c1e8178952aae30abc501539f8e6e51e297bd6150a1e26c285acf571e3a42d2b73c9ed01565b9abfbc9dd27d95b9eb7397f713e6051492489ed1402425c97b939f13f20e7cb749571292a102c29391652e0e44229cfca01074627b4bfb89f305125b9c8d39249028a5154a4a81a3273d4bde4f68a012fee27cc14496e7234e4464a119859028a492484b936728aa0f0c1e783d313f6) (ReplayFast.packedGroup 6 0x43862f985fd21c15e0ebc1966713de56644f4517982f645e44f453338da627ba9cac8d727295b4e5018ba52d125efc4f883ef093a096c13191169f6b3ed410d848722da278c92c96d313d24cccbb082d32a415b4e4f1966d0f4e522cb69978522194cce4f5848722da49644f18fb5042e0e8c8a389f92666516c5569108a667278c88789e7284a597478f8fe512324cccaf89396aec3278c88789e72a8e1a04a45865b2c565094b2e8f1f2ec24e5a7dacfb5059249b410d8f792ff20e8c074954713c65272bfccfb5059249b44f199349ef33de450189ef1f6a0b2424789e324da5274aa380c12d2d419eb368f1f0802444c4f44fb59ef2280c4f7849f090e123c8b689e32dae4a4488b934d1371522eaa383a32cf5516eb0a83a32cf64e14a2d4f79b1523de4867916d090e3d346cb89fb2346277cb2c8c53043e32dc10682170436443c4f3848f091a27c467a827d1ff249649a6929b24da270ca5883a313be597488789e72aee522c5df88d72c162e9ca7596df1a4631b49ea8cc70fc233448de93db279627bc93693cd27ba4fac76b8e0913d639d420a95e92fae3cfc7da903922ee399c4f48c3b29ce5664c2990ed1856587c6308c4327a63174661994322e632fc9e493f7245646dc6b1998f25be4f7c6c68d5f2abe4fec83397f920be4d249fe90ef1dd64b34bda96438b32173c91c565da436254a7dad26d0fc259ac1d1910f13ce27bc4ef99972fae12e4073924113f201347da965ca917551c34083a32d735ae4208529ba5365274aa3865b322a0e8c8f5948a9ef345b424389df315227c413e8ff924b227244e2949d2a8e0e8ca45d96312a55aee93696bab153277cc545659890e278c88789e713d65964c5489f104fa45b47fc897d091a522c7bc903d20b2496410d96432482270cae8949d326a4f04aa3865b276e41ac1d189e5225a5d26c5b89e8ac87121c4f19659315227c413e848d29163de481e916d2c8627e4ba4916d090e443c4f389f9073e3d344fd834313c65964c5489f104fa3de48fe96432916083410d84b725ea1f84a5f949d326a551cb1552f5891a40f485092f51eda27a49678fb5a6ee2792ba4c39f1e9a27ec1a1925913c659ecaa3920f293a128cba45659891a522c7bc903d13c647f4b218a030a7a126cb2c89f9073e483a7bcd16d13d6121c88789e724b2234446b89e32aee3fe49a68f4d13f647f4a45848d20b63de47b98f7f2efa5d0ca5394a113ca4da494b89f92cda509478f924113d2246481f8fb51f725264501853d2cb251bc9dd84bb093e0fac202931f13de1ea4c065499a21e279c92c94a10ca23fe44e1986d04fa5742b22d77d2c893d1e7bc8f4720794a6e8e0949d136227ecaa39425074659ea7b1c9eb0b4252828fec9eb090e45b493682c904b227c438895d1a21e279c4f192592942196ca4e564393c6590c164926d2ba25272b21c48d2916590cae884b9098208348fe912113be3d8c8b6848713d65df488789e713be47047bf8f7324b2459478f9615286a41fca504f63a07a598c7b189e921421f84c7851fd84c23df44f8903d2cc63d8c4f490a113c647f2ae8c487098a13048b2916d1def551cc91996324b165a6cb490409e9b443c4f389e321ed5fd653799511dd30fd4208548b841a086c243848f22da522c8b284c1098a12e477482d52fea3c7cb3d57f5890e45b492c4ee993d65b5477497f513f63d3485089e322ca443c4f38ef70fb62ab43f089f1221a46345018261038606fcaa3911701c603a41fa83f31d3e574450289f9008e015494d4ef7a2ca5274aa38f1f2cf649627a6d16513d65b547a6910f24da3bdc12c94990526280c14c82952a0e53bc0e58eb90572278ca4e99352a8e3c7cc7d961ca91727acb6a8f4d090e443c8b6948b24da0b2477b825929320a4c5018299052a541ca7781cb1d720ae424f853d0746483aa45d48b13d65b5477497f513f6083424783a32ebe577c4f790a12332070c0df84b7282a59b41df8faaa2ef443c4f387b322ed3eae2058415029650541f49330abbf27c42438ee913d65b54bfa89fb041a443c4f3916d2ebe4284cb793bb096e5d1c50189df29322604aef955505aa3eacb0a88d72ad15b5638896d4aebf121ca45966d0f4e45b4baf98f313e2467c88458f384fa45fc501853d241d5d7e243948b2cda1e9c8b684b72213278c92c967b2a8e0b54886566d86863c7c49289f8ad2710341fa9692a917085c774848713d24644a4581c52e86012c4f25521a93a2ab4886598f9ac6663aa45cee929160b4c8c88ebf1dde443c14982992a12077aa4cc9f10fba27c488789e713be577c4c0949d0c925262bfac9eb221e279c2d094a0b2df65bc4f74ec38d6227b413e9600ac5f443c4f394bf203a27a41d1962f1d864594c6f97f52a413b0e501910f13ce3b0c0a689e90f4e443c4f3962f312e1f6c4f8901d14063b0ca5f966d04fa44244f483a30afa27e4a10857113ca1034baf97ed25260facc7986e9228626c4ba8895f223207d481c91df079627eac79d8f328b959b64f389e90f4e27b42e8939f2cda1ac44f5562fa03a27a41d18a03221e279ca5f87a7229662fc07190892c5e45344f6939f268e1ac44f5514d8746452cc5f80e501c645348a9562f8746452c3d398bf01c6422454c96692c5e637c90889f926fe123c87b95a113f60d0cc7d4ec3a97e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbb41df989118c24f4c66193e727b64f2ca7092c313de56640f5824102ee49f4c45964509ce365ca5888d924aa410a961caad2a42524caa392c2aa0b3dac50189e713ca27ec46c984731325f7c4be9547207e03948118247217212c4a81950521623d2c0c755e993c627ac05589e7016227942cc991726ee27a48bb97dd13d602ac4f380b113ca1664af4938b307a27e48b283a32fe25ccc7f288872f9e280aaf4d1772fba459496589eb0156279c05889e50b321274b998a02a6ab091c0724ef793d602ac4f380b113ca16643b2906ab11753acb6f90ed331a331c63093d319864f9c9ed93cb1856310c62e9943197e4fa49e4922b2abe4b7c8db93f727ea334466793fd0f52492c8778b8d31153c967838f0f2bce0efc7925717ae2e5192b41d21b24ad4886324949c9e8f5274aa380e4a29f27ec46c914ea8af45dc25192caa8b35164a2b4f3da11227c44f789e724fa3cf47a38f772962495491096832471516653c9458b08f2364c23504591161654822517793c645daba0d85921125d029d5c6b12755522e4f388d70ba6511a8dcc9e711a246e297bc9ef282265ba8bbd177090e45b497b910f13ce0e8c2a495471e9a27ec92c865b2916658cb5099151dee5094b83935513f14bde8bb910f13ce4bdcaf489e8abdf57bc4f858a98a92053417455e99d925d4297bd16d090e3d344fd917725ee1524af489f906860e7c9c255e9a2ee0534af49177090e443c4f3854922da4bdcc548f4d13f63ed41d19385275e44bc7b295cf13d63f94a12965d2c0e419cc4093970b3227940259133232243cc3d496aca25f121c88789e72ea245dc1d196a11ad245b47a689fb0a924bdc9c28345275e57a470488d111ae44bcc548d97177e39d424782cf2822589c76f89ef199e586cc788c3b305a207c7f2942512a22e34b39913325fe1e84bc18e6729da246486996df0a4e32dcc058c2b2f7e40fc7758a0330624f346218edb26a2260476b8c63237643ec4f88cf5331243e46648cc332c20a74a6e8cbf237a45cc8da89eb27ee4f6c9e493492c0e46dc82e90652132418c9f994e1253d57a68bb854922da4bdc1d1814d082160d6ca89296b1530e8cc549177090e443c4f397510a9245b497b983524da3d344fd8fb5091e05349c296a10822658c7f2942513f257a44a8970713d6483c05089192eaa5d1c81f89f124fe446cbd155e9a4da4a4450187e1252a1f74af4933d241162a688789e72ea245dc4f48ec98a920e8c0a696a1280f658ca035177a2da121c88789e7238227ec8bb8ec9140662a47da848d1ff25484a4e8981138649b494a92e321fe279492089f9073e5e128bbcec9140662a4243916d293a45dc7fc89c312a545de7648a033152121c4f4949d0fba4a549368fb522da486c8bb84bb096e60e47fc9259269a58549048f3f082960e67648a033152121ca4e87e113de129425187dd252a49b47da848f091a45b481c89eb307203049c5919925e242b4770903d2f5e4be4bbe94a6af5f4d344dc51779d92280cc548487221e279c4f4949d252a49b43f087dd19ea27c466889ef1872348c7da8bbf091e12348b6910d22ee60e45c68cb71cce492cb6b966b2f5e5f0c9e697bf296e5b7ca6e904121da4fac8728c4318c6662466391bd27b64f2c63691c127a627ec66195eb22e64f249158d6327be5da47759351328632fc9fb91b725be643abb4c9eb18465da4373977d294d643e2438e75091e45b47a68d9730623824af3955e9d9314f4c54952122da121c76498a9293a27244dc4ec993de127c243848f22da3b249368ff9269a445cb6b92909d9362a4a4e4f7da4fa45447be9120b15327ac243910f13ce551c340848f3152280c8b691c113f65a5c0508fb50a7a0e8c0748ecd1d923c3cb0e89ef321e27a496c89f922664de490d8f1f1232247c7e19707207d4de6c548a032a8e0e8cabb97ecb21f59b43d3990f291642a49369379241162a6243910f13ce3ed48b698a913e259644f5917f13de07ac80a92f120d6196c92c5015acb2443c4f389eb016227942cc86b320d55966b2c9547221e279c34083a313d244cc4f589e50d5a443c4f3859920d53f0e4f2910f13ce49642cc86ad0e5a195c7e15659aa8e443c4f386812cb247acba8865b074627a489989e5322f645c4f55659aaee59628fdd17327d2334465f93b3196d5a7696c805b2d3959662438fb5221e279cc54965912fa27a48b68f4d13f647ec9a686810746551c24784132fda255c80a903f1232407c4fc92a325b20284108938b25863cfc76a9492a02b4054ba8865b20d547ee90d834313f259c448f8958acb3121c8b689b89f6b27ac8b684871f6a3d346cb89fb0a7a399c73a983114060b5c26084c3096e62acb2c821f196e083410d910f13ce123c92c8ff911ae62a4c19897d23f649044e1949d326a551c32d959120d627949139748a3f7348c67a93cd18a627c463693d5198e4f749f58e091dae443c4f38bbf13f235acbc289e523f64ddc835991513d230ec36298e12c665e0c810980b1aaa3184a6f93d319864f9c9ed93cb1ac235dc87a805b230e60a45c6989325b23cbcaa397bf2a426442c14c9f113ce1a04c1499350b9e49b491c94b1231e5ebabc2c9f9009a423a7dac48722da3ed47a689faaccf052c09e8a04a73715f49cd4fdf9ec63edc8ef4fdb93ce3f6c7ef85c72e15) (ReplayFast.packedGroup 6 0x31849e98cc91856310c62e9943198a4f9c9ed93cb29b24f749f58cbf27d24f249158d6327be663c4f78cd1249649ac820918aab0f561c4f5912d2311533620a8a47081d58f6b1e94cca7e3417c9f894daaf4b171cbd256c58afa5b12b6ad6d52c895cf6b9e89e69fa7508c39b9464b30b02c411857459fb25d127d3d48b1f4d5cf69b6973cae0b27e4940871f2e0a66148ae8885203625547e99468aec7490497189f9073e5692c4ed89d234d582eb058ba4ae3b0f341e08a03252264b481c4fcfa2ca4b8c7e78950a8af127ca2c596b93d245accb54f558a925252aa9d5531eaa08644f596e713ce581c8bb89e92aa66164a2b8f55042a0864b7389e70f661e9c4f7971d2fba278c1049763140645944f7971d13d227ac1d196152d0a27ec1e883bf07965874a0a906b2a8e053407385990b2a163c4da949d1eb2452c4f2926d0fca270cac4804d2332256c4fc86d72e7d5c761d1840901d25a1406080c92c2e27ea7aac3a328ae58544f191771eaa5c744f487b30f4e1eb4bb189ef2232280c0f589f1252a4e8c2a1908cae3b554cc2c816713ca5c74924986113cd5c76aa9816713ca61648bb971d30c2279a7aad55330b202ac51089e713ca6186c3089eaa52b446494a823b01d2551c0a6949caec714f4bb15457aaa645dc4f5910f13ce515c29e96072ec627a2a2bd55330b2515c4f5910f13ce477c4fd8bbf1cea31b44f18a031eaa27e46b4906b2c0e529c2cc85950b1e27a461c89e50f661e9c3d689252f822e344f78cd1196e399cbe1924b279a5b7c876998d198e46f49f28f510a924904c188d231eb23f24a048e0927d64cdc2b78f8129be50ec86d94010dae41c4c898c2121ca3b5c7758c4326a2318c87d9943198647ec65f93e127ee4f2c9f196cb1ac248ac96f8d771aba43d4b164f51aaa627aca2b910f13ce581c4f487ad196e31b461c8bbf0f4e27bc3d98b8d30b2477c4fd906b0b322794be097c32dbe43b4cc68cc7279a33448de93e5219e39d473394e724960e8c51081652cda41fc50191a31eaa35a44fc89e322ee562c7a897bf2efe57fc8208c610046007c87293d301c6039c86a8c432a8e05340609415279e3174a4e8d232bce43bc3ee93eb19ea3824b4d506f9c1241ba7a3d26d04863d1a7aaca032aa661644f5910f13ce477c4fd8343073e278c8bb906b2c0e41fc2cc936913d227947aa87b32ef6059417794192bfe053481e91ad293961862cc906aa0af288488c545793d6554cc2c91770a865c744f3945720ae5a144fd906b0b324da44f2816508de3d42a2bc9eb22ee150ca2b89e92ec71e9cbb15457a2ee554cb8e960713cd3d468bb95531ea240f4a2b89ef0f4e27a4c3097dcae3b5b9c0558141247e1eb43d780e313d2069cbee5057a0ae443c4f3505793f227acaa996070a86280c82b95470746102c4f1955330b245dc4f4971d2b1262b64f5906b294e1684b8ad71513f5415e82b854313d6554cc2c91df13f662b4771960713d13b8eb36952187464e12c56c9e3315a45dcaa985431ea25274a90926d0fba4a544f88ee309ba3b840b2816113ca4ddc4f44f519ea25f72770c9ef28ae40f2771c9eb30b2145c77192f91eaa5914a5358ad850a0a2cc5650578a8627ac4f1955330b2415c77091df2c0e529c4fd89e92cda1e9c4f783a3270a515ca4e903d24da1f7494a95592efa4bb497c4ee1a00e402c4f5985902ca05847708ee713ca27a42cc857510561e9c491944b2876510c7d18fc51f023e3c85f86e32a361b92aa9c9e32aa56466c8c89eaaff735cc6c790f513d65e9cb448c6d2c125fec82f8d6f269235649fe979321de3bac96699370b32645cc0e555393d6554c77b83a322ee5ca4501986d234e5194a118a591f9a0a2c0a6880725765f74a018fe513de1ea4b17976101d13f368bb8ef72aa65ca4501986d234e519452c89f107464b2cbee94032e8e3f347f289ef293a1e9caa389e901d25d867fb8ecd2f4227eab94d55322ee5ca4bb0987530db1e84bb15875ae525d84c3a95531dee0e8c8bb91a728ca145494a949d2a8e5fb47f297dcae53443c4f389eb2aa63bdc1d19177029a5ca48d3946504fa0a2ca1189f130da58a49dc908d0e121944c6f98eb200e58cab94c7ad0f5e1d943ab87692d5627a493089e4aec3554c77b917730ea5d84b9487a10ed24b2c4f796af137a27c4a07828504615ca688789e722ee469ca32828528464a544f8986d293a5abc323972931d624f48f85761b0ea443c4f38ef722ee5d848d39465050a508c94a922130d95d8688789e711b227ecb0a98752aa63bdc1d191770f5a1ebc3b287570f425aac4f492cb2fba41ac4f789e52ec23f94328804b2f82527420a986d01ce49b4ba39295050a5b0ac3ad10f13ce554c77b917730ea1da4bee92591ff24b8c4e1929aaaa73bdc4f59177315614f42a485432492280c4f398750f5a1d943b489e92d0a41ac92c8ff90cb652744e189fb2aa64ac2c3ad1a728ca508c52c929530da27c4c3a949c9def31b44f583a322ee422405580b7014202c44f38bbf2bce27942cc8ef7196e4f347238e672bd262ac29e85490a86280c6918e752b923824c8b9377322a52848c2973313d230ec8f5957313f235ac8b2921b228e016ca2c919123de3bc4a4b93bb1ed63aa479691f127165efc4f88cf529d65b7c876998d198e4f749f595052bd6)) (q (ReplayFast.packedGroup 6 0x2cca1953a1874614f49d051e79aea35cc79c8d58a5fb391cc189141139a4bf2c36d52313da1eb44f487af140261b454291e725fe56241d187a113de4a54c2d804b1e8e548c4f687af0f4227bc500986d150a479caad84850f5a27a41d1985b248e40e41e0984b09be012c98d92ff277649e4ac490e322da4944aa388052fde48649aa989f2fae0fb41238ec122be46448e7985929621f2c9305251aa4627b4500986d09061ebc1d187a113de1eb44f48a8521c6612cac491e725fe49e4501931b30b6012caad8485248e40e426f83c1221e4a54a4e87dd24a24864123919130b23dfca588f3f08213dfe4f596dd294d49464f5848513de27a41d1924720720f0426f804b0906279c0a5813d24a25b747bf92551d663d0c8cc824723226164a53519980960e8c4f7919901ce614c0be818132aa3dccc1a89fa9eff27a44f791cf2332614c0be8181038e3dfca5c8a04a39f27a402582472322473c7888eef038e3dfc99894b987d252f2928c7dd090a27bc4f492472072137c025848313ce4be4a588509021a3d0c92882472322473cc2c8f1129723bd49988eff2d0a4a5a928c9ef248e40e43ee94b11e8604344f3925500964664073925130a6493ccaa94b91dfe3cf2c2dc9e52a4627b488796ab13cd4c6ea9189ed0f5a27a43d78a0130da2a148f392ff0f4227bcc2583a322da443c4f3931b047208ecc2d804b13ca5e044f5585ba322039cc2c908930b5479eac4984b2a4627b43d089ef0f5e1eb44f48a0130da2a14242848322da443c4f384b923ce280cb35931b13d65e044f2973f13f60f4422789f922ca07ecb31928520b60e8c4f3924132f23f9449e94cd30c244d493d940d2a8e616c330864b240d5fbeaa38410acd7548c4f6966b24da28043d689e930da2a14ac49295293a551cc309978acd72804887952313da1e843d787ad13d261b45428483090a27bcc2595890972479c5019295242a4284b3580c7309a0314a0a817d24fa137cbf797d71e760fa4ac695472cce071cb7e558da2ca0e8c542840b30c256340e399512e7e27eaac6c27b0a1252e44a48958adfb5bf4a5857efaa4627b4500986d0f4227bcc268a8507461044c25952313da2804c3684850f4227bca0a84df018a61340638a85221e279caa3814b2fde52f492a810d299a65444fd91ed0ec25a128f3d165074627bc4f384d9055e479c063984d01825054948935b0a6a2524ac690a102fa49f47ba8477021a599cc308958ab1b0e8c0fd966308f23dd423b810d2cce10428f3c9ef055e13648b291e72b1a48540cf81fd01ca039c94895472112459c29a894913d62564995921b29995626c258a0130da1214542952313da1e844f795890972278450184d9055e445c9ad9291282a07f490a5589aa4627b4500986d150a5622c25c9e330da13ec4f8952313da1e844f787ad13d2280454290e3090a120cc2584b92aaa1f74b5d955725c6280c23d971aaaab4a54aaa949cb0975554c3689f12a4627b45008a85252a49e4b7e8a02aaab61b42878a01150a0e8caa3880d0816486ccbc986d0a1e443c4f38a01150a548c4f683a32a8e104440689f1090a45b493c92ff14064eec4c095552fca235c4de50818f8a1cb276bd1ab1dae280aaabc7dd2aae4204c2552478182491a871ca01088a128c97f56fd8fba2784a4e586daa4627b43d689e914024a54c368a032dfa150cbee89e12e7e27ec1e890e3293a551cb1150e3a52a280488789e72a4627b43d689e913d661b450187af0a865f7470489e12e7e27ec6cb8f591a461e846688cb5187627bcacc980b177e2e3492594e92dbe30ac6218c633312331c8de8c6d27a6330c8b993e127964f349f293eb2db235a4a7091a313f2391c222844b2dfa433c733926d0fba1f944f88cf531224f2462e922b3286663c65f90f527ee46dc96f8d5f1ae6363c9fd90e311165aac97189e5127a272c93d8dfd0b1e659c99b90d71ab24f1c6b7934b1b1641a4bad8eaf1c1a5edc70593572ede3614b0f95eb30a65054990c2f92641438e500854321c55bf61d18a00b0db548c4f68a010a6e61b2bbcca012cc65de481e520793ce47fca47944913ca4224c57907f240e5bf2a91d55314013ece7d990050f82548aa2dc3c50a2d4a5694a89ed2aa62802aa5ca010722552ac7ac47131e94a56407880710221ebc3d69295140205344f48549221e27ac8b299232436516cb5183a313ca012cbcb5861889e27e41d198e8ae7f113c4fc888732f14a5694a87ad13d25cfc50052958f5a1ebc3d089ef101e201c408929530c25254500920f327e280cbe184852776443c4f38f5111b2235c4d389fb22be0534bf291449ea3443c5009495241e64fc50197c309f612148b6955b029a27ac4f389e9275a523cb5196af13ca26f490c9411047657babe1c9e9221e279c8bb916d1e9a27ec4d8945b243650940a693ad13d65974ab986ab2af250fac30c54914014a561d18a00ae7f1e844f787ad0f5e0e8c16982d505ae483c9aa804b13ca443cb5589e6a6ab4d548e7558993c249e45015557a4da5d1caab518b93e25a24bd3918aa6b70fac9ad5469b156500c4f7580fb1562774c079166ac8b486c4aa5311a6222802a6dd4232519527eaa3814d293d65cea7596df21da31849e98c2b18863174ca18cc522e64fa46678cc127fa492ccb9518b99e653acb6f90ed2f96) (q (ReplayFast.packedGroup 6 0x64240ee81db0fda1fac6368a0323563494704923d30b2333c4aa976d22ba44d4c75949b20b640c483f86531f1636045e094e5174a046c08b930d020252542089813035a5bb4b3154e593e25e9c61d89e919e653acb6f90ed18c24f4c6619173279248aca728c43185630840ce97dca9cb33cc4f897a727aa331c8de93db2796663c6c694d929ba4fac6b494e121ea27e493594e525be365c6af859732cd5db64fc96e713de1e944f887372052409449f902728fa5db42bd86152855553e17d954f2859407eb738a01221e27ac35f89e5317265ec4f787a5247a27c439b92bb226a407c144947922da5dac4fc891912aa40a4b71501f93e2514c80f89ef13e21cdcc6596652269407e80f8954b09744d4c658952ab1f50cc4f496e7140227ac35f89e5317227c4b7389ef0e6e48f44f5997b0f4a563c4a891652fb9563eb73916d2b1e6644c409134a86704fca195489984245e4611500ba0164044bc15621a00e4034bc14ed79abe479a932d14b009a509aaa6c7db2a9948f691e89f12492499476b89eb2c4227e4b0a8a0124365b9cc2c86b10d7e27a44f2844f00a252248c881db03ba43ac501984b22160e7ca4b840d245a3aa40369812b097280435889e9089e55dc8fb50eb93ba423276bca012492486c0a283a308155db62fc85f72eda4aba932c145249248fc9324f279e4e27aa87ed0fd140141f67ec907cad2758541e889b0a73b04fcb7386b1273a27a2866c9f326ce1fe2918c9f124624332857c9ed13e21d0c85750bda69a42f2859c9e513f220b4859526fa4de27a2b5cca852d715a96b5289ec9e4f3c9c4f4565bacb627a2bfad7f52d253fc60cd8ff0ac7f58fc500571d8a865c72ca7d94f2c694d969b289e6a08b19fc8225457a8ae28027aacf5514014d6e9ad8a02a16f42dc4f25275a4ea28028bfd17f13e5635ec6b89eca5574aac4f452239fae488ac4bd86d312d448e89196e6a8b35164500589db13a27b28edd97b23b55b464b096d0a6bf551c9af4f059e163c12b07d60f2dcd50ce88789f2a0fb3f7483e526587aa5b92b84d0292fa1460e4f9986d230549ce1ea9126a3ef28041d39398a03f408c80f91f6accb40a4b325825a1da60949395247829a4eb2c43d88713f149e6be09290a0df616410c943cac1f583c4f551af84fe5a32838c14d06860e84b3d58e193d61664c70906aa28750f47dc9478b3071b2ccc19142a66f486c206507da0fa3d644f3533593d21ac49a3522da45a4cd2a30d36705424e02cbdc5d132f564f64f6993d287a65eecbd89e6a68745cc9f48cd1197e4b949a19942b31327cccc49454a2b343948ac8f82a57f4afc81c583f940652b4a37849b307d58e64f4943b152e5172bccc14d13d225444ab921b126a5e64b1c964ca7a327bc25193d0a5ab279435e883125a94e264f9829b2712294ca30594593ce23644d990430f9a3d8aac4d86d23195a2e4f685d12d154e6e4f489252735631ec63919c9dd304f477458c99d9a6322b06d1b32465565e91c91ed2b2d436686c903ead730e8c24296b8a73b4e74b06587193ce1684c3856a5b13a51944f8942313025a92b05d60b174d5b2e9d6943caab7443c4f959898a9228029e2c9fb1b2e4f127accba72ba62e927a3c9f3029a15048eb57a393da0284bd15523b266435ac36cc6d13d661b473a952313da1eb44f487a113de566461d87af171a32d48878bbf13ce399c50092951a46278c7a389f91eb226e4704934d33121b0435591852b2a556c50193132356539c723924121ae4754c10918aaab71aac36093ecb313548c4f687af0f4227bc3d689e913d6443c4f3986d2d56279450089e31eb20e8c70489b113724a546918cd1196a30ecacc980b177e2e3492594e92dbe30ac6218c633312331c8de8c6d27a6330c8b993e127964f349f293eb1e8e35a4a70955b13f639d483586610cb61944848949d174e27c467a904127923bac9159351328632fc9fb96cb25be5624ca24f599e8e35a44fc910f13ce548c4f6986d13c6556c6cb8e750f5a30ec4f487af171a1e8466889ef196a2efc94a876313d641ac2ca858f12be348cacc980b249653a4b6f8c2b1886318ccc48cc7237a31b49e98cc322e64f849e593cd27ca4faca7096ab1cce28049d08a03248260c4bfb8f59128e24f48418fbb266e568c67a90db1ac231749e490711aee650c9158eeb21ea32fc6ae90ef27ee35cc9fe96cb1b1e4d2496f93fb20be41848d7906e9e8f61b44f1952313da1eb44f4910f13ce280422783a71e8e49e43b1895f2f3e491c8c2908319e949e6a9189ed0f5a27a4500844f24f2280c88789e730da278c1d38f472ab627ecb5589e5252a26c44dc92412b1224f4a4e865b24f53edec8a8fb71f821984a1f5279aa4627b4500853d24f1491e4f5952313da443c4f3986d2d5627944f1955b13f60bbc3d689e91402113c3d783a71e8e1e844f792471b2e012c6368e752b32492c61d8b8d19a22efc73392951a4645b44af896127425e7cb849185306249948078fbb2866568c86d8ed71c1243aaaadd1c10ec6477a7a3d6ab13ca27acad295a713f641ac3b191c0a16f0be4059942cb26735846ac8d773265494e92990b6a0df362c837585ba41a5872ca2c9ef1cce28045019313093e0abc29e91ab29ce391c90792131e92598c93e9944ab13548c4f687ad13d228044e19762a867) (ReplayFast.packedGroup 6 0x59563a19654b21b279405883a1285e643407754a3a94627babf3d44d289e408cbf352bfafbe50f484497d901c540be81792bf05b60b6494a98ad24ce55fc8b858ada05e27a495f82db05b24a54c568a992ec655fe500957f13f162b695f910f13ce278c81789e905b60b64169929528ba529c9bb91df315a27944fd969307462802b49c9e308161034abb8f332d260f2cb92940112ad5c96b92895f13da4e8c5108f2922325f64b6790f2ae4b257c4f680b1234d5d8e88789e713c627a454c8a0113f20e8cbb1916aa2e3443c4f389e313d251349338a0113f265ac1d19763b1be5d448e689e526fb50f4c9e90891f0d588e4f495bf24cd50661d19418a05f4afc835910f13ce16644f291df13f6529c4f182db059e0b641699295205e588c8b6937d2c2a26d49a68a012ec6638c8b8895f2ed65c944fc93151f821f1c9f691d530aa51bcb6a83ff08965e7a9beca0105a60b6416d92bf205e588c8b6906b221e279c2cc89e513c64a54c71917112be5dac4fc9725262a4df41d19048ae4b45b4b9281b12fb9588e835910f13ce477c4fd89e3252a5a4c92c8661287a28048bb83a32c4540be95f906b221e279c2cc89e505b20b4c94a902f1402638c8b891cb287a1dfc0b394233309472e16c82d305b64afc835910f13ce472c94a902f140216644f298e322e2278c4af976b13f259949fc93a926fa0e8c824502f940245dcc46917113d93ef64f08fbd2ae5472e89b91caafbf27b4cbd943c9d5b27b4bc48eacad975b2c4f6537da94e254c78a937caa9f63a44fc5321a36627948a283ef265a03bc8e28ecb264240e2853d69701de3b2c85352bf93d6616416d82d905a6443c4f38a01257e27a40ee81db13c6553c35f86c10d562794bef907f0b4227ec02590b707465a74cbc8953310255ccbcf9191207e280c81789bd2c2a59ec2088ee926ba0cfc9968ea2ad3b486c35f89e513d2012c8b886ab0d82278c88792952f5a5a74b3d880924b226d4a47984331be25843ad90052776255cbcb916d23d6253c50198b92e125014c06569da43644e28b8d10f13ce0e8c9d657df93c665fc8879837a4360e8c0259963306e5e5aaa7c2d305b20b6c4f58a01257e27a44f1910f13ce61644f69177234e4a34763954f13ca64642cc86ad074602dc9ae96152fbe45c490d969d081a27e494893ed1405553e4f6917731c627a295fc6b113da45dcb005791af224afab37c9ed27164652abfd10f13ce0e7cb5057ada21e279c4f198972f2d448e90d9796b17325444ab921b205e59ec4da5665924a25441d198e8afb3452c0d7944ca03f0a94150915ab0633994c1859219f0e2792abad575207d50ce3879334b20f641c98a515ba49228041d189eb22b6443c4f98145140250cc4f889ef2dce64848b6895f2f3e610cc6f901f268e60f40d690832ad627e4bec97f712aa280cb2f849d2e561e94aad9665212d407e4f8900d2ad5648688789f3028a2804a1996e713de27c439b992126ce407c95d89fb2d7e62e44f487a322465eb4b1a58b9a21e27cc0a298b92afe2792b5fc7a5311f65ec3bf5921a21e5b9c39b90972ab651eca1f906b0f4642244f4962b316e038c4fc89e522965f64c9085532ad62464c478954a03f443c4f9814528665b9c4f789f10e6e4d9c95d901f13d21e8c3bf9635211265ecbd6501fa2b6443c4f983d3286605144f8901f2ad65afca12840aad7f57f488789f3028a2774b5f9145140627e429383ef07d6247cb37920f28ce27940d181ad2a9d407e8ad910f13e63bcc9b383d3028a27c44f796e720b2407cc4089dd2d7e451450189f92a020fbc1f58919241e25540d696650f4a5caa80fd21b2092105c4fc95012f55456e88789f3028a28044f8946322b60e8c80f90dd241e5e7c9dc8a030a4e451286ed01f221e27cc0a289f113d65b9c4f7873728c64d9c50083a321ba257cc2196471406149c8a2564793e227744c085292c8d43768b2910f1a4a33cc66789f324b632d40a28c6d13e227acbd393d5198e46f49ed93cb279a53749f58a012dce27bca19955b07462e348ad8e7528c6399c39b947b287e4ee43d1908914064c4c4f48c3b01c6437415582a92356539c22798b908964b5c9d6914b033e015472389f91ad22794c598bc118425f64a7085cd32425b7cc0591411856318486b8c4327a649ac66192df22e64f249158fef1c1253427f7c9f932fa3fba80fd10f13e605144f58a012dce27bc4f8943324b6556c1d1915b28c61cdc4fd901f22ca4ef4c21947b287e65f43d1908913d2038c22798b925ae452c4fc89e52fb217347f7c8251fdd4ef64f78a01221e27cc0a2915b2dce27c4a19925b2ab651544f5873728c64d9c1d1901f277a10442938a0313ba26049dc895f2c8d4ef69dd83a313de5b9cb0a811f07860f3c07493bd2072030c99387a313d2113cc5c89f913ca5f64af1501fadce556c5008737241e5e7ca3d943f27721e8c8448a0313d258acc5b852713f22794bec95e32c2a1042aadd97b26dd50ceb7394330d6227aaa19d24913d25b9c4f789f10e6e50ccaad910f140227ac35f89e531721e94cbd901f26ce425ca3c916d2b1e4594bee558fadce563caad89e92866443c4f586c10d56565472389dd2626399c4f789f1203e55341468e7529ce435c50086bf13ca62e4cbd87370f4a4d9c84b947922da5dac4cf8961196a)))) (q (q (ReplayFast.packedGroup 6 0x4ee498994e722b62804501849f0586293c61d997b249231b4bd589f9306651a4c0b89fb2da2476c784996529d6440485a9985287e42940ce92feb30b36547048d2513e609fc6798289196a27c4bd393d5198e456cacc980b18c24f4c66193e727b64f2c9e693dd27d635a4a7089f9140646ac66891731c8e07741618a4f2dce6164cc286c10d56565486b90af023e048405195491782566cb6f9928a15f456c501849f291a50b40cd996f1da63bb49489811215e52b477f82072a164d6285ad0b51eae494a880c27f22b6293c08e83a31e6e4402784c9f31402456c24f97ab03ba076cb738f09072a3c647908f1d31b6604420881a3033a06b477e83f5248a65bc9ac943f069e6614a7b942d267642bc0079154b02f443c4f9827f13e20a344f597db330627a4bb293b914065b9c144970d32f60b0c8ad8a01093e4924bd589f9306651a4b0798171e423c74c6d81a3033a06b4a16924529e5605ebb2960f07a6660c4f4910f13e65b9c161827f22b628044f8828d2fb64ee4501849f24920a24b868a4f302e6644a5683f307ea5b22cc8c3d32492147c1d18410b02f280c24f9201302e0fccb64d6c9252160ce88789f304fe27c414689eb2fb64ee414492492dce26e4c19999124824244890894322695c36cbd87372e195b260ee920d2d9250dcb558ff132de3b348d45765a21e27cc13f915b051a280492497db2eca665cafb89dd1405660ecc197db2dce1ec44f586b12fbe443c4f9828924920514a29901f140627744f596e70d6241ac88789f3028a5f6c4de93752c9d660e88789f32fb65b9c3d889eb0d625f7c144997b0efe660c4f890eb203e280c5008ab724b657f4165906b2e5a4a744fd8f2331124ad44f286672af65f0494189b09e475f6cb9692491e4653b490d916512a1496e88797db2dce1ec44f586b12fbe492492d59838f8e529a875d6e70f625f6c4f586b1221e27ccbef82892492514c887814513e54ca63d29328afb74924b73916d221e27ccbed89f92dd24eec875915b04fe27bc500895f028a60f41cf945313d2637c9b387a3330651fc3ad945cafb7443c4f990eb22b609fc500814528a6407c50189dd0746637cbed50eb9402443c4f990eb235e0514b4851af9406277450190eb221e27ccb73895f22da05148d7945313e227ac8e9963323d663bc8f951d3a21e27ccb73900f0e7e474a875d10f13e609fc4f896e71402257c8b690eb1f36420cbfb8a03074650127cdd0eb221e27cc4f596e71402257c8b686ab2fee280c1d19404a1d7443c4f989eb2dce280413f89f1051a45b44fc96e92776127c87586b1307a27a2875d6e7140643acb0a89dd1302257c4b0906b2ad6199cc40893d1f35665e4f9853f203e5d928d7d1af13e53d16b1c97c8ac071ec4bef56c7ad8e4fe488789f304fe456c4f8828d051204fcb7395f72c0626c44dc98331e8a5d94501961524021e8cafe906b2122127c3319089224250dc7828ef51e063b64ccb839d31b6501407480e322ca3c7474f8ebf12a228147f2886d1d6a50c2b63d3f9221e27cc13f915b13e227ac1468289027e27a4b6398d5140657dc4d89833093e585489092012bfa63648359083212227e43319089248250dc9b091d530be4edc4f253f9a21e27cc4f583a32739661635f89eaa99b27b413e927114424d12b21d64313cd4e2613e9388ab1356244f95879a70a61e4a66549da93a4a5440f51cb8516151c8b450fba7a643ec63797a718b9548e723900f2f265654a915623a21e279cc2c96232c0e27aabc8c9f9073e113cad357f58a7a5fd295ec343257a0f2cbc854f19402110c8fb5631a71658c2b89cc43188a30ec9728eeaae9b65ecb7389e72112173cba656a9ad5227b285ec9eb0d4a420aa8ad51529914fc64f391df13d665ec3b79944a79f4f54a7596df208243948398c6127a633249e78c4518ba650c66293e727b64f2ca6c93dd27d643bc9fe8cc127d24f249158d6327be663c8ac93f12de74f3c87793fd26925bcc9728cd0ad9f01bcbfa546f9e6e51bca0a83a3140614fcb6782a524c6425c4f3849f217a5a5c05096d703de5c940778257033627a49bb87ab0daa2794b899165241d42f679b946f282a0e8c501853f2d9e0a94a2989eb0516498c84b89e723ae27c424f89fb23be3d8c38790bd01425b5c0f7972501de095c8a5819b31761eac4f450bd9406127c29f82a5252255249009167254a42f4a7883e2a8df5bbc50156cf940614fc8bb94029e6f05341d18a030a7e3cdcb3f57259e123c3c050961cac33191cb0c56938e6e536abecd7d905d159962ec89e532f642249d68f8713d259944fc5927b102649c4a9527fa4fe4a42bb1c28d203e514a8b8c9e90afa4cbab22d16b140158dec83948eb1531524c54814d2fb340bca295301ac2a4c0295fd02f28ba27a44f692bf2fb24c54b1b945326ce610c4b0895f2776660c4f887370e8227bc1529411140643aca4896152ad1660ea29936705425a3450189ef13ba660ab1bc9e913da5f6498a92bf205e514ca2e89eb20d6529c89b89a52c6e27c4150968d140627bc39d992b2ad22594ca0921b081558de83589eb262a27b439b89ef054a280cb1b8ab52c8a44e2b1bc9ed262a1cdc4f782a51406257cb1b502fa05e27aabecd08932f65f6407154d7a9ae4c52abfd17722da62b48e69921a1126482c56d1773119) (ReplayFast.packedGroup 6 0x64ec501940513de5d2cb1781b32f59407690d85490746102cabb984503625c22aaeca5f0a4e27c48468a02ae13486c2a483a3081655dcc22916532c64e9c28a89b125c662e4b84986d2aba27c4ba5908d203a280ca0189eeaabb09f44f589ed1d86257cafd5709a43615241d1840b2aee61148b296e713ce4e9c28a98b925c610349d18f2932c626c47998e092e1227ec6cb978f07965efcaae827d13d64ddc4f68ec313ca257c91a98832bf627bc3d8961caabb30e4b738bbf29d65b7c8768d2513ce62e44d88e752746399c72389f119e6423450193132356501429194e713de333c71e90d725ca27ac636937718565e9c9ea97b518863184a6c92cd18ba43eca6e8eeb328633249f590ef198a46f49fe917327b633049e493cb27ee48ac8db8d63331e4b7c9ef90f51abe557482f9349196e257c99a5709a43615241d1840b2aee61148b296e713ce4e9c28a98b925c64e8c9dd9963136a26c4206991f13f25cbc4f8908d140650149bb91df1ec62794b8487c70f7e4cb49478f86ae5f5b9c4f3827d13d65cbc8ef53a787461524b7397d926ce4e9c8b698df308a3d7c9d193bb3096486c206840b1dbe149c7948f3314064b244d294112c4e26044f790b913e212ac25994fb2a1e4b8c4e083f91e023fdc4f4901d2f3258ec4f287ab2b2615f48a589f923263c5c17792a49fef24f44f783a30a9210342058f332fb24d9c7fb89fb2f1e5c8ca2a963b034627acbd1913512be661ca535723a2da5b9c4f3986d312e5eb498f81a713ca5c8cbd198e512be635c81f52c994060e8c2a4921b081a102c799996331be45b4bec9367136a4b248af9861079a24d44f497e5207225844ae966f250e4e34c2c8ecd1e8a50eac25c3a30a924e9cc6f8950a74f1524bec936707465b9c4f393a713e2612cc3b895112424844492934f277627e4b5089bd31f25044b13911513d961de90d9963081a102c4d889bd0a1e2604c3b93a2b0970e8c2a489e93096486ccb19509081626c42879494b09727a49d389f10a925f649b383a32dce279ccbc9495241e55dc9dd984b11ae10442938a03130226e48af84852fc9612e4f885492fb24d9cb7389e7137a63e4a0889ed13de491c39b910f13d63c54c2553a78a920e8c9d398451ebe49a49d155098746658cc3089b0a4d31524bec926922ca0a84501829b13de0a7c14e93670746254490d9963081a102c4d889bd1e520f04c3090b9096212cca84950f203a515497189c107f23adc0f0501da03a452cbd653a7adce279c9d389b11d920e8cb7389e713625a844fc854932c65f641508a03053627bc9b3998922ee58ec4a8939522ca247c92093ed320a5fcccc394831f72529acc4c9e92dce279c91789ed248e443ccc496710e72450cb8792952c75662636089eaa74f55dc2a497d90542280c1d196e713ce121c4f693a733125994c3698ad2286616498c89e9228e27e4c748ec50d8227aa762c2a1140659c4762926922254c669cf93192ae54e9e4f685492fb20a84501829b13de0e8cb7389e7274e27a43d191cd13ca40cc9be8f9f257d40ce35889eaa74f27b4b7389e7248e27acb5589e5221e1b0435597f7274e47acad2903312a5443e4f696e713ce47d4b6556e7adce443c4f997db13d64924bb2813f27f25cb450083a32d8e4e74205998324365d8cafe8a0320d663744fd89513102254cc118f23284a3f94abc956b13f252544f8892531a24d944f493ad287d4fe688789f3027e49249fc8a0107462774501901f280a5f6413f915aa7f34fe488789f3027e49244ee976314054fe69fc97db1366665c4ee8a02b32f443c4f99765027e4924b0a8a010746102c208996313d64e749fc97db2dce407cccb965f07de5f6484b94a71d8247e4b95827f20d64c2c074914b13e2456ca548f8d282a420c383927520a2122c8b281ad06164cbcb26943b13d227e4aba89dd2eea4edca9a943f2caa42949e88ef1299353240f094ff03c954d63339765221e5b9c3a995350ffe3e84a6785eb0bde549ca9d94c722063e4c86691249f433f847d09103219a5dc44715535aa6a54e4a678fe122054fe6500910f13e62adc501901f269a5d9409f92492fb60e8c9fc99972fb2425cb2f827f13e2456c848849f209642248909213241e3afc0748ef5035a3d7406081e1302207a41859514b3075d94887963aaecb5d9488789f3330627a450096e732f649244f597db2afa1e940a2971928a6456c80f8a0313ba4acc4dc89b1245e654cb278225327a450c36093ed324e27e41cf9962ac9f49244f596e72c9e5944c8a997f0d82658c9f69826b2a7654c0a2924913d65b9cbb589f9248224f493d913520fe199c7f697df267e510405e8fe522f54acebed910f13e64924cc189e914025d940a29453203e280cca989dd2dce55f43d2997b13d64accbee98612fe14acec688f5322861b049f691eb13f24acc963557d93de5c6688789f32eca280492497db2dce0514a29968d2d225044b8c89f114060f544ee96af2afa486c93992c713f627e4b079241267e24f4333927aaafb660c4f4910f13e649245009765028a514c9b38a0313ba27ac4f897db2d5e5b9cc40895112a665fc49a907f0cce55f4a20933f123e4c94a1289f913f60e7cbd588d32ad2640ac19cfc12c655d96b7397db221e27cc144827f13e25c34cc189e91cce0a3473a89eb2eca)) (q (ReplayFast.packedGroup 6 0x4c9aa89d5130ed258dc886814d2ab957e626e95f92079429e4f4814d2b7d58deb1b89e313e558dea89877113523f2c4af8a0131561da43b7916d13ba280cb1b827d043208744f889eb31325a8c4fd89e52f82429c4f483a322d65014a2e93332ad5429e4f2989913f641fc0a683a30096429ab1bc9dd13c6280ca89877113523f2c3af87690ede58dc4cf895f12c22804c55916d13d650cca34979131525a849b382a1054a5c44a4289f12d6642e436f9280a86727ac50089e9074645aca0294a713de50cc7a389f0afe727b49469119144254244f251f5a3ea50f2cc4d7e513c94f3e8b6875f23d3536ca119056a1ef09f4b5589eca3c709f48f15127a24e43dab0cd61921ed5b9eb7391e8ad975b2c87b5837adce60daa76d4ed279d5bcea7696f2ac6f5b9cb1b5713a9da5c4abc8d79121ed61c6b739870ac875b9cb2153f1adce4fc2abfd57f21ed4566a769158a72b4e5487b58e1b1c243da8efd1df21ed582eb0590f6ad175a2c87b52d5a5aa43daca2d6e732893e9eb738fa6ab2f5b9cacb5919b23243da9a1d4ed26855186a3090f69d6f5b9cc3856a5ad4a43da923d24721ed574eae990f6a1c3438487b514fa29e43dabd2d7a521ed411e82390f69fb75b9c7ed548badce522a822d04521ed5b4eb6990f6aff753b4bfd90f6a4d3646487b4fdf9fbe43da7b1cf6321ed611ec2390f6ae7b5b9cb9e51b9adce46e2aecd5d921ed57beaf790f6b2e753b4cb9518ba9da462c87b4f599eb243da7c1d4ed1f055bd6a7696f4b1db63b487b4eeba9da3baa872d4ed21c95b7ea7696dea0f341e487b51c1a38243daca5d94b21ed6266b739898ad9b53b4b665939b27243da821d6e7208563dec7b90f6b15f62bc87b58c3adce630a8f0d1e121ed4e069c090f6ad0b5a1487b57bbaf7643dabc0d78121ed5d3eba790f6ab8f571c87b57bfaf7e43dab88d71121ed5c9eb9390f6ae175b9cb855447adce511ab39d67321ed5a26b4490f6ac0f581c87b56abad5643da9bbd37721ed5086a1090f6ab535b9cad455bdab7a43daad3d5a721ed4ffe9ff90f6a7234e4487b5509a6ee43da9b4d36921ed4eb69d690f6a6db4db487b525fa4be43da92ad25521ed47feb7391fea393472487b51edadce47b28cdd6e7233547968f290f6b1f3477c87b518da31a43da8d2d6e723495a862ca90f6a69f163c87b521191aa43daa47d6e7291d424e84990f6a2c3458487b5477adce51dac3bc5a121ed3d1646b90f6a71b234487b528791b243dab37c59b21ed5f962cc90f6a2bf19fc87b58d78cf243dac72c66121ed661e2e990f6af47196c87b57238caa43da78bc67b21ed564e34090f6ac772a7487b57998b8e43da7fbc5cf21ed3c062ec90f6aa1f5b9c14854c5adce5312952d6e7254953ee31990f6a17318a487b52c98c8e43dac25c64b21ed4cd632890f6b107192487b562f8c9a43da7d9c63121ed5ec631590f6a4735b9c91c5449adce51227e5d6e7288d5c2637a906aad0f27bc3d59686a9b7536c4f65745a1ee5b9c7ee9744aceb112cb3a574ba6ce5d2ca31593ba1ee5b9c9ca85fd2e1565becb78a02ad475b9cb515757aeae43da987d0f713d61684835569d93d243dc8b298970746483c0a6892513ba278c48d892113f2280ca109275136627bcb4e94532b8a149cb1382a12ffe451489689f10f9a4c3ab4ed0f7029a625c1d189f9284226cc87b89f926ee656c4f289f1009a5cbc84789faa44f27a41d1814d20e2658c4fc892512a148be87b91c113f627a40a69897136241c4a3789f9245e489c492944cad8343dc83f85a12d8143e6ca190f918de5e9c87758978a922802bd6c1ef22315626ac48a00b1730a2c7db5589a1ee61b4ac498bf2ab95e3e87b83a3248d3ede2a3814d2fb13b260a697d8b2935b9c87b908927166524a3b4f31a43262dc7989234a4ff49fc5015427a2ee5f729c1d38313d9405e80b9426a9db5b9c5df50f7adce279aa88d51121ed59ee14d97d8ae0f5acc3ad956aa10727ac3559082a1ef07a40f055778f4a27baa17c2ef285d449e4f591270b4265fa78ad08932f603a2c11c3d130454e9eaad89eca4ff49fc88b5317a62e27b2aaed55d274e0e8c2a496e713ce3c544a8916531be5254abb8511136243dcb8389b92cf61044a7689fb1d9250944f4903f1f6e27c44c08a0307d60e8cb7389e713d655acc709859226a27944f69279203b012cbcd4fb7adce279c13e89eb1f6e27b489a94a6aabb4e9c1d185492dce279c90d9963081a102cabb85151e6661149d189b51e52557480e89e92db227e444389fb2f1e62e4a3181a3035a27acbcb979b2b52173cb55859913da51dc13e961913e15e6e4f292352f3603bac5cc3a30a92658c9d3921b081614544d8986d2aee40744f496d913f2221c4fd83cb081a3ccc9d18f292f1e611422596e713ce55744da934d2776459497198b92f5a27c4846974b1406625ca02931f13ca5b9c4f398e12e8640a4a3fc7c728fd5eb64f483a30a92486c2068f2908163cccb7389e704fa27ac4f696ab12be27940259837246a5eb4b4e80ef2e8e529cbeb8ecd2daa52c280ed6e713ce4e9c1d1854932c6486c206840b0a2a55dc9d1955d136a4d34c22916513624074a31986d25c664ecc5c970913e206ccb6c827d2f2e5eb44fc89eb13da1a04cbd8fcb138615f4761895f291e5ec47d9593ba11a) (q (ReplayFast.packedGroup 6 0x3efcc1590d923d625f4943938d2f464aa44fd91ef2fc258543ae8fbd2436104c4759444a3934724c909314a45f45fc4f792e31402408c37586f122ca48bca3d8fbf2e6a530c8b6958913ca49d4501998113f647bc49197e113be502c4f95981a50e66048e0573587462802a3dca0128f645b4b9a522f9402527c4f992e30de2502c500917f13de4b8c37786f1293e27cc1d198df245d45fe8bf910713e545fe8bf92e314021bc41d198df2d3a47044d8922713f5502e1d198df2d3945fe500853d140615248bf5751a2da5d42b60c9e514025b041d3816528155d46ba89981956e26ca971c92125c562368b6848727fd4b8e8118a010de21bac377910713e64b8c8b68487311a66049ff89ed21125954bf394a72ad64f04984850f09f651b40a696b8a5c7280488389f30a8a45941d19494ad8b41fcc3b96c513f54ec64f597e520d5569e39b95a72d7d5ab69c68fb328ed433e376906aa95f4e34a57555baab627b28f1d1e313e564eec9d97570c4d4ce67759338a76737f41f68dfaab0746acac18a02b06f150476450f9a6a243e2b53c04b25154f6683093d8a13f4d24966971eab1327b435f8f012879423e3e29238a20f441c84789e312be61b44f598bf2b125aac4f2909f13d2012c8b696a713f661dccbf888713f20e84c1b8a032e664594c2293b32432433cb569458b06f61dcc5f89e5140214f4c1b56a7ad4e61b44f198bf2b12427c4f491072d5627949d88a0314020e8c99180b3316d4ec6883908f12be61b44f593b12d56279497193ed20d63f0498a9723221a5e3c50052e3a0321aac9f656a7b0da27ac4f198bf2b12441cb5589e5213e27a4025908f22fa529c83f987730b2406435589fb216e5a9c50193eda7da47ac97191eead4f2804991c3a3316e027cb4b509f93d6441cb5589e5213e4c8c35894a7211e4ec4c3689e32d4e27e4025916d2b1262fc8ee8a012fe20e8c89151dd924a1ac450098bf2b120e8cc5b853d275a4774501938330655a9e358916d2d4e5624c5f895f140260f4b15979123ba3f048c256a7b15660f284fc9eb30da441c358909f294e423c4af89e32d4d427e4f59107264661dc4fd96ab13ca459449291ef93f20bbc0268343074247baa8ed51d0e31423e883908f13d24c8c9d889eb30da427cc72925931622802847ca01211e61b4c588f4d315614f42a489b92482280c4e190a89e9b441cb5589e531624ec4c3689e30746012cac498bf1e9a26c4c5b9797275a27ecb0a809f016650948a1571f9dd65c7aa4ec49b088a4bfa7a6d8b12381423e4fc8a01089e441cb5589e500a20e9c84789fb31623d329d8d49f1401441e4f6949f1401433e835985923224594b994fc78f7e3f1c38c541b93f661dc943941aa7b33614bb793d91c1a422c86b94e7219e441c8d593b0a32f0324a0a9235073a0f648cb56a7ad4e255ac58d86d13c662c4c7c89fb293a27e4c5f9822a93b527c4f698b1293a257c8b6986d294e278c92094012cae150cc5f97f130c25f72c58d49f13da61b44f589e3074662c4c2c86ab0d621b049d5914732f227e48c298bf31d15276a4f986d13c650f483598e52e4626f4886949d2e6249b44f882811f6d62c6c58949f13da61b42a189e32b3e56241d1840b243640bc88697ef3246449cb55997f13f62794b91966d284a27a498f98df1e0e3c3c8a1d14326b964b6501854307de64b2c58d49f30da150c81784ff07820f344f19589215262c4acf83a3309a280cb8e89f123065d1cc5a89ef30b64a42c26d49f13da61b44f195890746567c28783d10a8640bc9d989ef309a486407289e5229e27e402d93a52c8a27a2b8ed0a907a227ec501971d2e761f0c8c19391274227bab9dc3a307a227ec1e6851509fe58544f698c92e762794780966f2bde51dab9dc3a3013e5cecc5b89f921ce27a2af7d8c91e1a57bc76380e8b2d727ac35898f8a31361dc8c4549f93d6527ccb5975313d20e8caa9917713c65424ac498bf13ca038ca0c914b13f2588c933892522d6490435286b512a244c4c4e9029230a658c97089f0a93f527c058935f13c9527eba989e90162279435989eab2d727accb5949f0a865d4c4f491772c020a144f89747259565aecb589e526bf27acbf2906ab2d7527c93698b90a865d4c1d1955322ee02c4cb5935f13c64432a4fc9eb0a8645dca4f92caa84f44dc9b489f8a93f5d4c4f4950913ca02c49dd9553293e150c1d19177284e486cc749139081627e483583c107a20f34c2c89fb2e725a12a13c543284e4594c915307a5925282b42d50913ca02c4b4298770d62580435a94a128ca4c1c842575393c65d4c501853d32324b8ca13591993d60e8cac49553317e44cc4f299192fca4e5cb1089412a1230ecb558cb72e865d4c501853d23562e3463691771cce509c965983d2cea5fc4aae9333093a27e46b496d531d2222c82496831a46443485483cb1c125efc6298e752bea3c5cba392fd19ea5b32ba9c9eb07465624aa998bf22662794c8c97e5322a47ac4f583a32b12554cc5f913313ca5f94c8a95092c0e64648bb92e3284e6114a2c9185215227e43f0805b13de5d4c07254339fa64c9a999c44f229e27e28b5c9e9265e62fcadf5707ae0e27c2a89d51314015c2e90d9384ab4f544c500504f93f257ecb99904f2b4d64e64f889ef264e4abc2fe99391ff65c2ab1bc9ef23c2) (ReplayFast.packedGroup 6 0x45847ec93b92e795e3ebc798771fba3f848b0947713e63e144f6814d2e3e32dc4f88fdd1fc23f64b9e963b329234944f98f85029a5c7c67993cd18da27c4bd393d5198e4f749f5907d29d65b7c9258b8d208243948398c6127a6330c9f393db27964f7c7ec8fe11b2a558cac189e9187656646218eeb32e643bc87c93c927fa32fc9158e0927ea4742ca4cd952ac634944f98f8513da0534b8f8cf3196e4f3463689f12f4e4f5466393dd27d641f4a7596df24963f747f08fd92e7a58ec5c6904121ca41cc63093d319864f9c9ed93cb27be41548c0987722c26524ac19343279248ac9f1900113f2575461c9159236e4b7c704955ea00334944f98f8513da0534b8f8cf318da27c4bd38cb720fa53acb6f90e520e631849e98cc326864f2491593cd27aa331c9ee93eb27ce4f6c9e593df20aa3f64c3b8fdd1fc24584ca48d952ac6560c704955f25be46dc8ac8c39035206bca3191c923964d9c501900122da5a929f1cd952ac634944f98f8513da0534b8f8cf3196e31b44f897a727aa331c83e94eb2dbe492c5c6904121ca41cc63093d319864f9c9ed93cb26864f2491593cd27ba4fac9ef90551fb23f84ac189e52d4e30e48ac91b725be3824aaf578fb0ee3f747f0916120aa5124a3b9547211265ec78089e52d4e27a495480e3229661b44f98d252f1e3e14b9793e313e15cbeb97967aa7c73654ab18c6d20fa53acb6f954720aa2794b538c3921da66345c6924b208243946218c6327a6332465a8cc327ce27a4bd3934327c24f2c8ac93e3245653649f293eb27be3f847ec95832e4e4b7c704955eb0db27a4358986d289d47be2a28a00a77358eca3b4f85b15615042a38f85140551562438a00ab27551cac99454a65f441c8b4527f8e6e49fcc2b578d872a5e32811c9f10e1e261cb7d540793ba501c846544fa89e408c99751e193d628048f084872a265aac4f2978f32f6123c11193b9220e0e8c0a68f4713e247bcca289e913f6012cb4b8f0d1e1e5e6abc7d78f2d5627928f0d1e12f1e5aac4f2578f94024ee4bc79107029a5a444f783a3226656bcb2b89f8a3c34ee4bc78a010a9227ac883951323c2551cc6b915f310a5a44bec91d713de27c43d296bf0e6e569c360956d074a0e7ca55970522ba17e481554aba2fa4b24a55556da20e551c8eb89f12746575e4f593bb0a4e575c8a2840d13f6486cc3b956d2aea45f28f0d3b91402478424f89ef13d664844f895a70e6e1e94cbd98a913f661dc8f698c32ada45f43de9223226962a64f58a01324247bc4f493b923c2127c4f789f12b4e1afc4f29873208a1cdc3d293bb0a9265ecbb598a926ce46c4aeb993925764e542fc88bd226a523c48c86dd205a47948539886b1532804bc798a8b2434ee48838f46a3c328042a492caa14f27accbd89f1208a544cb5f95a70d82429c8f08885324224644aa592193d665ec4f890452a265afcad386c1214e17f4c909395291d64864f586c122ba65eca89936d22fa4cd44aa884d2825429e853903f126e24e48f050a7927e25048f0c5f923c2479491c56bf8e721aacb5f517fb1d261448b292eeacaf27a43d189eb0d624aa4b2b917f214e513293cc9dd317d4ee69dc8a02a6674594c285261910e2464c2851ef8f6247ba9dcc9dd317d5e3ea89827d0516087c4f8978f255247bc3d189ef280a4ee4501578f8516544c13e89f12f1e4ee4501578f93d25e3c13e89f12a2662fc10f94690e6e08745008549220e1d943d283a3029a5f74965926101c606b44f2946326664fc62939144af1f09f44f89513051662fc10f94690e6e27ac10e8219140215241d1814d2f1e1dfc35f89e52266012c87993f113f647148a28ecb24f15116811944e9f7b310c63157e198c24f4a8f7c9f1255227ac35898bf2a122774a5390bd13ca28043879669029a02c4836946f01c6569c4f752a987462802c64c3a314015c9eb4494eb2dbe492c5c6904121ca33ccbd38cb5236e456461c95992d4e3bac4f28c452e4e3344935511593de1cdcc639114a4ff544c3bf577793e21cdcca593812eed454e0a6921b22a55a0e844997b01c553564f686b1287a4ffca6a5635ac6a27a27bec1ad2f39651e29e849f054a459422789f907d6651c4fd8f7d2d06131493f4f7da2ca614479b527f8a7a127c1d193a2b28f27acc3b888720d66454c2889550d82651abced88d2f3a095ac46ced31d8e4712c96c9f1325a150c9ad8485311a49fc81c89e91efa07f4c648256b0e727e41cf9872a32f465c1d1814d24314366c0991669e736324a70d15104ad5796af2818513dd4f7e9ef94e11e723582c15c2a51d913efe8039522a39327cc0a69262a8b345948365635a0da452c8bf944eb17762ecb1a557fb12e4e12933d9892471554689a86ab127a5542c5fca01220e62fc4f9571f93e609f4b4653e9a2e64fa46678cc12b325c7ac5fc14d2ab9586eb0d924b13dd3fce844936320d55d06ba0906a9f3f486c1a18f9f12a15ea6bd48ff2b1c363844f2587393f2113cad25641ac825282b9ed8772e795bdeb7b9872ab0f27acc3b9586a93f441c4f95901b202038a886d291228946360d897dca80f5084a03522f874603a2971d165123a27e47aaca01073e3d52811d1650de21bbc375902314024b8c91798ab0a7a280c2a48a7913e64634886949f317e499c49089ed13f255fca2c93bb2392))))) (q (q (q (ReplayFast.packedGroup 6 0x4474b0b920f22ca3d7481e8f6f1eee4a5c90d8ee49e0741f49a6897f1406152490089f1304253848b68f03055e127c8028ffb220e4eb497c8257242a4544ae394b113ca3b6493e814d20fa65ec84490551e2a3c14076839d008e00f496d527db17e0abc24f948f213a551c4f4913d24fa07740ce924f0212603c90752f993e23fec802897f140615249a69821093e0abc9008f0325f2441c9d68edd1e564bdc7b3915129625f5c78c8f131e3a3c84752948f28ee551c83f97e5227a27948b6907d2512037c310906f28594a26aa38f8520aa4a24c8080471df63dbca8884729d4b3a9483e8f8513f6415478089e5029a5a0c0238a0500de3ac477d948d1ede65b2795c9f112fe280c2a4934d30420abc88393ad1e5642aca5853ad9dea053489e50aba69a25fc2a492012fae3c8478e8f1322da41f450189f130425384ae389e51dba3c0c4c290051ff642accbd814d2d064eb47c389e913f21ac43d195c1282e41b2855d5c7291e51dc84e954720fe27a48559859221d3cae9a6897f0a924804795916d20fa280c4f8982129c2571c4c290051ff6415498f948f28ee551c83f909d13d227948b69235282a0e7478e804b2b6e443a84ec7a321394c7e4f2907d20aa4224cbd9415073a053498f96831f0e446c4f4914b13f2505c35887a328994be6bec92f924123be48a88eb304ae052499854e193e20abc24f821f0426123c24692f929c2482283ec9ed13d6441c4f98a0120fa4e342a497c11fc207bc78689f104fa0a6ca66916d091a5d4479c934d13653ce6501849f13e24be479c9820a99b27cca6699892e3d3c364f697c11fc207bc78689eb220e27cc500907d0a924e347d98989136645b4c33983128ca51bcaa382c523fe2794b4f8171234227745019457093e50142019167253252b2a37c9ed13d65f047f081ef20fa4e347d9910713e626244d9916d30ce2804a3789dd234160c682a90892f126624c1857c193da27acbe089e52fca441c9c689f314021524247971f2e2e27c2b8fc9f313da09f4b8f93452a8e42247e5571793da27acbe089e52fca2804247910713e615249c69831237242247fb9547073a43f4b8b985920d55f0650089ed1f0a5f044fd4fe193da441c4f98a0120fa15249c6905520723f844f29837054a280cba8958a9fc327b44f5910713e6280483e8549271a5f947f089f104fa59ecaa391ff1f96401484498b9136560de50084a520fa4e344f6910713e660dc4f8827d03d653348b6848d2ea226cc9a692f924124804c1094e1afae53827f0cfb3271a2804c1894492112551cb1d8f04b06f41f49c68989136645b4aa5507d940227b488389f305161514243907d13e23eccc1b898d1d6e57749b38fe09d6f27ac75b9866b06f280c4f6910713e60a2c1529836a0fb28044f68487220e27cc2a2828b13d641f4b3d934513ca551c84497e524e23ff47e5527193da27ac88389f3051628042a2848724e24d14b3d954724cd619e4f69119251a4224510998928ed3ade4f589ed22324a34c2c92672f4641aa7f0d1071d9227ca933d0891442499a8b0d7e530633ecca3b4f859f0a441c4f9983113d661dc82a91611fc2422475b89f123724ee4aa398672ac60a2c4f698af32d627a2ab1c9f32a8e41547648a012ac648ba75bc29b05023b227f0d1611f0a441c4f9983113d661dc7ee8fe11d6e5ab4aa389f1050259ea8b0c9eb1f0a441c4f9983130ee3f747f0916128223ecc802900313e226cc14d916d21ee4e0475b95472e3e5cbc4f689e923a260f4bae53819fee65eca6689e4a82327ac7c2910713e660c4c3b8fdd1fc24584a2494772a8e4224b1d90f7282226cc500916d074603a412193a2b063151c2a485411cea60c2c23c2a52822611c5014f859f0a4e041528a0313ba41e29c0d10713e541e67c290790536441c4f95079a0f2441c4f9507993e23e141528a03131a4d9c7d990791fba3f848b09381137a45b47d289ed051658949e7911913ca4224b3796ac9f4b3f847ee938113e23ecc8b0875d208627aa83ccf8520f2441c4f982a513ba280a83cd0791f4a55c44f84f859f0a5a44bc790f7220e27ca87bd107029a3b2482a8fd91fc2518c4f598f930ee43dc4f296a713d25cbccb586b513e265f4b56963d219143de0a6905521ee626cb5589f113d227b4cbe918122da06b4bee58b9a2da4d12bc7d78f220e27cabc7d6911f0a5e3c82a8a0131723b248cb828120e562e6c5c89eca0e7279483989f0ad2362acc5f4f85a20e27cc7c2969113da27ac9dc89f1220e5cf4b8f53b99f664ee2b9ed69113d627b488389f31fb23f747f095472e7a27c413e81eb30ee27b4ba09898ad235a447d993b913d55a46bc791d1a3a2280c4f8997b1fba3f848b0910713e65a444f5987730e251dcaa39005308e0a04b4656918a8e25fcc2351d1a20e27c48e889f332f63f747f0916120aa27acc3890432a8e40144d98f85140245b4c98849f24c64e8cb48972f223a43dcc7c89e930b206747be51d193e265ec7ee8fe113d661c4aa391d8af1f5e3c4f55563848648da839cfdd1fc245847d9966f1e0251da90fca03054a487abc7d78f220e27cabc7d78f1f6627c47ee900530ee3f848b0829b2e6e27e47c2907322da26cc1408ec8a0e727c4bb589e9029a5cba83ec9ed090e5332ca4c9e918724562bc7d1072f1d4ee6c3b8fdd1fc2) (ReplayFast.packedGroup 6 0x50b44aa9473204e41eab67d10720c228044f489f104fa27b4b5589fb227a076c0ee927914064c8ccbd89ef0f4a41bcb4bc9e500960e8c8a283eb07de4cb4bcd91c501de5a5c75096cf216d4b26c4192c92c8226cacc9d3b333254b9e24a92e6b22f645caf651bdb31a331c8de93db27c233d48b997a72fc2330a8c4c9eb30ee46243609320a3eb47d44f65323a4f24c8a8bfd061140215244f4917f30764bba991d10726462794c4889eb140659d47a395c6aceb441c8308a0313d228044f5932313ca5f941d18549029a624483595c72d566164b3a91cb05164bbc2439195035a4e8c05b91b32b4159d6830976f19e627a450089eb13e25e9c61d968918da2e34c4883a30a924c8c4f295c72cea49a4c7f9973279248acb3996df304a6634bec8cc729b2640466791bd27ca4fac9ed93cb27be532caca93131406399c7238e75295e539c86b90612ede663c8d58e0913e25e9cb448cf32fb205345c68c2b188649ac96f8d5f2c12417c9a493fd21de3bac820985d1e4a59fa991d8bf13ba418488389e9140227ac1d1814d0a9262dc90c91532112027c0598a0325221044991961513f661dca508fcb28ee4a847d78f91200640dcc6c89f123b20a844d9934d2462445c4cc899b1e6254bca998f352f0e3e5486358d9a0c228044f4814d074662dc059932313f6152404f9291082242244f5994520c227a450089eb07460534c5b908900961524b0a83d1078244dca3b8f3124665ec4c6c90532e6e27e2c48d90113dd5f668308cb723c232d2c80d06113d2625c93c8f37a0c2441c50083a3029a280c79b91c928066404c9f549da20e4184bb7814d140627c48ec8e75262644f44f48e6729ce2804a4e83a31c125aac4f2804b05425f6463689eb19ea46ac7238c3b23c232d49e69403308a60f49d18ccf0896068c0ce89f91ad21274a6e989118424fac9ea980b198e31848de93d327b6330c9e5917327be4f24915998f2eb61aac86a86c12b2a437c86b96df2ee630ac8288c432da6317496699431dd632fc87850d5a0c227a4225916513ca076c0ee8a030542436c86a9937002e0044b3197f5302627ecc1f88871dc95dcebb793d5198e46f49ed93cb301631849e98cc322e64f24915998f279a53749f593df21be5b7c6158c4318ba650c65f93f7236e4b7c76b8d5f32665824bb9905f1eb2427abadd061029a57f4c7c89fb228a42dc1f5979b20715576830814d2aba28028f3d061051640ac4f589f10d624e9abb7d1071a49418688389f2a99327b4145942329b63adcc2c94c8a7f7357c76b8d8f27f646ac8308d852ede479c6c5975b26ae382c7238eaf27b238348d1908b26a64412c31d81b248d59e690d961530ee0ca4b3c564393da27acbf296432f021afca64c7c528953bd69f093ca9f7b43b4cc68cc7237a4f9c6688cc325ca4f4c6158fbc9ebb3d7477a94c8a9af1e8ca6b964ca8b727eca2d83c530c5623e358988eb0cf508c3e29866a52f3f9494b5127a69a4482c46d03b28273d144ae88292825606e1d18a00a0570a0488389f2a6df0e8c50054bd864a52f2a91c9f91ad2548ab86c9ed32f627c44f9946324c64d9c4f797770f4a5c349b7873720564aecc0d56ff8a720f04b7f5917afca645aaf6d7e52641492e92595ed13dd4c868ae94a0b2ff5f94359872cac5f27c4844962f2d6e467283ec14d30b241f44f4853b13d61afc4f2997f13f6012c50083a3264165fe4f4853b054a3b240a6997ea41b4834c4691c51d964852cbfc9eb30ee65fc44389f91402127c893973f073e1434269507d8d6227aa7c2c9eb1f0a441c4f94f85829a3e12780c7b126293fee02889e89f0b3e1488389f29f0b3e147fd8a010a923c0415297d9131241f48f08ffb271a64b4ca589b3137a1444a344f01b17e2774501505585025a327c2d38d1f0964060d699009f0b3fec83e8f8513f6415478089e52d4e4a2c8a58a17255261b490c89f3282a0be41e598a522da41f47fd8f0113ca3e144fd9055131226cc8cb8a009e033c048b04ffb940227c47fd949f0a92441c0a6913cb16327744da563393ba58caa4fd10713e53fee7fd949f315615244f998b1271a26d2817d6dd294d527e4f8949f1ff640bcc108fd9271a0a6c4da82811f6d3f66a4f992d13ba280ac96d16d25525012c10d38d1366136450189dd137940bea4f902f13e20a6c7fd907d1f0a27ec82a938d2d562794c1089b3137a0a044ee968d140648042019197093e5014909992cb04341f4a4f98212d5627c414d8f8513f641548b68fd913ba280c24f9931280a06740d181ad2f3a44727ecd16d20fa527cc1096ab13ca3fec9c6902f13e20a6c7c289fb20aa3f647ee89b505025a34aa383d1232e145ccbd846f08e2523cbbc95d32969608683e8ffb271a527c81789f1053660848b6895f29c226d4140968d2a8e5a8c4f2907d13d21ac4a4f8f8513f641541d183d12c8a465ca0285172276255c3d88a0308de413aa70c9dd14060e8ca02582193660a047db4ffb93e241f47c289fb20aa3fec802982129c20a042a2967b2a8e5a8ca4789e532f6465aa70d10713e56086c10910713e560864bf8a0330420e8ca02582192fe4d342a492011406127cc108f4f29c254841ff920ea9c310049075821a0fa4d344bf8a030a9248044f8982129c245b424f8f8513f6415478181ff03fa07ecbc089e5243e)) (q (ReplayFast.packedGroup 6 0x487c83055d7abae41828f0d1e120c14b8e9719060a3c7441c8f14f559eaa4182a31d10728c53b267649060ae975d2c8305897b12e41827dbcfb720c14e268309107271153b62a39060aedf5dbca765879b0f24182838d07120c15186a309060a48f491c8304f47a20e3d1abfdd76f2ff55766aec9060a3175dbc8c54ec39d864182b7ad76f2de95a3e883968ea5bf5dbc96f55adaede56b2c8ed91d20c16426c849060a7df441c9f75845b08a4182bcad79520c16216c429060addf5bbc83051d7a20e475aad9d5b320c14d9e9b39060a7db05348305627ac4e4182ae2d1072b895016a029060a9cf399ca73505faede417a9d7d3af20c14e169c29060b0e3441c93151b1a36241828b4d10722d13f5e15490609fff0a8483052ad83ba4182a49c1db20c14b4e1689060b20b09f4830509ba1364182889c54120c147ae0a69060a6530a6c8305163855641827a9c2a520c156268839462a8bf441ca2f56bf8a764182a29d10728a557ee2a39060a89b2984830544593d25114a2651f59d92418282ad10720c2053482a568da3de606cc9f55a5a5a256929ccd061303650128ecd23f20c247bc8ec9165270627e49cc8a03029a63a4c285399a0c240ac1508fb6a3b327ac8ec91ef20564e648b69455264627b43589061220e27b40a692472d1a47d44f751c793de6584c9f819d238d4766830910723de40ac0a691d92d1a280c4ee906113de280c8f789eb1f6e4d9c91f983d22da5154afd89ed27fe1e94cbd96bf2b123d4c8b1932913ca1b0402591eb12ae4594889990523224b4ca4992ad1ffe521c7eb860f30e24fb44fd583da0c247bc0a6923f307a553cbf85541a20e45a299cd339274548c62458a00b2df123c5005861891a28027e5c4a3140148d62528a00a00b126c5005339893a2802b89c391140156161c48a00a06f418429f8a00ac171114500578d88962802cb0c49f14014d1e2248a00a707113c50052e9a5d241829e5c485140157ee2418a00a3df47bc83051bd898a2802a2ec39d14015b7e1ca8a00a7d70e9c5005707ae0e27aaafcd02b2bf153f69a694fcac6358c44f65115a22a27c2990d32113d56516ca289ea9fcf49fc7f358fda4fe63f2af6d5ed13d5645ec8b89eaa2af455c4f6544fa89e27a2973c3d925cd623e3d8988eab4f569caad5329a65227b285dd34d21753c0678089eca0874a1c821550fb2f64c8aa7cd4f92a1d4f96bb793e527d54f76bb793dd27d546febb791bf27d55376bb794dd27d553a6a7496dea1bf437cb6f54eba9d65b7a77ad76f1de9600ebb79802b32b5dbccca5475aede51d293fc28b20c158d64f5987724154dfe0f181e0a60b4c148305777a0c24d9c150977723614fc688393f128c5455eb01997b26461e8c8ab5603b2f61dac3589322a103614490d996322724204a3b56ebafca5baac2bd061255247849d18a01093e27bc8fa954ba0c2441c0a691e1255252548b293a314021ac4905954b1406615ca3181b12c05615e830849f054227bc4f887a330ad580e88390611cce5dbc72389e9255247849d18a010d6230e40a697d9279a31b490596ab294e61dc4f289fb1b2e580caa58a032626127c8d589ef199e1e8c972937f2c6a49fca2e980b13e233d436991bd23b257eca6e93cb1cea4e0c90d896127d64f7ca7393472b2a6584bc68e092f425e5cb0590d7206e3184bda958529d64b346c08d6b2dbe4394b899338aa9741840a698512436658c89c98b1133e5572b01d061241661dc4fd96ab13ca478435892a9029a47d4b0189ef2432552c06094052c2e280cb8598509e6706c40d6819d03464e8cb5589e52f2e27ac206840b1e6658548b290051e5227ec91a987701de41acc8a917d1f9651dc52186c10c4261844f7824304762804b19996eb0c34eec1249861330227c439b90358f7a4c9acc0c7cf293961868b298df14026144c309980a00b45142058f292f36585aafdc955270657ea780d97b1e014b269648cd0b1bf4184500854931bd513e358944eb1bf28041d198df2c654b261228cce9e031ac478058e7aede639a7c8d98b20713f9e0b88fe6b1fb05940f698fcb0d761ac500520393f60f449014fdf829a4182b67d061029a418499189f104fa27b4cbd902b24f2280c52f89e914025aac4f296cf30ee3d8c9438fdf31f26264a3b89b330b21b04c6b915f1f224b249a69005206a48c44cc899b2a8254aca9b8801314e27e41cf9895089e01449dd849f093a46444f795e50f4a4ca4320825f24aa3f1c82897eab14f441c3608887314e24644aa9575204a5074aa892eb251e55944f78aa9290d5b3e5009279140627ecb6783ef07124512b67d10720c25b3c4fd89e9140227c413e89ed2d5644f40ed81dd264665ec93c8a0320f641bcb4b507ba20e418450092791406127c4f4827d13da5aac4f2913d14be4c8c3d2907b32ea0654922507ba20e4184991827d13da1e9450092791406127c4f496ab227a297c83d961730e6104490084e3223961ce883906113d2280452f913d04fa27b4b5592791406127c99187a520f6585c4f2987332f60fac948911d31b649dcca39049033a50fc4aa90a10d561b0412e921ca0f707f4906819b2141651e8308a01093e3e144f489ed2d562794c399323280a64fc8a29113035a651c0ce83f7248a5e743c8878f265240e4b0b925d20a20be479090492076) (q (ReplayFast.packedGroup 6 0x5c064f4907f2e0227a483f942f26661f14780968d2c0257f2b80d42f23de4ccca76968d277248e4a3b95472c2a269c4d794530a2e4ffc13491e12e025fcaa17d27f241627b281cd39913dd5eb6bc497ad20713b4e4f281ef1da627bc955964d13f2452ca17568d8a225a32a1ec9ed32f650f4a1f944b0c42423ab46d68d2d7e27bc4f593ef140651544f6997b22da4ccc38796432f0250fcc2c9135240649844fc89e513d247bc9c1805123225eac1208fb6a40727ac8b6968d13d24ccca2a89ed32f6590ca1f978113ca1c24b5f89ef27de280c4fd91ed2b49590e4f5968d13d24cccb5f89ef27de280ca2a89ed32f647bc3a087c50f721f1cb21954724064b44bd593bb29224844c5e89faa42361dca3b9615242255a2901c9eb22da4ccc4fc96bf13de51544f696430e124fbc50191ed13da65ec310943ca3db1b04bfb564393d645b499987c528aa27b438496bf13de4fbc501997b2772590c91c948f23da279483f871f2c2a27ec90189f92cfa614490d95972f52519cbfb5203a772480ab46d16d13d651549ff5349a59a3bac87793fd2692417c7a38cf2a7df51548b693ef27fe27aa9f7cf5328aa27b4cbd916d23de27a44f5851127de517c99995472d1a06748ea943f20fa1c7c4d69446a51b27b40f7928ca65f61dca505333a6664cbc763916d27965154b5f84fb27fe27bc4f4974313ca3d8c84194a713f6616436095a523de5fdc50199612d1a3d4c90f935b033a06b4bce90389ff75f944f2907f30b21ac47fd90d09d8f4ccc8f793b9294e1ac436086ab13d25daca5089f9226e5fdc28b8a0330364e8c28d8fb6a6674ccc8f78ec728a627b4a2a959c9d8f27b4a2a8ec704ce44649468a2130b24ec44f24ec7a7723b1cc2c94a69d8f4d9c4f6945523de469c94694db1d8e5214bf1934d1406145c9b796ff1e364ce481c5333b0b2529a997d1ef265d5afe8b6945532954ee64f591ef0a164ee453896bf140648fcc22970b26655afe9dc8a710a2647bc285981b27465afcc7ad54728a6149c20856bfad7e27a4285983d09fa4ee48f796bf13d2142cc0d8f5f31ea4e644f7933914e247644f88513261e26ac4d6994b291e56a40b091e129f627948d392931d5a52f420a53b9ad7e27a48f7850b2ed627e44fd888730ee47644f893b92732280ca50967d30a14ee6b5f89e923b227c44fd93b923de142cbb589f9110e61dcb2589ef255e5f7c28991b12a8e564cc42906b28a6524cc2c94a1234e4a34b3e8ec730a2280cc0d8f5f27464ce48d99501288a40e28d8c9fb261e6262befc9ef2d7e27a48ec89f10a2647bc28591e10f4a5f7c501981b27464eec8d88fb6ac9727ec908964ab1fb48fc9c257df93da556cca586ab0d82637a987d6bf13d2142cad9d5b32e995afe8f796bf13da1ec4cbd850b261e5f7caa589eaa61f5afc4f686b113d55afe28596bf24fe4c3c4f798fd23de3fcc4f5987713f64784bf981ed31ea3f2c9654ff393d652847f994ecb1fb47bcc7e930f13de142c9cc89dd140563f698789ef24fe142cc7e89a72ac24cd4aee91e11d6d5586ab096bf13d64c3c4f7927f0a165284835870f30b21ac4896928d20b207b4aee98f5310662644fd58fdad7e27aca8489e5261e27bc93f850b31fa528483596e70e1e1ad489695472d1e4b8cb998a02b1fb142c8f092cb2a12279493f850b31fa415c94658fd93d661dc4fd930f13de07b47e598f4aac35afc4f5950913ca42f498789ef24fe142c844997b2ac23fccc25974f1fce63f4a5398772bba1c3c4fd966931ea57ec7e589a3323a255aa76d8850f7a48e2a43d47d1556521a987d6bf13d64c3c4fd950913ca53b493f850b01625804ad394a731c6469c3878f2702ca27e4a7898f4a61f27ac93f850b2c024c3aa22c3cd08214e1eb229850ad7f5afc8f089f113d65afc815850b2c024e1c4f787ab13e227ac82a89fb2d7e47bc8ec902b0a164aaca2289f90ae2279476198f525a23d7a9c3c9f12d7e40ac28581eb2fe627c4b5f81eb23de4ca44f5905513f611c4237902b0a161ac49c394a72a1248d47e589e5207a5b74c7e94b72f115afe8f796bf140627c48ec850b13da1ec44f5963527fe3c043589925289e27ec90594a713f215ac538846f08e24d3c7e089a531be4024803901312ca6144b1c976730f21e3491d96e90dc63f2c37296dd2a3961e690d8a0313de61e4c9556bfad7e40144f88fff09b240ac28589eb20aa27ec23898f52a1227948178ec32a26623a817c9eb13e227b478086b1205e6152b5fd6bf0a164e1e95493a2b11f27c47ff84d9205627acb1a86b1311e27eca539855038a63d2ad2d5a513f147567a9996121455b96aa396e530a156969c195a4ab9b57348ea5713a3b227a48f7971313de4e1c4f687a329a95c4e8f7902b26523b229c3d1d913d224949c3964d255627948a580b128bb47ac91f80e2abf302c47f391ef2056137cafc8f5f28ba5c4cb18513dab7e5a04b265055b0ee41548354ec383e605949465055a0aa51548ec8ec313d141568ec89e923de41544f789ed0f4653564f691d913d24aa48f5944f22965354b41916d2a954186a739312a993532483053fb9cce4feac31d86320c1454e8a99060a20f4184883913cb08f611c830570da20e5c32c15d82b20c141f683e9060a4c7441c93151c9a20e4722b85d70b20c155feabf9060a43f) (ReplayFast.packedGroup 6 0x58da964d1eb2fb231b44f597a72ed630e4b4494eb21da31849e98cc313d23ef49e693d5198e4f94b4695092fe6391c96893a31cea518c8839407259233cc501931322e6600ca0291ab0a4e14948b18fd729ce51d49ef89ef1c7a663c97290d71856310c93592df1abe3824206960906920d04b819348afe7391c96891e12ed630e44f497d9279a5a3473a97f3320a4b4c4f58c6d2a1227c4679940713ca5a24bd38a03262653aca0291ab29ce43b47de89ef199e31848df980325ca4f4c9ef8c2b1986310c8b9926b28ea4b7c9a396c528ca61640b28f5f23be38247a456c5aed627a4a8480b113c94d1ebb589e925a25fccc8289f12d1a3d544f592d3280e280ca0289ef0f5654249d193bb268e4594a11820b04125b14b2698bb0d6a403482d96c126415b164f787ab13d65b1483586e928fa182430685fd1f4d5fce7aa916525a24e8c8f0976b13d227aca8489e52fe64ca4c2c816514423d7c9b491df2bfa416c7b889fb1da60d0c177958b28614da68f089eb2ed627a47aa97f32a1227948b292d1274661640b28a211ebe41ac8ef95fd20b64da44fd8ed314de0bbcac5d6172b163cb44f787ab31764aac8a59192a6534784bb589e92a12279405891a6a4af0d0c92b544993421f34a2458a1b14251dab46d68d13e247644f4932913d64ffca2a8fb6a65345b44f58fb7b08a4594b4689f123b227a48158fb7265227bc3d591ef27724154a6a96f113f647844f283d12bf2145ab46d1ef2d1a4ee4980954722be49fc4f689eb2e0a479c95487b1285e4ffc78089ef292a44e4b45913726d21d047c2939922ca486c4fc925d140615f480b98deae0b5a34b82916530895c16b4691ef13d25dac4fc93012a8e5c14c0d8a0330a248fcc74581ba2be49fc980954723de5a34c0d94052fda52544f78fe51356652ab82c9e922be27ac980963b2c2a44dca3b970522f9457e980915f31ae58ecaa391ef2d1a4ee4779959313d25dac4fc89eb21064ccc387967d2f4641ac36091352d324a042b698492c2a0f44a3b975713f561268f78517309258cc50157a3aa8e47bc89b97a30a2e612450196af12be58caac9cef323de4c04ac9968d27724aa43d8949522ca06c44f586b122e2509c8355757aeae601aac2d58526724e8c5018f29266e6142779d1ef2602564caa394531de662148af98d72c765c04b4693b931ea27a4bb589f913d64cccb3e92432c2a44dca3b96bf20d5490e4f491d913da47bc28b98491406490c8bf58f5a3de4c04ac9968d31ea06c4c0d9494b1eb27b498091ef2d1a63d4b0a83d1078227ecb2292d12b0a27e48a7978913c959164fd964513da551ca2993a32dca56cc7a9852713de103490d92d52f135e244f5936323bd4b563d589fb22be635c4f292d524dd5b96b228a0313ba255c49e9586b1eb5a348f796452602606c9d198f52dca280a921d2d113f25b7cac291ef0a2e27b4a298a0330a2486c443840f248650d4a2d95671dbe3deca7e90bb2f5a4a3427a8f5b2a0642ca980d30113d53d7ea4a8f5f283d56ceac29338a6035a3498089ad2b6660f44f455b3a60247bcb4695b3270e280a9bdd21b26f659729c3d615247e5c2c9c35867a47e55fa980d5b3260227b450196af12be420cc6f5301ad1a6114ad98a0324fe4ccc980968d23c2619c8f793b92b5227947ed91652e9e511c9b489f930a248fc9d7574fa77247bcb46927f0a2e661cba6974f271e27a41368f4125ce27bcc2787ef1f665a1a973d1e124fe47bcac592e72f593d067a091df13ba4a5a973d6df25ce63e44fd5301ad1a49fc8f098672b5227947ed913707820f349809449291646e4ba697a50f7a27a482997ad2d0d56ce8f7968d27724e64c0d89ef292a4e8c7af933922ca4eecad993a72b4e49fc99996ff2d2656a4c3389e51d5a5e244f491a71fce1eac0b2903d09aa145c89b9301237251248239034ad27606cb0a8517135a146420a921b12a156ce8f7968d30364e8c9dd9495273227bc9dc98592b6627b493f9693266663dc38f94ed2602511c9478517250e26b428c9715082956cec0d91ef32f64784980994b13563f949c25701ad1a41fcb8095b3211e49fc8d2944724724e644f789af329548e6b80908f13d641fc93f968d2b66469491c944713da47bcbb5944b0d561b048be8a0313f259f4b19544ba8961f144d7943ea34b5c04847907f2d1a49fcad991a528ee641c4d7943cb09347bcc0d98492745641e847927f13da27ac36099070e1241fcb4691ef2e025dac4fc967d2b664694a3b89af2c66652c81c8a02b20f41fc8be51a5a11e41fcb80968d2b665c148be56af93ba5abab82d8832d1a47bcbb589f92eae635caa389eb208a49fc4f687c52cfa5c148d2942b247e63a28d2c7070f8a3ecc4f6969924be1b048d28965287d5c16c6b89f9208a18742b69705320d423eb4691ef2e025dac4fc95b320fe423cb0a83d1288e27ecc6b915f28ee27acbd8975720d65cdc99987072e0a497cb3e856d300d423eb4691ef2e025dac4fc95b323b241fc9dc8517269a27ac999870929da423caa398d722be44a4afe96bf233a532498291ed14055afe4fc967d0e0e5d5cb82856d2d7e5a6492f941326d95afe4fc975723de50acc0d98e8a11f5a34b8095b320fe511c4d6983cae035c044f555678816103cb6f9566ae0341fc4f4942f2d1a5c04844936320d5)))) (q (q (ReplayFast.packedGroup 6 0x4b7ccc793c51dae357cc9996091aa64d2493a94031e9e3d829a4d7d913d664144f897a72d1231b4c7189ef199e4b949a4561787de02c494896172c715dbec828cf318da27ac4f897a727aa536461c968929d643b463093d319924f74c7197d91f7a600c9ef8cc31c1246ac8f5950913ca02c4820976f21ca6524bda9343236e665496f8ed71f7e561c4fd91452f424a445379639b2de662aae6d8e3206e4b444fc8925320a27c44f590bd20c238fc71e95952b9a24ec35a8f272c7227bc8bc8f5332c25e2a87acd9713f64f54a6c94eb21da31849e98cc927ba5f647de980327be663c87a8e47332657ac86b93fb1c7e38f482f95cd326e5bca830d8e320c245b4a2a996f317e62ac8f5923f2a82641410d821713e258fca319909280e280ac84d8bf315627acb1f923f23d64724c8492ff036651740779509238a27ec94398772fe626ca8e2d145238a3b2c9485909b17e64244f598ab2776149c9f8841113f65854c3b89b329425c24867947eac7f48fc8f581af03625424a2e963f01de4bfca038a432776280cc9f975b13de1bd43769486aa8362fcc5591eb247e4784c71954128a606bc0d281b126ce542497f89e5277649e405898b721e6280cb1f90ad148608ecbad94230dea4c9a830d061320a27c493f98e325d247acc22923f259646340d581b32e964eeca03950914062794a0280b1316e43cc4f785ff0f5650ca830d06125d245a2830d8e303626112c71d8e3264645b483089e925d247acc22976b247e45a49659165035a27e4ac2979722663f92c71d8e3315662fac71d68d24f24b4470498e323d65712c71cc6d13d6391c4f4906131c65d34b469861312e49e450191411cea4c4ca7390d71fee3824cc397992b065f649e68c3b201e402cc8a8fbb2b46602cc2590db2f9631845d390df198e4f4c9668c2b19863bac62193e726a243bc9f2994327fa32fc9f493f51dea66549ef8d6323d6625c8308c3b28a6475c7a98ccf2b59638e83091e131c665bcb0380b7234d581e4f4960713d5638e93c90612a82638c98389eb313227ec50191e120c227a4c7691eb0142514c91f90ad1d9a03bc8a281ad0a4e483aae2cc6d13d639d498994e7140646acbec989720c2514c8eb95c51ea627c44f78ccf201a40fcaf697ff2642261c95d89e5266a4f3c4d95307ad1a39d498994e725a2280c8d597d9312e4184aa3988528a6475c98358e3ad1a39d498994e725a2280c8d597d9312e4184c71988d2a8e6214a29930793d631b47048f5313de333c8069306b11b280c94891eb13d662644fd923f2289638e7a38a02b12f625c93c8a0331c647ac8eb57a5af4a4974c4658e393e227a4c71916d26464764c4b92d113f227ac9db89e502ce49e4501996f317e4784803906123d648fc058804b21e642b49978ecd221a27eac71c9e920c2402480391e131c663828ecd1e1200e41844f4968d23b24c8c4f8916d31c6645c4f25061a0c252bc93c8a02a0c34184704990518da3e4461d89e913de56644f597d923d649fc73a8e47201e401caca927914064c4c8d5911329ce3d5486b8b8d231541868309279140541864fc8e092fb23e44668927f13d631b473a9905235652bc8079007201a5fdc83054afa4fe3e444f78f5323d6444cc8289f1295e62fc991932f32c248fcb7789fb2dae4432a57d11322da500a997d287265d3e46c5f98ab1f2245b499192d1320a49fc4f58217043665bc4ee8a0323565f6473a931329ce382463689e923d648fca57914507d60fbc9489415199e40348a7901d13c9453ec8b89f0a82b48fc8f591c924ea50540d680eea95f49fcc5f923f23d662ac7c8916d26464b444fc990513e227aca578217043665bc4ee8a0313d227ec8a79287110e43844f289b32836012c879934d2dee470c750942d1d963aac948914908223af4a62807b00f2545ca8c907726b24a9475d8eff1e16610406a4f91a4fe62fc4ee8a0323565f6473a931329ce3824c5589eb320a27c463689e92db256cc4fc92cb308a500c6679133201a3e444fd9287265d4036807900d200e40fa899d23f23d6277450198ab13d244cc4f2914f27e245140d683eb271651727c8d84531564b2c91f91eb13d2277450195b3320a27c49f89145034606b41f599172f364e2c4f296171f214cbe4f59877265e63ac4d999452c765122983c9f113d6457498397fea07f33cc4f897a718765a24a7590ed18c24f4c661917328ea35a44fc93d529b233249ee93e730064f7cbc1903f18565e4c6218d5d24d635cc96f9522a11b277484652d1a3d63d564f58f5522da5a349689279140662fca1089b3269a41fc4f799611ea65eac88b945313d24ddc9ff89e532de475c9498217041a4a444f892152fe63b2cc60507f93d63d548b69279140641fc9ff957732965b3ca29507fad1a3d548b692d1284226cc4f592791406475c4f8907f1fee5f94ad4961928ed41fe4f5968d1eaa45b493c8a0323ae27c49689421136662fc4f297f320fe61dc4fd834305de55fabf9d7f32c766282abbc9ed32f6426c7a99576aaff27941d0957f009a47ac78c990cb18341fcc6057f3a89252827aad76b13d23d544f6997b13d6552c9ff4f55aed627a4a8489e501625dac4f489eb1eaa54244f297f325a24e8c9dd91e1259227c4c82938923c6517c8f4936313de280c9b3928f20d65d9c3d589dd1f9e) (q (ReplayFast.packedGroup 6 0x4cb48a258c9a3ee5154a2998c9247e491cc21909ab19351547ff89f121066324aeb5915a8aa27ec4f598772c6a645483586c12c064c8c8f5916d0ec6637c974923f1406514c9d195d7a8aa575c7ff89f0ac0727ec70498bf23ee5154b0a89eb30ee41acb01968d3132551c73a86c12c6a31b4c5589dd310a4b44a298a032626611cabb8fff2356539c667899f201a5c1ab0ad1f7196951564f691f7a3ee49e450151f7a3ee515473a916d2c2a27ac764931329ce418461c996f2f7653ac8768c6d331a53649d9986124fe641497495cd171a638c9f695091c12475c4f297d9247e60ac1f589f119e663147de967f13de451420697a729ba27e4c018f3525ca27ec6ca997332864f7c6bf96791c8e639cab7596fa3ee515473a916d32de49fcc8292e92c2a57345c690611872638cafa94e921da49e44d98e0914064c4cbec91eb30563d1c8d594e7279a514c4f789f119e65374b1392e52d1230ac8208c431dd6318c87d90f9198632fc8b993e727ee51d4c0191b727be4b7c76b89eb2a12279405898c528ba27e46b4914b1f7e44b4b2d53e7ad1253ac9f38fbd198e31bcbd39074a3ef47dc8f099052c02279405891a730b2446497492cb27265ba4974906131c647ac91f913ca3ef641497491eb28a55806c8298e313d65804bf2906aadd327ac97489f92dd249e4501996113de47dc8b2990520c2638cb00964d2296638cae693eb25d258548f58f4728ba6314c3797c913e24224af989e524ae454c7ce97e50ad265fc4aa92a728ee1c1c7e891e4a4ff49fc93c8a02a4ff333cc8292e930556416c828cf313d627c4bd38c6d20c230e4ae68b8d2d1249fcb0a8feb1366261cc7195951f0627e4b7c978332e651d49a68ccf27a94d36ae6923f23d6585493f8feb13664d34aca90513162280c97499611ea65c94c0a53d5b20a33cc63689eb13e25e9c9ea94d920c230e4b4494eb21da31849e98cc927ba638cbec8fbd30064f7cc588a03235649fcb0a8feb1366261caca8f8313f25be4bc18c2b188638246b48e752626539c93592df1dae3efccad56f992461ad4b7c4febb1c657344f58f8313f256547f58fe92dd602c47f1916d1ad2414493f8e7531624c4ca738a0325d247ac91f92cb28ba5a040749265243610348a497b332c55bae4f286b32dd53e0eae698e323d66314a8489e4b28753ac9728c2b18863174ca18cbf27ee3e0ccb48cceab2b5734c7191eb2b2a27e4c62950913c95656c8289f124fe5854aca916d32de086c4d9924b130e638c4f5990513e25e9cbec968929d657345c6904121ca31b48308c3921da31849e98cc326864564cca8cf3236e4b7c76b923f23d656fc9ea94d919924f747de980327be62c450191ab1c1249fc73a931329ce542485e89e5318a35a47df9587225a43d4b2d931cab2b573491f91eb31c656fcc828cf318da27ac4f897a727aa53648308c392d1253ac8768c6127a633249ee97d91f7a600c9ef8cc33162280c8d58e0924fe39d498994e725d22e34a01968113de333c9729173185651d4621926b25be3b5c72395092c9a42f44f298590d6a631405892192b2a548c6b48fd321ae4574ac399932ede424c8438b74b16364144f8927f2c2a2604c585615ac2a57345c6906131c641c45019313206e3e7c73a938d1e8a4a1ca7398fd2c3627ec8f091eb247e5c2c7a38343082259fc4f889f91ad2391c1f7938b2b7e2494074996321fa4f0c948961d2ede41344f790bd21ae40ecb2695cb2b29658e72395cd247e47ac81b8b8d20c2149c29194531c7a5dbc86b4f9fa0e2280c81b961531c64a1c4fd89ad1f3e63f2838d8e3250e27ec97491eb247e41c4cb189f9124a6142764d8bf156e26caae6d5cd25d23b2495589ef1ea649e450152aba55627e497492d0a557418495592e92b9a534c8f59452a9a76164b4692e925a2638c492857d29a61eacae6906126ce40249cd994f25e6279480d98bf24f2280c7ff8f5313e202c4b5b95d92c5e3f6c92e97a528e217f47fa562f93e23d144d0962f32764672804d1e129a6573483098e32d1a589c804901126ce6164492857d0f565144bfb8a031ffe27c4be889b32c2a3d14b1798673276486cca096faafa3402480897f714063ffc9b39859124a45b4be894db11166332a69d4d313d55f46369892530b245b4be8901929b65fdc5018fff13e2631cc65987d2b79534e97492d113f2418495598e32a8e1a9435a94d313e2475cbfb8a02a9a7551cae692e928a65a34c7190610f564b444fc92ab0afa534cb1386b313ca6214793948523ae49e45015485adf65214c4193cf13653c9e3878f26ab9b64144f8968d31c642f4ae689dd211a5854974923f26f64e12ae6d8e32d1a27aca8489e50162391cc828cf318da27c4bd393d529b2418461c968929d643b463093d319924f7473a8a03262640dcae694e725a2435c4fc8d692fb247ac91f91ab1c123ef4661980327be647c4fd914507d60fbcb0b97b5259a4f148729949268652240b281f9003246dccca979b25be663c06f8d5f2ff652ec66894fb20463c9ac8fc9f9124a15f4b468887323e48149979029204e5144312942aa78b64146798c6d13d627c4bd393d529b2418461c968929d643b463093d319924f74c7197d91f7a600c9ef8cc31c1246ac91f91eb206e54244f289fb228a585cbda92cd21ca65249a191b7332a) (ReplayFast.packedGroup 5 0x3d4c974916d280561c69748f5322da44d44f79871262206748ea4f539ea627a4a8793232aee50fcca589ef25d24754cb08fdf24c6067497f55779ea627a4a87957713f65134ca255779fbe52747a99323329627bc4f499612aee40dcc2c92e9241a62fca34927924c64ab4a4996df25224bfc8de91449ea73d4c4f7994b22ae27aac32c9ef21ae44d4c32936d22293d4e7a992a925d252744f289eb228247d49ff91eb23924864060996124ea484c0d891b331f227ec83594a731ca5e841a296a921461f2477891f726fd6396b41804d1d7e3d74c728ec9224e26ca8d9d96123d64ba48d99236ac2b58548064ffb9ff651528ead1d528a93cce7999454a3ef47dca7c5777a8aa47dcbbb5857b0ae51528c4d18928a958d6b1a9454aa1f543ca2a54d7a3ee535ca2a544fa89e5152cc0d98128a9552eaa59454ae1b47dcb865683ad06515288ad11528a965aecb59454a107420ca2a56a9a3ee5aa298bd1f7262d528ea519454adeb5854b7a520ba4165152ca5d1f73295642ec859454af2b5e54a2a56abad5651529ffd1f727fd466e8cd9454a147428ca2a51358e6e51529cfc7a528a942764b09454a48f257ca2a597bb2f6515279bc76b28a9576e3b39454a2831ac4a2a50d78f465152a1fd1f7287d55de8fb957726455276b559454a06f012c4f256cba8aa27c4b65903723d65f74a4e81b1220d5e3691f804b24655256b65903728aa5134b658e7524f24c4ca7394952f1a391c86b8e3f1c7a4504aed89431276257c79b89ef248e543c84e89eaa48f47dca2a92a90f46491c9cf4f37a8aa257cb6599611ea63cdc0bb997b13d651548fb909d226a4914a1f5495ad965254954993ea92b51544f79495247e491c4f5909da8aa47dcc8a909d2646652cb675495a2da61129f8d6cb247e47ac9f89842ad9749e4501544db22a5134b65916d292a49e4a018a02a92b48fcb65916d322a5134a4a91652db261ac4fc91eb31d26142c35d45523ee6454c3589ef1406618c81589f10e6e4c548359915289a47ac4f597e530ee279484d89fab0d75154c8a944d2d9645b4b4691eb247e280cc3589eb0d7e2794025960cad976454a26923f2d9614449d156cba3ee5154b46923f322a513481589f12646491cb5489eb0d6247acb6586f722ae27bccb090811405645697491eb32295b7e4f7996113ca5b7c79082f92462636c8e3960b035a068c0ce91c3285a42847508eed1d56436481e5157a8aa47dc39b932322ae5aa2b6cd16d2db16456c8a8a0313ba5572c8ad1f728aa514c4f596ab13ca64547a98fff13de27c439b909b31921b0498a955b211262bca2e509ba8aa1e94025923f28ba))) (q (ReplayFast.packedGroup 4 0x4fae4fc93eb23d745b496891eb06864c8cbcb804d2a1227928b6d16d13ba55728b6d49d14064ba48b696cb247e47aca0189e913de27ac86b944f22965a0caa54f5393e25276a4e8a0313ba62faa4ed49d13ca3d4c8b69135211265ecaed8f37308a5164a2e5135a5d23d4c8b6940313de44d491f984522ca47acad99547293a279484e89eb3132535c4fd89f92b4a0bbc95e89e932163fecc2b54d7a5d262644fd914507d65e344f4914129ad42767a9909d2a8e5d14974916d280627bc89a923f27464eec8f592d1273e4abc4fc93270fd627acc4c90452aba27ec4d491451fb6523c8cd83f724ba497ca3955479ea645b4a4e89e52a8e4224cbd95db1e6e6114a2e916520d9551e7a9916d2a8e27a4954940513de44d486b931713d5551eaa38f5322da4ba4a4e89e5248e427498892a92f3e610ca0281b1277627bcac49795220e5d2cbbb986524314c46aa38c3b262227bc66797dd1ea64274c3892e92b125184b0d910719e6491ca4a91ab1c125a24a7589eb18da5e9cb868b8d27e241044fd8d952de95f767a992e922da5f749888ccf1ea64ba4b6c89f9248e45b484197f72b66527481b9547235638244f281a3247e3ccca2689fb228a29bc1f5932d2f36662c948544da89a39d498994e718da27ac97490431ec64624cc09614a623) (q (ReplayFast.packedGroup 2 0x5b3cc8a58aba93a27acc55916d1ea65a3493c8a031ffe4fb491f910728a645148f596ab2d9e0fac1f789e527fe4504492920b24665e348a58ebf2c9a50ec4f7996124ea484c7ae98e522425aa427094a2ad1b45b4c558f5313d65a3499191412e2562ae8b689f931564b4499193eb2c6a27eac55d8ab317d) (ReplayFast.packedGroup 0 0x4ba4c5589fb32d645b4a4e89eb13d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2102100100000000100100000000000000010002000000000100100002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2102100100000000100100000000000000010002000000000100100002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2102100100000000100100000000000000010002000000000100100002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 44, 56, 97, 112, 176, 188, 224, 236, 241, 248, 253] 0x2102100100000000100100000000000000010002000000000100100002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 56 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 55 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 88 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 23) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 23 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 112 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 118 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 53) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 53 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 120 ≠ false
    have hv : Q7.OrbitH7.ext p d 120 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 124 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 59 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
