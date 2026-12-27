import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1fe3c4778e7)) (.fork (leaf 0xf21dc3a859) (leaf 0x12be50278))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xd55a3344)) (leaf 0x1de2bc5588f))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xc21742884d)) (.fork (leaf 0x1b22844c889) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0x12f8ae)) (leaf 0x1131cb)))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x18e25c47887) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xe214426849) (leaf 0xe8dca252)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0xbcd722e2)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x11462126a)) (leaf 0x1fe37c6d8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0xfe1ec3b83f) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xca15422805) (leaf 0xde5b524c)) (leaf 0x1ea2d452835))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xb1d5c2b6)) (leaf 0x1ba2744a88d)) (.fork (.fork (leaf 0xea1a432863) (leaf 0x109e0c416)) (leaf 0x1ea3746a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x6a0940a805)) (.fork (leaf 0x1a626c49883) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xf45e13c0)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xc9d8c240)) (leaf 0x1622a452829)) (.fork (.fork (leaf 0x1e21c434831) (leaf 0x11fe38270)) (leaf 0x1f23a4738c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 60 [59, 58, 44] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(prev h 10 5 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(pinD h 22 1 (by decide))⟩,(bitC h 36 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(up h 67 [71, 75, 99] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 16 2 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(prev h 3 5 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 28 5 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 2] (by decide)),(inc h 13 2 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(prev h 0 4 (by decide))⟩,(up h 78 [74, 70, 110] (by decide))⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(prev h 25 5 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(cycle h [2, 10, 18, 26] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 19 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 7 3 (by decide))⟩,(up h 84 [82, 88, 20] (by decide))⟩,⟨⟨(up h 56 [52, 24, 120] (by decide)),(inc h 31 7 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a02402803) (leaf 0x1f23d45a875)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x18210418821) (leaf 0xd9dac356)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1622b4548a5)) (leaf 0x3343685d09e1362484501a)) (.fork (.fork (leaf 0xc217c2c851) (leaf 0x1318b2)) (leaf 0x1be33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0xf3)) (.fork (leaf 0x15a27446885) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12b8a6)) (leaf 0x1101bf))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xc2d7e23c)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xfe1c43784f) (leaf 0x11a62d26e)) (leaf 0x1da394718a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x14622c42883) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xe35bf24e)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0x1520c414827) (leaf 0xb7567236)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x10e615266)) (leaf 0x1f23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xc216410819)) (.fork (leaf 0x16e2644b893) (leaf 0x173ee05be))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xf8dea25a)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xd0d9a244)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x1ea1f43a835) (leaf 0x126645274)) (leaf 0x1da3ac718cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 18] (by decide)),(up h 122 [124, 90, 58] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(prev h 11 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩,(low h 77 [79, 73, 69, 93, 109, 13] (by decide))⟩,⟨⟨(up h 48 [47, 44, 40] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 18 1 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 5 3 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 55 [56, 63, 39] (by decide)),(inc h 30 3 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 14 5 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 84] (by decide)),(inc h 2 1 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 26 7 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [12, 16, 44, 48] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 55 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 20 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(inc h 9 3 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 58 [62, 26, 122] (by decide)),(inc h 33 6 (by decide))⟩,(up h 117 [118, 113, 101] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x1fe3bc5786f)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x12de544a6))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xd7da834e)) (leaf 0x1822c454891))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x15229444885)) (.fork (leaf 0x1762744d88b) (leaf 0x2b7))) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x1308b0)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x5d03a)) (.fork (leaf 0x15222442809) (leaf 0x1478de))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0xec5d1254)) (leaf 0x1822fc5b83f))) (.fork (.fork (.fork (leaf 0xe210418811) (leaf 0xbfd7823a)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x1da1c43684d) (leaf 0x116e2626c)) (leaf 0x1ca38c51863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x1f23d474879)) (.fork (leaf 0xfe1bc2f83f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0xe05b9370)) (leaf 0x17e2dc598a7))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0xb45612c0)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x10c611266)) (leaf 0x1ee35c698c7)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x19e23c2780f)) (.fork (leaf 0x16a2744c895) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xf21842c819) (leaf 0x12d8aa)) (leaf 0x19e32463847))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xcd593242)) (leaf 0x2e0580a914c29044028)) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x12363f272)) (leaf 0x1f23c4748c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(up h 119 [127, 87, 55] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(prev h 35 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 11 3 (by decide))⟩,(up h 88 [84, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(inc h 17 2 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [32, 8, 56] (by decide)),(inc h 4 4 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 54 [56, 38, 118] (by decide)),(inc h 29 3 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(prev h 13 6 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(prev h 1 2 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 26 3 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(inc h 8 3 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(inc h 32 7 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x9a12422805) (leaf 0xdc5b124a)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x1f23a46c8c9)) (leaf 0x13a26c4a81d)) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0x132834)) (leaf 0x1aa34c49853)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x14224447889) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xf1ddc256)) (leaf 0x20230458841))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0xc6585308)) (leaf 0x1131a7)) (.fork (.fork (leaf 0xe21bc34851) (leaf 0x11de34270)) (leaf 0x1ee3bc738e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1fe3dc5f87f)) (.fork (leaf 0x3105209411021441004) (leaf 0x144858))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xe65c5250)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0x1521a414809) (leaf 0x11c808)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0xe21a424829) (leaf 0x111e1c268)) (leaf 0x1ba36c6989b)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xfe1dc1f837)) (.fork (leaf 0x1b22644b889) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xfb5ef25c)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x123816)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xfe1dc33857) (leaf 0x12964b276)) (leaf 0x1e23b4668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(inc h 12 5 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,(up h 78 [77, 74, 14] (by decide))⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 18 6 (by decide))⟩,(up h 96 [88, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(prev h 6 3 (by decide))⟩,(bitC h 18 1 3 (by decide))⟩,⟨⟨(up h 56 [55, 52, 40] (by decide)),(inc h 31 3 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 127 [123, 95, 63] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 15 4 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [4, 52, 84] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(up h 52 [56, 36, 20] (by decide)),(inc h 27 7 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 21 4 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 59 [63, 51, 43] (by decide)),(inc h 34 5 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1f21e43a869) (leaf 0x12ce524a2))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0xd65a5348)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b634c2d853)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x158880))) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0xff5f725e)) (leaf 0x1da374668c5)))) (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x4e01c)) (.fork (leaf 0x1922a444887) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xe218428811) (leaf 0xeadce252)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0xe21041882f) (leaf 0x11d88a)) (leaf 0x15a2a452885)) (.fork (.fork (leaf 0xfa1c436865) (leaf 0x11562326a)) (leaf 0x1fe37c6b85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x2023e47a8e9)) (.fork (leaf 0xfe1ec2f83f) (leaf 0x140850))) (.fork (.fork (leaf 0xd216424845) (leaf 0xdf5b736c)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x11a804)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x10ae0e41a)) (leaf 0x1be3646b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c817) (leaf 0x11e22c0780b)) (.fork (leaf 0x16a2644a893) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xf55e33c4)) (leaf 0x19231442845))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xcbd90240)) (leaf 0x3a05c0b015229044028)) (.fork (.fork (leaf 0x3c0400710dc1b034030) (leaf 0x12163b272)) (leaf 0x1e23a4728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(prev h 35 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(prev h 10 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(pinD h 63 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(inc h 22 5 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 68 [67, 84, 100] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 8] (by decide)),(inc h 16 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 56] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 82 [84, 86, 66] (by decide))⟩,⟨⟨(up h 54 [56, 50, 62] (by decide)),(inc h 28 7 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 52] (by decide)),(prev h 13 4 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(prev h 25 7 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 76] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 19 6 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(inc h 7 7 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(inc h 32 3 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09404805) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0xfa1ec3a86d) (leaf 0x13e84c))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0xdb5af24a)) (leaf 0x3643c85d0b616628849032))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1fe3dc5f8b7)) (leaf 0x1ba2844e89b)) (.fork (.fork (leaf 0xc217428821) (leaf 0x105e04262)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x2702e03c04005006)) (.fork (leaf 0x19a2b44e88d) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xf0dda256)) (leaf 0x1822fc50841))) (.fork (.fork (.fork (leaf 0x6e0cc11813) (leaf 0xc458123c)) (leaf 0x1ce2a453887)) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x11c63126e)) (leaf 0x3d0760e81ca31052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x115183) (leaf 0x1438d6))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1288a0)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x1520c414825) (leaf 0xb8d6a2d2)) (leaf 0x1822844c821)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x10fe18268)) (leaf 0x3b03806c8d61a83204c058)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1422741081d)) (.fork (leaf 0x16e25c43817) (leaf 0x1528f4))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x12e8ac)) (leaf 0x3a0680c918c31044048))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xd259d244)) (leaf 0x1131ab)) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x128649276)) (leaf 0x1d638c658ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 18, 34] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(inc h 12 3 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,(up h 78 [77, 80, 110] (by decide))⟩,⟨⟨(up h 48 [46, 40, 16] (by decide)),(inc h 24 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 18 4 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 9] (by decide)),(inc h 5 6 (by decide))⟩,(up h 83 [84, 67, 115] (by decide))⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(inc h 30 7 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(bitC h 0 1 4 (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 84] (by decide)),(prev h 2 4 (by decide))⟩,(up h 80 [76, 96, 16] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 27 3 (by decide))⟩,(low h 108 [107, 106, 112, 100, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 9 6 (by decide))⟩,(bitC h 20 1 3 (by decide))⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(inc h 34 3 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x2023c476871)) (.fork (leaf 0xfe1f43d85b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x10613f) (leaf 0xd8daa352)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x1d232454889)) (.fork (leaf 0x17627c4d81b) (leaf 0x2bf))) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x102dfe260)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x64048)) (.fork (leaf 0x15226444809) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xb215429815) (leaf 0xeddd4254)) (leaf 0x17e2ec5b83f))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x11e80c)) (leaf 0x1ca2b452885)) (.fork (.fork (leaf 0x1de1c43786b) (leaf 0x118e2a26c)) (leaf 0x1da3a4728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x2023e46c879)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x12789e)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xb65652c8)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xf21c434867) (leaf 0x10d613266)) (leaf 0x1f23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x420740c815)) (.fork (leaf 0x16a2744a885) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xf7de825a)) (leaf 0x1ce32463847))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xcf597242)) (leaf 0x15a2ac5188b)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x124e42274)) (leaf 0x1f23a464869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(up h 120 [118, 128, 56] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(prev h 11 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(inc h 23 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 17 5 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 82 [86, 66, 114] (by decide))⟩,⟨⟨(up h 55 [56, 53, 119] (by decide)),(inc h 29 7 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(up h 124 [128, 108, 60] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(prev h 1 6 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 52 [51, 56, 60] (by decide)),(inc h 26 5 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 20 4 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 8 7 (by decide))⟩,(up h 85 [86, 81, 69] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(inc h 33 3 (by decide))⟩,(up h 116 [124, 100, 52] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x18a12422805) (leaf 0xdd5b324a)) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0x119882)) (leaf 0x1422744a81d)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x108e0a412)) (leaf 0x1ba3646a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x9211404805)) (.fork (leaf 0x1a625449883) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xf21842c857) (leaf 0xf35df258)) (leaf 0x400608be1782e058040))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xc8589310)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xe21b428831) (leaf 0x11ee36270)) (leaf 0x1ce38c638a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x12e23c44887) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xe7dc8250)) (leaf 0x1f62ec598ab))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0xbbd70238)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x11361f26a)) (leaf 0x3e86f0dc1b63284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xc216428849)) (.fork (leaf 0x1b22844c895) (leaf 0x15587a))) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0xfc5f125c)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xd45a1340)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x12a64d276)) (leaf 0x3d83f0780ed1d43906606c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 12 7 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 78 [80, 74, 14] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 25 3 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(inc h 19 2 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 6 7 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 56 [54, 40, 24] (by decide)),(inc h 31 5 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 15 7 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(inc h 3 3 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 28 3 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(inc h 21 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 10 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(inc h 34 7 (by decide))⟩,(low h 118 [117, 120, 114, 126, 102, 54] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1fe3c47786f)) (.fork (leaf 0x1f21e43b869) (leaf 0x12c6514a0))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xd5da4346)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1aa34c2a853)) (.fork (leaf 0x1b22844c819) (leaf 0x1578fe))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xfe5f525e)) (leaf 0x1da344668c5)))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x2023e4788c1)) (.fork (leaf 0x15226444887) (leaf 0x14685c))) (.fork (.fork (leaf 0xc214426811) (leaf 0xe9dcc252)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xbdd742e6)) (leaf 0x16a29451885)) (.fork (.fork (leaf 0xfa1c43686b) (leaf 0x114e2226a)) (leaf 0x1fe37c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x2023e47b8e9)) (.fork (leaf 0xfe1ec3783f) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0xdedb636a)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0xb2d5e2ba)) (leaf 0x1ba2744681d)) (.fork (.fork (leaf 0xea19431825) (leaf 0x10a60d418)) (leaf 0x1aa34c62895)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b815) (leaf 0xb21240c809)) (.fork (leaf 0x1a62cc49883) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xf4de23c2)) (leaf 0x19a32462845))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xcad8e240)) (leaf 0x1d22a452829)) (.fork (.fork (leaf 0x3c0400710dc1a028030) (leaf 0x139842)) (leaf 0x1d239c648a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 60 [59, 52, 124] (by decide)),(prev h 35 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(prev h 10 6 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 22 3 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 16 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(prev h 3 7 (by decide))⟩,(up h 82 [81, 90, 66] (by decide))⟩,⟨⟨(up h 54 [53, 56, 62] (by decide)),(inc h 28 6 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(prev h 13 3 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(prev h 0 6 (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(prev h 25 6 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 44] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 19 5 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(inc h 7 5 (by decide))⟩,(up h 84 [82, 116, 20] (by decide))⟩,⟨⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 116 [115, 100, 84] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x12589a)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x2023c4608b1)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xc21742c851) (leaf 0x105603262)) (leaf 0x1de37c6788f)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x7e07c)) (.fork (leaf 0x19a2b446885) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xf05d9256)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xc3d8023c)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x1de1fc3886f) (leaf 0x11b62f26e)) (leaf 0x1ea394718a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x3043085109211421842083) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xe45c124e)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1521a414827) (leaf 0xb8569236)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xe21a432849) (leaf 0x134838)) (leaf 0x1f236464859)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x16e25c49817) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xf95eb3d4)) (leaf 0x3a06c0d019231844048))) (.fork (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0xd1d9c244)) (leaf 0x1d62b45582b)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x13b846)) (leaf 0x1de3ac718ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(cycle h [88, 96, 120, 128] (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 48 [46, 44, 40] (by decide)),(inc h 24 3 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(filled h 61 (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 18 3 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 5 5 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 55 [56, 63, 119] (by decide)),(inc h 30 5 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(low h 65 [66, 67, 69, 73, 81, 97] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 14 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 52, 84] (by decide)),(inc h 2 3 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(prev h 20 7 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 61] (by decide)),(inc h 9 5 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x1e23bc748b1)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0xd85a9350)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x13a25446885)) (.fork (leaf 0x1762744d81b) (leaf 0x2bb))) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0x101dfc260)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x43)) (.fork (leaf 0x1922a448889) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xecdd23a2)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xc0d7a2f2)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xfe1c43786b) (leaf 0x117e2826c)) (leaf 0x1ce38c51863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2023e4748d9)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0xe0dba372)) (leaf 0x1ee2fc5b8b3))) (.fork (.fork (.fork (leaf 0x6e09c11807) (leaf 0xb55632c4)) (leaf 0x17e27c4d88f)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x10ce12266)) (leaf 0x1ee35c69897)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3a06c0a813)) (.fork (leaf 0x16a2644a885) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xf216424819) (leaf 0xf75e725a)) (leaf 0x1ae32463887))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xce595242)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x1ea1f43c875) (leaf 0x13a8c4)) (leaf 0x1e23a4648a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(up h 120 [119, 116, 88] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(prev h 11 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(inc h 23 3 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 68 [72, 84, 100] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(prev h 17 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(prev h 4 6 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 55 [56, 53, 63] (by decide)),(inc h 29 5 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(prev h 13 7 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 3] (by decide)),(prev h 1 4 (by decide))⟩,(up h 79 [77, 71, 95] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 26 4 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(inc h 20 3 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 8 5 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 58 [60, 62, 122] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x13466127c))) (.fork (.fork (leaf 0xaa12422805) (leaf 0xdcdb224a)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x2023fc7c8f7)) (leaf 0x1422744a88d)) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0x108609264)) (leaf 0x1ae34c49853)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x10a20c02803)) (.fork (leaf 0x1a625c4a893) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xf25dd3b8)) (leaf 0x400608bc1702c050040))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xc758730c)) (leaf 0x1d22a4538a5)) (.fork (.fork (leaf 0xe21b434851) (leaf 0x11e635270)) (leaf 0x1ee39c718c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xe75c7250)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xbad6e238)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x1358ba)) (leaf 0x1b634c6589b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xa213424845)) (.fork (leaf 0x1b22644b819) (leaf 0x1548f8))) (.fork (.fork (leaf 0xfa1842e855) (leaf 0xfbdf025c)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xd3da0246)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x129e4c276)) (leaf 0x1da394668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(inc h 12 6 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,(up h 78 [80, 74, 70] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(inc h 25 2 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(prev h 18 7 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(prev h 6 5 (by decide))⟩,(up h 84 [83, 82, 116] (by decide))⟩,⟨⟨(up h 56 [54, 52, 40] (by decide)),(inc h 31 4 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 15 6 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 3 1 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 76 [75, 108, 12] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(inc h 21 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 10 2 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(inc h 34 6 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x12d6534a4))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0xd75a7248)) (leaf 0x1e2304588ad))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ce38c33863)) (.fork (leaf 0x1762744d893) (leaf 0x2b3))) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x1005f925e)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x5a034)) (.fork (leaf 0x19226444885) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x12a824)) (leaf 0x1822fc5d83f))) (.fork (.fork (.fork (leaf 0xe20c414811) (leaf 0xbed7623a)) (leaf 0x15a2a452825)) (.fork (.fork (leaf 0xfa1c43684d) (leaf 0x13683c)) (leaf 0x1ce39471863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x2023e47a879)) (.fork (leaf 0xfe1dc3783f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0xdfdb836e)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xb3d60234)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x1338b6)) (leaf 0x1b235c69897)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c815) (leaf 0x13e23c0f80f)) (.fork (leaf 0x16a2744a893) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xc216424819) (leaf 0xf5de43c6)) (leaf 0x1ca33462885))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x121892)) (leaf 0x3a05c0a914c29044028)) (.fork (.fork (leaf 0x2003886e0d81a028030) (leaf 0x12263d272)) (leaf 0x1f23a4728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(prev h 35 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(inc h 11 2 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(inc h 22 7 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 8, 56] (by decide)),(inc h 4 2 (by decide))⟩,(up h 82 [84, 86, 18] (by decide))⟩,⟨⟨(up h 54 [56, 62, 38] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(up h 124 [122, 128, 60] (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(prev h 13 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 1 1 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 76] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(prev h 19 7 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(inc h 32 5 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a0940a805) (leaf 0x1f23dc738d7)) (.fork (leaf 0xfa1ec3685d) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0xdbdb024a)) (leaf 0x1141b3))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x2023fc608bf)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0x106e06262)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x13e23c4580f) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0xf15db256)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0xc4d82302)) (leaf 0x1ce2dc53887)) (.fork (.fork (leaf 0xe21bc36851) (leaf 0x1388c0)) (leaf 0x1ee3a4738e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x110a1f)) (.fork (leaf 0x3105209411822042804) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xe5dc4250)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0xb9d6c2d6)) (leaf 0x1c62ac528a3)) (.fork (.fork (leaf 0xf21c434829) (leaf 0x110e1a268)) (leaf 0x1be3746d8d3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x15229c14827)) (.fork (leaf 0x1b22644b895) (leaf 0x153876))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xfadee25c)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xd2d9e244)) (leaf 0x1da2b4558a5)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x128e4a276)) (leaf 0x1da3ac668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [10, 18, 66] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 62 [61, 54, 46] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(inc h 12 4 (by decide))⟩,(bitC h 24 1 3 (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(inc h 18 5 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(prev h 5 7 (by decide))⟩,(up h 83 [91, 67, 115] (by decide))⟩,⟨⟨(up h 56 [55, 54, 40] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 15 3 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(prev h 2 6 (by decide))⟩,(up h 81 [82, 85, 113] (by decide))⟩,⟨⟨(up h 52 [56, 60, 20] (by decide)),(inc h 27 5 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 21 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(inc h 9 7 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(inc h 34 4 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1f61fc3e87b) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1821041f831) (leaf 0xd95ab354)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0x1da3345688d)) (leaf 0x17626c4581b)) (.fork (.fork (leaf 0xc217c2e851) (leaf 0x103e00260)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x70060)) (.fork (leaf 0x15626c4788b) (leaf 0x148860))) (.fork (.fork (leaf 0xba15429815) (leaf 0xeedd63aa)) (leaf 0x1fe2fc5b83f))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xc1d7c23c)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x1378be)) (leaf 0x1d2394718a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x142854))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xe25bd24e)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0x11b806)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x10de14266)) (leaf 0x1f23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x13a2540e815)) (.fork (leaf 0x13a25442815) (leaf 0x1508f0))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xf85e925a)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x122894)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x125643274)) (leaf 0x1de3b4758e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(prev h 11 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 77 [69, 93, 13] (by decide))⟩,⟨⟨(up h 48 [47, 46, 40] (by decide)),(inc h 23 7 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(filled h 47 (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(prev h 17 7 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 5 1 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 14 3 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 26 6 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 20 5 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(inc h 33 4 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1141f7)) (.fork (leaf 0xfe1ec3b86f) (leaf 0x13f84e))) (.fork (.fork (leaf 0xca13422805) (leaf 0x12681c)) (leaf 0x1ea2d452895))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0xb0d5a2b2)) (leaf 0x1422744681d)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x10960b414)) (leaf 0x1b235469895)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x3a05406805)) (.fork (leaf 0x1a626c4b893) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xb215c24819) (leaf 0xf3de03be)) (leaf 0x400608be1782e0580a0))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x120890)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x1e21c436831) (leaf 0x11f637270)) (leaf 0x1e23a4738c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x18e23c44887) (leaf 0x1458da))) (.fork (.fork (leaf 0xe21842884f) (leaf 0x129822)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xbc571238)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x113e2026a)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xf21a42c849)) (.fork (leaf 0x1b22644a889) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0xfcdf225c)) (leaf 0x19a32c4584b))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xd4da2342)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0x106a0b) (leaf 0x13c848)) (leaf 0x1fe3c4778eb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(prev h 0 2 (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(prev h 25 4 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(prev h 19 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 56 [54, 24, 120] (by decide)),(inc h 31 6 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 56] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(inc h 3 4 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 28 4 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(inc h 21 7 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 10 4 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(pinD h 35 0 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1e23bc7386f)) (.fork (leaf 0x1f21e43b875) (leaf 0x12c651278))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0xd5da4246)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0xfa1b42e84d)) (.fork (leaf 0x14226444819) (leaf 0x15787e))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xfddf425e)) (leaf 0x1da3346584d)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x2023fc788c1)) (.fork (leaf 0x18e29c47887) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xe21842884d) (leaf 0xe95cb252)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xbd5732e4)) (leaf 0x15a29451885)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x114621440)) (leaf 0x1fe37c6d85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x1f23dc7a879)) (.fork (leaf 0xfe1ec3785f) (leaf 0x13766727e))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0xdedb624c)) (leaf 0x1ea2d44a835))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xb255d2b8)) (leaf 0x13a2544681d)) (.fork (.fork (leaf 0xd219431825) (leaf 0x10a60d264)) (leaf 0x1ba35469895)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x11e21c07807)) (.fork (leaf 0x1a62cc4d893) (leaf 0x14d86a))) (.fork (.fork (leaf 0xf21842c855) (leaf 0xf4de2258)) (leaf 0x19a32462885))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xca58d240)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x3c0400710d81a028030) (leaf 0x11fe3846e)) (leaf 0x1f23a4738a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(up h 119 [120, 115, 55] (by decide))⟩,⟨(up h 60 [59, 58, 124] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(inc h 10 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(cycle h [38, 46, 54, 62] (by decide))⟩,⟨(up h 76 [80, 68, 12] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 22 2 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(up h 67 [71, 83, 99] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(inc h 16 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(prev h 3 6 (by decide))⟩,(up h 82 [81, 86, 66] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(prev h 28 5 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(inc h 13 3 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(prev h 0 5 (by decide))⟩,(up h 78 [74, 70, 14] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 25 6 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(inc h 19 5 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 7 4 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(prev h 31 7 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a03402803) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1f61f43d83b) (leaf 0x130e5a4b2))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x12581a)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e23b4588ad)) (leaf 0x11519b)) (.fork (.fork (leaf 0xc217c28821) (leaf 0x104e02262)) (leaf 0x1de33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x7c078)) (.fork (leaf 0x19a27446885) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xefdd8256)) (leaf 0x1822fc588a1))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0xc357f2fc)) (leaf 0x16e2a453887)) (.fork (.fork (leaf 0xfe1c43782f) (leaf 0x11ae2e26e)) (leaf 0x1ea394718c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x3043085109211421841802) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1961342580b) (leaf 0xe3dc024e)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x1520a413809) (leaf 0xb7d68236)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0xf21c434865) (leaf 0x10e615428)) (leaf 0x1f236464899)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x14226410819)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x151872))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xf8dea3d2)) (leaf 0x3a06c0d019231044048))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xd159b244)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x126e46274)) (leaf 0x1da3ac718ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 6, 66] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 61 [62, 29, 125] (by decide)),(prev h 36 6 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(cycle h [86, 88, 118, 120] (by decide))⟩,(bitC h 12 1 4 (by decide))⟩,⟨⟨(up h 48 [47, 40, 16] (by decide)),(inc h 24 2 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 18 2 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(prev h 5 4 (by decide))⟩,(up h 83 [84, 91, 67] (by decide))⟩,⟨⟨(up h 55 [56, 63, 23] (by decide)),(inc h 30 4 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(low h 65 [67, 69, 73, 81, 97, 1] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(inc h 14 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 84] (by decide)),(inc h 2 2 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 52 [50, 56, 60] (by decide)),(prev h 26 7 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 20 6 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(inc h 9 4 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(inc h 33 7 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x114a27)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x13d84a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xd85a9248)) (leaf 0x1e2304588a9))) (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x19231444885)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x2b9))) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x1015fb260)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x60040)) (.fork (leaf 0x15226448889) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0xecdd2254)) (leaf 0x1fe3045f8af))) (.fork (.fork (.fork (leaf 0x1621c420831) (leaf 0xc057923a)) (leaf 0x16a2b452885)) (.fork (.fork (leaf 0x1da1f43684d) (leaf 0x11762726c)) (leaf 0x1d639c71863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x1f23d46c879)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0xe0dba24c)) (leaf 0x17e2dc59897))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xb4d622c2)) (leaf 0x14227c4d88f)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x10c611420)) (leaf 0x1ae34c63897)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x3205c0a813)) (.fork (leaf 0x1aa2744c895) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1b21842c819) (leaf 0xf6de625a)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0xcdd94242)) (leaf 0x3a05c0b015229852088)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x13a844)) (leaf 0x1f23c4748a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 11 4 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(inc h 23 2 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(inc h 17 3 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [32, 56, 88] (by decide)),(inc h 4 5 (by decide))⟩,(up h 82 [86, 90, 66] (by decide))⟩,⟨⟨(up h 54 [62, 38, 118] (by decide)),(inc h 29 4 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(inc h 13 7 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(prev h 1 3 (by decide))⟩,(up h 79 [80, 77, 71] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(prev h 26 3 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 44 [48, 12, 108] (by decide)),(inc h 20 2 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(inc h 8 4 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 116] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x1f23dc5b877)) (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x133e604be))) (.fork (.fork (leaf 0x18a13424845) (leaf 0xdc5b1360)) (leaf 0x1ea2d4598a5))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x2023e4788e9)) (leaf 0x1ba2744d81d)) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0x1328b4)) (leaf 0x1b635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x340580a012223044010) (leaf 0x14b866))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xf1ddc3b6)) (leaf 0x20230450841))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xc6d8630a)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xe21bc28831) (leaf 0x11de34466)) (leaf 0x1de39c718a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20440780d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3105208c11021441004) (leaf 0x1448d8))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xe6dc6250)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x11c888)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0x1d21c434849) (leaf 0x13583a)) (leaf 0x1be36c6989b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xfe1ec1f83b)) (.fork (leaf 0x13225c44819) (leaf 0x154878))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xfb5ef3dc)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x123896)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x12964b494)) (leaf 0x1e23b45686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(prev h 12 5 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩,(up h 78 [77, 110, 14] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 18 6 (by decide))⟩,(up h 96 [80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(prev h 6 4 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 56 [55, 40, 24] (by decide)),(prev h 31 3 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 40] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(inc h 15 5 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(up h 52 [56, 36, 116] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩,⟨(up h 76 [75, 68, 12] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 21 4 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(prev h 34 5 (by decide))⟩,(up h 118 [120, 86, 54] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1f21e43a859) (leaf 0x12d653278))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x124898)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ca38c32863)) (.fork (leaf 0x17627c4e89b) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0xffdf825e)) (leaf 0x1da3746688d)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x5602c)) (.fork (leaf 0x15226444885) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0xeb5cf252)) (leaf 0x1fe3045f8bb))) (.fork (.fork (.fork (leaf 0xe210418829) (leaf 0xbe57523a)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x115623444)) (leaf 0x116a2b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x2023e47a8d9)) (.fork (leaf 0xfe1dc3785f) (leaf 0x1408d0))) (.fork (.fork (leaf 0xd216424809) (leaf 0xdfdb824c)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x11a884)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x133836)) (leaf 0x1ee3646b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c817) (leaf 0x12223c0880f)) (.fork (leaf 0x13a25449885) (leaf 0x14e86c))) (.fork (.fork (leaf 0xf21842c849) (leaf 0xf5de4258)) (leaf 0x1aa33462885))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x121812)) (leaf 0x3a05c0b015229844028)) (.fork (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x121e3c272)) (leaf 0x1f23a4728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(inc h 22 6 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(inc h 16 7 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 56] (by decide)),(inc h 4 1 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(prev h 28 7 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 13 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(pinD h 1 1 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 44, 76] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(inc h 19 7 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(inc h 32 4 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a09404805) (leaf 0x1fe3e47b877)) (.fork (leaf 0xfa1ec3a85d) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0xdb5af35c)) (leaf 0x10f1b3))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1fe3ec5f8bb)) (leaf 0x1422744d81d)) (.fork (.fork (leaf 0xc216428821) (leaf 0x106605262)) (leaf 0x1a233464891)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x670ae13c24045086)) (.fork (leaf 0x15a2744680d) (leaf 0x14a864))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xf0dda3b2)) (leaf 0x2023045f841))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0xc4581300)) (leaf 0x1ce2a453827)) (.fork (.fork (leaf 0xe21bc36869) (leaf 0x138840)) (leaf 0x1de3a4738e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x18a23442883) (leaf 0x145683286))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xe55c3250)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xb956b2d4)) (leaf 0x1c629c528a3)) (.fork (.fork (leaf 0xf21c434849) (leaf 0x110619268)) (leaf 0x1151d9)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1c628c31823)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0xfa5ed25c)) (leaf 0x360680c918c31044048))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xd259d338)) (leaf 0x1da2c4568ab)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x128649490)) (leaf 0x1e23b4758ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 18, 66] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(prev h 12 3 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩,(up h 78 [77, 80, 14] (by decide))⟩,⟨⟨(up h 48 [44, 40, 16] (by decide)),(inc h 24 5 (by decide))⟩,(up h 104 [102, 100, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(prev h 18 4 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(prev h 5 6 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨⟨(up h 56 [55, 54, 52] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 66 [65, 70, 98] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 15 2 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(prev h 2 5 (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨⟨(up h 52 [56, 60, 36] (by decide)),(inc h 27 4 (by decide))⟩,(bitC h 43 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(inc h 21 2 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(prev h 9 6 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(prev h 34 3 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0xfe1f43d83b) (leaf 0x12fe584ae))) (.fork (.fork (leaf 0x820fc18821) (leaf 0xd95ab248)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x1ba3344e88d)) (.fork (leaf 0x17626c4981b) (leaf 0x63e))) (.fork (.fork (leaf 0xc217c2e859) (leaf 0x1035ff260)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x6604c)) (.fork (leaf 0x1922a444809) (leaf 0x1546a1540))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xee5d5254)) (leaf 0x1fe2fc5d83f))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x11e88c)) (leaf 0x15a29442825)) (.fork (.fork (leaf 0xfe1c437867) (leaf 0x13783e)) (leaf 0x1ea3a4728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0xe1dbc24e)) (leaf 0x1ee2dc598a7))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xb6d662ca)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x10d613424)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1322540c815)) (.fork (leaf 0x1aa2744a885) (leaf 0x1706d95b0))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xf7de83ce)) (leaf 0x19231c43847))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x122814)) (leaf 0x15a2ac5182b)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x124e42482)) (leaf 0x1f23a454869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(prev h 36 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 16] (by decide)),(inc h 11 6 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(finish h)⟩⟩,⟨⟨(up h 48 [47, 46, 44] (by decide)),(inc h 23 6 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 46 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 17 6 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 82 [86, 66, 18] (by decide))⟩,⟨⟨(up h 55 [56, 51, 63] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 114 [113, 116, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(inc h 14 2 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(prev h 1 7 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(prev h 26 5 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(prev h 54 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(prev h 20 4 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(prev h 33 3 (by decide))⟩,(up h 116 [124, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xaa13422805) (leaf 0xdd5b3364)) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0xb0559232)) (leaf 0x1ba2844e88d)) (.fork (.fork (leaf 0x1c619431823) (leaf 0x10960b264)) (leaf 0x1ea3646a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x11221404805)) (.fork (leaf 0x1a62cc4a893) (leaf 0x14c868))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xf3de0258)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x120810)) (leaf 0x1d22c4548a7)) (.fork (.fork (leaf 0x1e21c436851) (leaf 0x11ee3646a)) (leaf 0x3d8770e81ce31853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x14e23c44887) (leaf 0x14585a))) (.fork (.fork (leaf 0xe214427849) (leaf 0xe7dc838e)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xbbd702de)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x11361f43c)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xe21a428849)) (.fork (leaf 0x1422644a819) (leaf 0x1558fa))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xfc5f13e0)) (leaf 0x1d63346584b))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xd4da2246)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x105177) (leaf 0x12a64d498)) (leaf 0x1131ed))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(prev h 12 7 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(inc h 0 1 (by decide))⟩,(up h 78 [80, 70, 110] (by decide))⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(inc h 25 4 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 19 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 84 [83, 88, 116] (by decide))⟩,⟨⟨(up h 56 [54, 40, 120] (by decide)),(prev h 31 5 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 15 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(prev h 3 3 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(prev h 28 3 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩,⟨(up h 76 [74, 80, 12] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 21 6 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 10 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(bitC h 58 0 2 (by decide)),(prev h 34 7 (by decide))⟩,(bitC h 53 1 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x1f21e43b859) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xd65a5246)) (leaf 0x1622b454891))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1ae34c2b853)) (.fork (leaf 0x1b226444819) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xfedf625e)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x42004)) (.fork (leaf 0x19226444887) (leaf 0x1468dc))) (.fork (.fork (leaf 0xe218428849) (leaf 0xea5cd252)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x11d80a)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x114e22442)) (leaf 0x1fe37c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1fe1fc3d86f) (leaf 0x13866927e))) (.fork (.fork (leaf 0x18e12423807) (leaf 0xdf5b724c)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xb355f2bc)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x10ae0e264)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1322240c809)) (.fork (leaf 0x13a2644a893) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xb215424819) (leaf 0xf55e3258)) (leaf 0x1aa32462885))) (.fork (.fork (.fork (leaf 0xee0fc1b833) (leaf 0xcb58f240)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x3c0400710dc1b028030) (leaf 0x120e3a272)) (leaf 0x1f23c4748e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 10 7 (by decide))⟩,(up h 88 [86, 84, 72] (by decide))⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 76 [68, 108, 12] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 22 4 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 68 [67, 76, 100] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(inc h 16 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 28 6 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 63 [61, 55, 127] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(inc h 13 4 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(prev h 0 7 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 25 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(inc h 19 6 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 59] (by decide)),(inc h 7 6 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(inc h 32 2 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a03404805) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x1f61fc3d83b) (leaf 0x13165b4b4))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0xdadae24a)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x17e2ec5b8b3)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0xc21742c821) (leaf 0x105603404)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x7f07e)) (.fork (leaf 0x15a2344280d) (leaf 0x15aeae55a))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xf05d93b0)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xc3d802fe)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x11be3026e)) (leaf 0x1ca38c628a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x113183) (leaf 0x143856))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x128820)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xb85692d0)) (leaf 0x1822844c891)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x10f617268)) (leaf 0x1f23644c859)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xc21741081d)) (.fork (leaf 0x16e27c4b817) (leaf 0x152874))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x12e82c)) (leaf 0x3a06c0c918c31044048))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xd1d9c336)) (leaf 0x3543a85d0ae1562884502a)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x13b8c6)) (leaf 0x1f63ac718ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 18] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(prev h 36 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(inc h 12 2 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(up h 48 [46, 44, 16] (by decide)),(prev h 24 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(prev h 48 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(prev h 18 3 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(prev h 5 5 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(inc h 30 6 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(bitC h 0 1 3 (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(prev h 2 3 (by decide))⟩,(up h 80 [76, 72, 96] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 27 2 (by decide))⟩,(up h 108 [124, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(cycle h [14, 16, 46, 48] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(prev h 9 5 (by decide))⟩,(low h 85 [87, 81, 93, 69, 117, 21] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x1e23b474871)) (.fork (leaf 0xfe1f43d86b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0xd8daa248)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0xc20840c811) (leaf 0x19a31446885)) (.fork (leaf 0x1b62744d81b) (leaf 0x2bd))) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0x1025fd260)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xc3)) (.fork (leaf 0x1922a44c889) (leaf 0x153ea053e))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xed5d3254)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xc157b2f4)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x11862926c)) (leaf 0x1d638c51863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x2023e474879)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x12781e)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0xb5d642c6)) (leaf 0x17e27c4b88f)) (.fork (.fork (leaf 0xee19c31847) (leaf 0x10ce12422)) (leaf 0x3d86f0d81ae3184b056)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x1a624c29813)) (.fork (leaf 0x1aa2d44c895) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1b216424819) (leaf 0xf75e73cc)) (leaf 0x1ae32463847))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xced96242)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x124641274)) (leaf 0x1f23a4648a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(up h 120 [118, 116, 56] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(inc h 11 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 8, 48] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(inc h 23 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(prev h 46 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 17 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(prev h 4 7 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 29 6 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 124 [128, 116, 60] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(prev h 1 5 (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(prev h 26 4 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(prev h 20 3 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 8 6 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(inc h 33 2 (by decide))⟩,(up h 116 [124, 100, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xca12422805) (leaf 0xdcdb2362)) (leaf 0x1ea2d459895))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x119802)) (leaf 0x1ba2844e895)) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0x108e0a264)) (leaf 0x1b634c49853)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3205404805)) (.fork (leaf 0x1a626c4a893) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x12c828)) (leaf 0x400608be1782e050040))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xc7d8830e)) (leaf 0x15229c52829)) (.fork (.fork (leaf 0xe21b434831) (leaf 0x11e635468)) (leaf 0x1ee39c718a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x11e22443883) (leaf 0x14968b288))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xe75c738c)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0xbb56f238)) (leaf 0x1c62cc558a3)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x112e1e26a)) (leaf 0x1f636c6989b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x19231c24847)) (.fork (leaf 0x1422644a889) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xfbdf03de)) (leaf 0x1b63346584b))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xd45a1246)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x129e4c496)) (leaf 0x1da3345686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(prev h 12 6 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(pinD h 0 0 (by decide))⟩,(up h 78 [80, 74, 110] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 6 6 (by decide))⟩,(up h 84 [83, 82, 20] (by decide))⟩,⟨⟨(up h 56 [54, 52, 24] (by decide)),(prev h 31 4 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 67 [68, 65, 71] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(prev h 15 6 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(inc h 3 2 (by decide))⟩,(up h 81 [85, 89, 113] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(inc h 28 2 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 21 5 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 10 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(prev h 34 6 (by decide))⟩,(up h 118 [102, 86, 54] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x1fe3bc6786f)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x12de54278))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xd7da8248)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1d638c35863)) (.fork (leaf 0x13a26c4981b) (leaf 0x2b5))) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x130830)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x5b036)) (.fork (leaf 0x1922a444885) (leaf 0x14785e))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x12a8a4)) (leaf 0x1fe3045f8b7))) (.fork (.fork (.fork (leaf 0x1621c418829) (leaf 0xbf57723a)) (leaf 0x16a2a452885)) (.fork (.fork (leaf 0x1da1f43886d) (leaf 0x11662526c)) (leaf 0x1d639471863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x1f23d4748d9)) (.fork (leaf 0xfe1dc2f83f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0xe05b924c)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0xb4561234)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x10be10266)) (leaf 0x1be35c69897)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x15e23c1780f)) (.fork (leaf 0x13a2644a885) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0x12d82a)) (leaf 0x19a31442845))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xccd92242)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0x122e3e272)) (leaf 0x1d2394648a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(up h 119 [127, 103, 55] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 11 3 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 56, 88] (by decide)),(inc h 4 3 (by decide))⟩,(up h 82 [84, 90, 66] (by decide))⟩,⟨⟨(up h 54 [56, 62, 118] (by decide)),(inc h 29 2 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(up h 124 [122, 116, 108] (by decide))⟩,⟨(up h 63 [59, 47, 31] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(inc h 13 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(inc h 1 2 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 26 2 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(inc h 8 2 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(inc h 32 6 (by decide))⟩,(up h 116 [114, 100, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1f23dc738b7)) (.fork (leaf 0xfa1d43685d) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xdbdb035e)) (leaf 0x1161b3))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1a2334648c5)) (leaf 0x1ba2744d895)) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0x107607262)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x790da1ac35061092)) (.fork (leaf 0x19e27c4780f) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xf15db3b4)) (leaf 0x1822c450841))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xc5d84306)) (leaf 0x34c3985b0ae14e28843026)) (.fork (.fork (leaf 0xe21bc36831) (leaf 0x11d633270)) (leaf 0x1d239c718a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x2023fc5f87f)) (.fork (leaf 0x3105209411821441004) (leaf 0x146685286))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xe5dc4386)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x1521a418829) (leaf 0xba56d2d8)) (leaf 0x1c62cc528a3)) (.fork (.fork (leaf 0x1d21e438869) (leaf 0x11161b268)) (leaf 0x1ba36c698cb)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xe21a418829)) (.fork (leaf 0x1422644b889) (leaf 0x1538f6))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xfadee3da)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0xf60ec1581b) (leaf 0xd2d9e33a)) (leaf 0x1da2b45588d)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x128e4a492)) (leaf 0x1e23b4728ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 12 4 (by decide))⟩,(bitC h 24 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,(up h 78 [77, 74, 110] (by decide))⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(prev h 18 5 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(prev h 6 2 (by decide))⟩,(low h 83 [81, 87, 91, 67, 115, 19] (by decide))⟩,⟨⟨(up h 56 [55, 54, 24] (by decide)),(inc h 31 2 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(up h 127 [128, 95, 63] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 15 3 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 52, 84] (by decide)),(prev h 2 7 (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨⟨(up h 52 [56, 60, 116] (by decide)),(inc h 27 6 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 21 3 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 61] (by decide)),(prev h 9 7 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(prev h 34 4 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1f23d46a8b5)) (.fork (leaf 0xfa1ec3583b) (leaf 0x1306594b0))) (.fork (.fork (leaf 0x1821041f821) (leaf 0xd9dac248)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x1422744c895)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0xc217c2e821) (leaf 0x131832)) (leaf 0x19e32c6388f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x73)) (.fork (leaf 0x19a2744888d) (leaf 0x1488e0))) (.fork (.fork (leaf 0xea15429845) (leaf 0x12b826)) (leaf 0x37c3f85f8ba16c2b84f03e))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xc257d23c)) (leaf 0x15229c51827)) (.fork (.fork (leaf 0x1de1c437867) (leaf 0x119e2c26e)) (leaf 0x1ea3b4728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x14621c42883) (leaf 0x1428d4))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xe2dbe24e)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x11b886)) (leaf 0x1422744c891)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x10de14426)) (leaf 0x1f23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x13225c0c817)) (.fork (leaf 0x1aa2d44e895) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xf85e93d0)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xd0599244)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x125e44274)) (leaf 0x1f63b4758e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 36 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(inc h 11 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 48 [47, 46, 16] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 5 2 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨⟨(up h 55 [56, 51, 119] (by decide)),(inc h 30 2 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 14 4 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 80 [78, 76, 72] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(prev h 20 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 9 2 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(inc h 33 5 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0x2023e47b8f5)) (.fork (leaf 0xfe1ec3b85f) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x12689c)) (leaf 0x16a2944a835))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0xb155b2b4)) (leaf 0x1ba2844e81d)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x109e0c264)) (leaf 0x1ba354698c5)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x9a11406805)) (.fork (leaf 0x1a62cc4b893) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xf45e1258)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xc958b240)) (leaf 0x1d22a453829)) (.fork (.fork (leaf 0xe21a428831) (leaf 0x11f63746c)) (leaf 0x1e23a4738a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x14e25c47887) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1298a2)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0xbc5712e0)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x113e2043e)) (leaf 0x1ba3344e85d)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x19a32c2684b)) (.fork (leaf 0x13225444819) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1ba1f43085d) (leaf 0x12f82e)) (leaf 0x3943a86d0ce19832c6108a))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xd55a3246)) (leaf 0x17e2bc5588f)) (.fork (.fork (leaf 0xf21dc3a869) (leaf 0x13c8c8)) (leaf 0x1e23bc7586f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(prev h 0 3 (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 25 5 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 19 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 7 2 (by decide))⟩,(up h 84 [83, 116, 20] (by decide))⟩,⟨⟨(up h 56 [52, 40, 24] (by decide)),(prev h 31 6 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(prev h 3 4 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(prev h 28 4 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 76 [74, 68, 12] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 110] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 101 [102, 103, 97, 109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 10 5 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨⟨(up h 60 [59, 58, 52] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 119 [120, 117, 55] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2752767cecf1a522712767cecb1d9e26d276acec71da93b2e7638ecb13453b1e7638e9b131d3b1e7638e991d8625e44bd897112e6258c4a789491176252a76aced51d963b3c7698ec51a5228ec6918a1b1472289451189a3136a27144ea89eb140a27944f389db13ba274c4e189b3134226644cd80f10a5a2222691ced31d8e3a6c7658ecf1a523b147648d231d9a27a44bc8a03131e28744d189ff136a27944e289d49da73b4c76289d69da73b4c69489c69da73b3c76989b69d9f3b2c76789a69d973b2c74d89909d973b1c765897e9d8f3a6476389649d33257474c895e9d9b3b345054ed59daa3b146948ed31d9e3a6c7658a1f1442282c7648a031a4627a44eb89c7136e269c4c8897d1d9b25c446389729a47282c4ed88db13b93b2650589f111be27ca76aced51d9e3b4c7628d291d363b1c5038a0913e227cc7648991134e26dc4e389d713d227ac4ed89d5138a26d44d1898f1a4625944bc80c312e1348e4ae8d2312bd3b267658ec712fa25fc4b989651ba6257a76aced51d8a34a47698ecf1d363b2c7638ec313da27bc4ed89d7138e26dc4d289a7133226444be897f12e2259c0128949129d3b3e74d8ecf13253a6e4c38e9b13113b567628ed513b13b164e58ea513993b566948ed5139134a64dd8e9d13793b567698ed513713b4e7698ecf135226ac4cc8993130e34a44c44ed59daa3b4c4d64ed59daa3b144cb4ed59daa3b244c24ed59daa3b344b74ed59daa3b444ad4ed59a32345c4a34ed39d8a3b3c4ca4ec59d923b144c14ec99d9a3b244b64ecd9da23b344ac4ed19a2e34544a24ecf9d8a3b2c4c04ec59d923b144b54ec99d9a3b244ab4ecd9a2a344c4a14ecb9d8a3b1c4b44ec59d923b144aa4ec99a2634444a04ec79d8a3b0c4a94ec59a22343c49f4ec39a1e343449e4ec199ca227c6714eb59d6a2f4275fceb5179d3af675a8bcc9d773ad45e54eb99d6a2f2275bcbc71d6b22545e24eb38012243c0054eb1801224340054eaf8012242c0054ead800a24240034eab800a241c0034ea9800a24140034ea7801223ac0054ea5800a235c0034ea3800223440014ea18002233c0014e9f800223340014e9d8002232c0014e9b800223240014e998002230c0014e979142225c4594e95913e22544584e93912e22844574e91912a227c4564e8f8fd2002a746c7e700153a2e3f2800a9d131f8c0054e878fc2002a742c7df00153a0e3ee800a9d031ee40054e7f8f6e002a73ec7b5001539ee3d9800a9cf31ec40054e778f5e002a73ac7ad001539ce3d5800a9ce31e9c0054e6f8f4a002a736c7a3001539ae3d0800a9cd31e7c0054e678f3a002a732c79b0015398e3cc800a9cc3002c3cb80089cbf002c3ca80089cbb002c3c980089cb7002c3c880089cb3002c3c780089caf002c3c680089cab1ddc0034e538eea001a728c773000d393e3b880069c9b1dbc0034e4b8eda001a724c755000d391e3a980069c8b1d440034e438e9e001a720c74d000d38fe3a580069c7b1d240034e3b8e8a001a71cc743000d38de3a080069c6b1cfc0034e338e7a001a718c73b000d38be39c80069c5b001c39b80049c57001c39a80049c53001c39980049c4f001c39880049c4b001c39780049c47001c39680049c431c940014e1f8e46000a70ec7210005386e38f80029c331c740014e178e36000a70ac6010005384e2ff80029c2317f40014e0f8af6002a706c5790015382e2bb800a9c1315d40054e078ae6002a702c5710015380e2b7800a9c0315b40054dff8ad6002a6fec557000537ee2aa80029bf3154c0014df7898a001a6fac4c3000d37ce26080069be312fc0034def897a001a6f6c4bb000d37ae25c80069bd312dc0034de7896a001a6f2c4b10005378e00184af0001378600184ad0001377e24e80029bbb120c0014ddb8902000a6ecc47f0005375e23e80029bab11ec0014dd388f2000a6e8c4770005373e1c180089b9b0e040044dcb86fe00226e4c37d0011371e1bd80089b8b0de40044dc386ee00226e0c357001136fe1aa80089b7b0d4c0044dbb86a200226dcc34f001136de1a680089b6b0d2c0044db3869200226d8c345001136be1a180089b5b0d040044dab867e00226d4c009067a002a6d3c0090676002a6d2c0090672002a6d1c2e70009368617280049b3f0b8c0024d9d85c200126cdc2df0009366616e80049b2f0b6c0024d9585b200126c9c2b50009364615980049b1f0ac40024d8d855e00126c5c2ad0009362615580049b0f0aa40024d85854e00126c1c2a50009360615180049aff0a7c0024d7d853a00126bdc29b000935e614c80049aef0a5c0024d75852a00126b9c0050526001a6b8c0050522001a6b7c005051e001a6b6c005051a001a6b5c277000135a613a80009acf09cc0004d6584e200026b1c181000135860bf80009abf05f40004d5d825600226adc1290011356609380089aaf04940044d55824600226a9c1210011354608f80089a9f041c0004d4d820a00026a5c1030001352608080009a8f021c0024d45810a00126a1c0830009350604080049a7f01fc0024d3d80fa001269dc07b000934e603c80049a6f01dc0024d3580ea0002699c073000134c603880009a5f018c0004d2d80c20002695c05f000134a602e80009a4f016c0004d2580b20002691c03d0001348601d80009a3f00e40004d1d806e) (ReplayFast.packedGroup 6 0x223c7d48668a0c3222c3f685df0be540ae45282ef2055417e26c858f0c9941763b282d71131416e0eb888ea0b3222c3e687c30b8e3a5c2f88e890bf1415e44388bf20a5415621c88a4a0a700c4443504ba09631aa824d049196d41468258c6ca09f412c637504da09232e2825cc671d5631a2824ccb31d6232d2823c8a5084210d2822d0191d261864326504391160e241c78e950be63ac47e5c5df1f95410645282eb086a3674199503f861a0bac199503d8412223c1048201041a224430a8666a077223c34386150a2640647208e3f0ccd3f5e7eb8c7ea0733f5c64050379fae320a81acc8f06323242819ccd3074a3352818c3c3078e36b480f502f85ea0a82816c1b7111940ae20c8432a053229417584190871409e28790091c4240967558e90a0473abc1a350219112145c3bd854aa03f0e6c1ca8e94a03b1a2c35c501b8d02224280cc4cd09be3a4a80bc1df111d40563bf88a50612226a809cea907a20a82808c88b0be217e47448fcaa01f22341e981b6a01b095444c4fd1914e114c7e8839b1d29402e452838d0865402628a80eb11213fce3eb87db1fe62262803c8930ac21ad2802c821114a0e3c21c50038b4a194474b881d0c9540061e588ef078d3ffe3fb8ff711493ff64108ffb886222927fcc881114a229c7fbc41b08653fd644e828306613fce1408ff184a622627f7c893114a10cc1dc82229fdb222c2f885f91d121fd474b4feb84a222627f4c2c7057a3a427f3c2cd11313d7e7af885b1cea1f1c74b4fe5858a0aec7484fe39126220434786b89fc3228c42f88211fbf10d44524fdd8bea222a7edc5a702ae223a7ecc88d032a3c527ebcc7b1d5a31f27eac20904593f4e449811904453f462298dc908ad3f3e43088a29eef3ddc0d986449c431dec3be8e929c2b229c43d88791c2a38844554fcd90f2229a7e5c5d71d2d3f2630a864a9f8f217c49a885a9f8b1d8c3b388991f870a1c1964fc18c2a192a7dfc06900ca22a27dec8a51afa3eee1e884309f7334dc7d98d7d065936fe6df8e949f6f1d7c3ac8e929f6b012c24888869f67348c1968d8d1b2a3a427d5c36b1f553ec61438d229b8f371c6e683c89f5f0ccc4808d229bcf379c7494e439c863a4a7d6c1931116161c2e74fab850e0f127d4cf6b1f4f169474b4fa5812e22227d1c4e50ccd3e863e187cd1d2d3e7e0ff888e9f3b07fc1088f0e9f3717642f18e969f33224c0c5811904453e5e145889c9f2b20cc415888f07ee229a7c9c41b08693e4604b81b69f1f0db41b78f8d892e17227c5c89d065a3e2617e82f911123e1e254889a9f0b16542c08e969f07011c7c0c09d019d3dfe1e988a49efb162c2be8e969ef7227417d83309ef3107443588a69eef165c4454f7588b2229a7b9ceb11d293dc616182b91d213dbe0de888c9edb115c4534f6b911e167430b86689ed31fcc4454f679126044435a4f65822604547b1c6b511253d864428893022622727afc8a310c224cc42f4f5d84ae22627adc82107c222327accd0b1a353bb67768c469eaf3bb46224f559dda310a7a9ceed18813bae7758b0c9ea33bac5854f4f9dd62c227a6ceeb160d3d2e7758b049e933bac5814ed59daa2a7276cced915113d1e76c8a869e8b3b645424f439db22a0a7a0ced915013b467688a629e7f3b445304f3d9da2297a79dced114b93ce67688a5a9da73b4c5284f379da6293a767cecf14653cd67678a309d973b2c4fe4f339d9627ea773cee713c13cc677389de9d8b3b144e84f2f9d8a273a694cd2913813cb669489be9d8f3b1c4d84ee19dc2267a795cee113393a6e74d898c9e533a6c4c54e999d32258a793ce9912c13b0e76189509e4b3b0c4a74f239a1a24ea790c8a110753c7e44b86fe9e3b22843144f1b912e119278cc89708c53c5e44f83f89e2b07044464f13913a0eb422583349e232274453831108ae11546c283ad06693c3e35c88929e1b122c24c8f0b806a221a784c6151e0e0f9c4474f078c2a1884782c1dd111d3c0e4468f018b0e191277fc1ff03b93bf6451882910b93bee11488929b030cb46c083309df302dc04b82bf01a93bde2cf85ab1d2d3bd644c823104fe0932779c23104993bc605a804501b13bbe1cc839f1d293bb661e8ea3187d3bae57f8ea11601348e197889c9da73b3c51b8ed31a453ba605c80bb111e3a442758ee39d523a4a767cecb1d9e3b8a769cecf1da62812765cee71d96278a767cecb1d9e279a773c9db13ba3b9604d888909ba02844434ee39402285c50c8ec913f53b2e7658ec513a53b2e7658d2913853b2e7638ecb13653b1e7708ec713413b864cc899b1db73b6c44484ab11153b6e0378887094e222a76aced91daa2a2a76cca7d1d4e29fa76aced51da63b3c53c8a671dbe3b6450d8a03140a27c44f280c113b53b667688ed51d8e3b2c6948ecf1d8a29e476f8a7b14c63b745278a351db226844d98edb1386274c4f34edf94d2299c4718a0a9dbb29a45338a3d11d228fa76dcec71d9634a47628a6914ce28d451b8a23144a285c5008ed9134226cc4e189d313c6276c4ee80ed0a4a222276cca25144629a45338999133603bc29388889dab3b4476a8a649da3295c74f8a589dab3b547678ed314a6295451e8a3f1da227945028d23146a3b5e51188e51449348e6918a1a9da328fc51e89db11ba2772769cecf1da627aa767cecf1d8a)) (q (ReplayFast.packedGroup 6 0x3a2c7bf8587112617c408e8193232e089a8ecd1d9114947a62c38f8ea3cf199c4474f7f9efe222a8f2c89b0d86129438a4fd99d22362c20a51cf8b0e17c4302860b23c7089c44951d99d1e3a241458283050e22648ec888905fa04548c282d10666226c7458e8d1116177c8f091e311221c5427d80dd0d861b1444391dd012a44c48a1909b062636346c588a722ca456c494888f042203648608027032a069c8e78fd8a3c73a3c744888905fa461444d85df1122478438a86c30d8a221c8ee91311b1a430a8f0c8891db6129484d91df812a221a7bfc605216d477617a809f2025474644d87190a761c528e3c8910d0e471a8ecc28311364764254888aa3b3222c16891c51d1e3a24141828b22ba405419982871132476c44391d92186363444d87150d8a14dc74691d1114a3a2c2ef889123ba3dfc04e8431086a410480983b508363a4420680af2156223a8eec88d0c0a3c042c38f5b228a10c28edc89b09461b0c38a51d185060a2c44991d11fa547667478e8905160a0c8e285611126088c8e8c89b114a064c1dc888b0952457485c901523a1475e7568e92a3ab186c0d3888ea3a733b41f48ceea3a310c47bf888ca39f161c32651859112226c07b80f91db622f48c251cd8c9a22328e5cd051a0d47261f38412a38f185480d51c5823a159444951c399da3e5467751c199ce3d6c67451bf914e42ac8ca88930d3a089a896c615225946f645182d1081d46ee0fd8890a373351c748519b812e466a8dbc145028222a28dad18d059e431a8d8c88d061e46cc05391b0a36722340db8f1507be066474851b1812245b4748830f22b546be04880f91a8e06e28cad195114d36ce1e38db3078546b605482a0a3572a7c2d38aa0a353168c45551a786de0dcc45187d91131469645e80f6a347226c389892f0e21468617682f71d21467e1899176a33b0b348cdc053019d46662368886a32f08040ff8203114e223c8cac829231d464e45390cf231d3d7612788b91eb9464674d8ee0a31f21ec453518d85960cb28c5cbd30d9e2f528c4cbe517ce090c12388a8a30f1f5c7e351858e2a460e3618886a3032224448913122f610840fa517f832a3c528bdc889226245ea8bec8890582459c8bdce91012203e28bcc88905fa0cb46c082c51112224489880f903ee07f42108d3d1d2145de15b8d22a2eb0cc419682c12285458e8b1915ca2e722440cf80dd03f945c61439167065945be44891311d22067c0fa516d8122029c8a1516b89c2138c7495169814a426a8b3c2b7058244c28b2c87d114d458e44d89170e31458644686b90cda19328afc8a7105221f28aec7131135456e43b88a6a2b3426c8abc0a5110d4556444809122a7037c07c5113913a229421984490661446e88d9112a2a322941758430a29f162424785c8a29b0f1c1e18dc91b663a528a5c89b04d222fc13751498d161a3c4489147832a223a8a2c38d071e3e1c2f85143861a0c4474851418cd2223a89fc1bf111941ae2c7906aa27b046489dd10f1fca44e687080b701a144de446808f1edd44d624b87d70b913e3e1b58f8f113144ce088911701f144c606e80e31d2144be39487bd103544b644786870cd144ae44881f71a8e07ea894c14d02863a52893c5f50be23a2c7c251258fe6448e21988a4a1c3430c06788d321c144861f3840ea23f22340ca81bea23b1bc437c88aaa23708443468890a233158484d911785fa227288ac20d042a224c889c691111d444645386790bbe19b443d88251d2d443e057910d811a035a885c89304120892884c8930226088a883c043015a034a882c2e9061a0cd2881c0e920123a42880c147029622a287fc68b0d6d43f644790c103ba02d40a388a8a1f7187c32350f9911203d446c80f6a1ef221c23a891308dd433e8678839111d43d644781a703b943ce3f58e96a1e3099444d50ef85a2228a780cf01111943b60ad8e94a1d7153c44450e985fa03ca873c2c91d21439645180b7015e3a441e882c9082141b6836888ea1c70234870c09f1d21437e86f8427114d437e43588a50846224286ec3d10819436e45187d31f2a218a86cc3331139435e133889aa1ab0b4444e50d3a19e0f9c868c8631145433e7ca83ef1145433607e8888a197223c8608621034e2242864c8a30eca4272863c85b1145431684690711ee9430e06888b701a943060ed888ea17f103c45150bd8b0e222a85dc88f1a7a34dc0ed50b9911642de2c385f0a16b07e44484fbb9f762292859c89b04760992858cedb00da42be832889aa15b122c2e450ab914e2204414868f10f542a617e84309eb70f547ad88a2a14f226c13f90a584620992851c89b04ce240413550a1914e08241f38f6ca13f22242a689150a95427645187d110b5426e0798888a13302640458e90a12f161430e864ea12b397c72b83a5210e229a849c88f0c2a1a643345091849a2262847c8890a9a246c2a7508d90021ff474b508b87a60f54322508983b2223a843c807101a3a5a842c8a505de10848054fa78b3a3e9a841c8a507a610d2840c60d0d6941fe772809d0c9941f60c98605044541ee44384a320f31b0c2365077914a106c83ac437120610d2839c201045141c640187ff1d2d41be14083c29f5b062c7d6506d8c2a2242835c4d90c8941a680f83c8a0cf3f9444e506591161fc430685f0a0c704c409d901e9f53) (ReplayFast.packedGroup 6 0x481458b52b396ca2da2958cb6516d54abe5b28b66a55b2e345c852ab971a2e4a954cb8d171d480e9018ba0a54f480c5d152a5a4062e7a900d20118c147fe8ff8c88a3fb47f465751fba3f632fa8b2d165198d4a8e9028b18a543481458d529f96ca2db294ecb6516dd4a6e5b28b70a5332e345ca5297971a2e5a94acb8d17314a4e9018ba4a523480c5d3528fa402318a946d20118c94a2e8ff8c8aa51347fc6465287a3fa32c2942d1fb19814a0e8b28cc8a503481458e527fa4062ea28e9d1d319f93b6676c8a9aa383470467551c3a38633c276aced5156949f6306860f078549ee44888250d163a5c2ef867ea4f317942ed8e96a4ef04bc09b8e94a4eb0a0c19b52739b26361406a4f9587d23e544515271874e0ea474a526f88c2117c455526d80a60154371526ba26207e2934cf5b07a6216a933c88905e2038c07c52659dca13640678047110d498e2c3888aa4c322340538f6ea4bf163c4434e3d914e38f471f8878a4bb1044451525b85a6227292cc48f0936221c92bc095019d37fe2e58dff0b91495620688a2a4a71f4c928c6130b91493e446864b1bda19128acc8891db612948ac524d89261214455524ba1a2492641488a6a48f41ac44652459cf63a5a921c0a31d213bfe77f888ea48337d4749523f8a8e152c7289018a47b1f4c3ed83c2a47707fc10188a7111e20a443c52398b9217443e192379c0a3a5a91ac89d02320cb2919cfed11353f0e44e81131f8548c62c3888aa45f3e9c2e8522d9d163a5a915c8a72453106c44852278882229c9099192a44b223c31284e10ccd488e445858909423b4a910c10d012e033a90fd00f1aa63dba90ecedb1da5486e30a864ca43308c444d52178a1a144c749521588e2221a853cedb094212a48538886a427082c34e888ea42316342c3902ca41f0cc444e520d84b20974454520b9b2e368c07d52098832115a903c64d11193cde44480dd012203d2769c5f111153c9644585d70bed3b0e199889c9dbf22248aa80f91da3039c7484ee3911202dc05791a101f2039c28d8ee31d213a6e0ca81a1111e20a4770cfa70cd13b768a188a69d9b3b345094ed59daa3b6676c8edd1d963b9c7628d291d8e3b8474d8e9912ee25c47688a7514ce3ccc06389f09dbb3b747678ed114ea3b7c5094edd9da229dc79f8a751dba292a766cecd1d923ccc50a4ecd9d9a3a644bb8e9b1dc23b1c6948ec51dce3b244fb4e999d323b0c7918939126e3c944a488b512953b467688ed31e6a28945118f37147a239451f520591162c443058b0ea407480c448920511262e741018b9aa407480c4538b9d0d362e6a902cb9d22362e6a901cb9d222a2e6a900cc5d1d52317a8ffc89d23fe22246438301190947fe6439015190947f66558eaf195947ee65e91a7197545966618eb31989474e8e98891114a33ec7bc8cf8a3a733ec86f8cf8a383470445251c399da33bc8e190cfa19e229a8e1d1c323a6228a8f2c195037947463eb914ea3ef3a5480f835d0789457e80f8f74a2d33d6c2184d79911203dc07988d5065a0cc46c08d79230b367c74851639f2a20a47b651d9a3b2222444585df1122458c1958325050e2264141828b1d123a3c8c280e301ba3f928f5c13f026a47163029134a0cf2f4c3628bd4a3e32f945f386db0da222aa8ecc2871132476445187d71d1e3a24141828b1136222c254915d050e22648b1832523b2222c45285df1122228c3b2885b10ba3d6c8f88e211d4a419c2108434a3e7004c00688a8a2c7458c44551db816602d445451639d1e3a241458283050e22648b191db110e47cc44d88a51eb647148ec85df095222448ae82ff0ef60ccc8f5888d07be223445187d710b643447db8ea5013a450c4538829111e065478a813f0be241f683e9168a3d7458c141889b0952177c8f58890a3f3161c2e4516391160a0c44d8889022a458c44688a505fa47842ef91eb1121458e444811523e64764451828711320a0c1458e891d163a3c7469163114a47e4180918507be0ccc6cf91431d220c4c6c68d8b22b6457c445888f0bbe22440ca8211218147ce8ec88a3050e2264141889b05163a247458e8f1d1a47cc44691f722c64744444811506020ccc8c28d9f23ca221c05280f311163b6c2ef871511221b148b286bf235a223c8a18e910626457a8b2c88d014a06540de51698c0a224a8f2c8991d123a3c8f2888aa3a347cc44691630506226c3be91d0a2c70a0c44d828b1d123a3c8ae9163114a3b6c443888b09523e24444811522d147468fb91f3111a4764451828711320a0c44d828b1d123a2c7478e8d238a22948ed91d1202a0ccc44386c5208210d421883b91116177c448841b237e223c0ca91ad1d220c4c6c68d8b22b6084486051f7a3e622348ec88a30506226c75291f723f2471445290151c420ccc7458e8d086a222c2ef889123e2106c8b28789114d47e64448115060247e444885df111547e66b98d711ade45ea8fbc28311360a2c7448e8f22ba458c4528edb110e024c44584a91f12222408a80f2a3e747cc44885df111547d60239138a3e747cc74488a5050e2264141828b1d1e222408a82fd1116177c8f28891110e025484d8edb23d547ce141889b111612a48f551f19f2a20c4413888f114e106c1079055075a3dd28f7c88f1b1a362c0ea51ed9126047411351eb91163a348ec88a31d12))) (q (q (ReplayFast.packedGroup 6 0x4a9a9c6cb2f168d45965978b489dd72b947754ed59daa2b3279fced515953cd679a8f3e9d9f3b3c8b25191a322283a763cec7141d470676391c09e47340c6834f2792923c9a794c94b1e4d3b064a48ec09e5f252c76051fda3fa333a947d28f1e5d3cae9478c9a9a534a3c64a5201a402324a797d201192d3b1e76389f69d973b1c76551919d8e46428e9ccf723a5470e67091c29d8b337c8e15287994a4a1a946cc5525193cc6629928c9ddb30ec7764ee798723bb27abcc371ead3d2661a8f569eab30cc7aa52b798623d527a9cc2f1ea54ad66168f52a5474a8c5f54f2d9e5a2f6a951cf2d17ad3ad65e18eb4a5432f0475a4ebf977e3afa940cbbd1d7d3af65dd8ebca5532ee475e4ebb976e3aea75ccbb51d75480e9018eb89d6f2ec475c4f2d9e5a3ada901cf2d17654a565c59294a54f2e2494a5297970e4a5a949cb85252d4a665c19298a5232e0494c52ab96fe4aaa956cb7d255549fe93f92aca54b2de49564f2d9e5a4a9293fcf2d16f54a6e5b1929aa0972d8494d529d96be4a72828cb5d25394a7e5ad929ea09f2d6494f52b196ae4ac2959cb5525613f5e7eb92b2a55f2d449594f2d9e5a4aba7ebcb531e5b3cb459a503996723cb67968b22a06f3cb45934eeb95fa3baa7a8cafb1ea147fe57c8f509e9f2bdc7a7528b95ea3d3a7a6caf31e993d2e5788f4ca5134a247a5520595da3d2a796cf2d24094a265778f2d9e5a2b4a824cad71e5b3cb455c504d957a3cb67968aa2a3f72a9c796cf2d15213d0e7968a949e8f29cc7a34f4594e23d12942d2851e853d065368f429e5b3cb47a052859e5a29ba79fca4d1e7d45965258f3e9e7b292479e4f3b948e3cf2941d2831e753ce65218f3a9e5b3cb479c5283948a3cb67968a269d9b3cb45154ecb9d963b32799cf331d993cb67968a0ca3832844796cf2d13e9464679689f89d333a648c84f599a123d62793c9371e4d3b0649c8f26a387470c76091c0a50f4a1c94151fda3fa4592943d287250947f68fe91faa50f4a1c82651fda3fa4122943cca9250d47f665391fca51b4a34944528fa51e4a2a900d20123fd4a369469036a51f4a3c81c5201a4023f5a946d28d18f14a3e9478c76a403480463a528da51a413a947d28f20a14806900904aa51b316c946528f98b24a3a900cc5724013ade5d78eb6a52b4a5493f5297a52e4a4294cd29925254aae95592a6a55b4ab490152a5a54a2ddc95452af969e4aba775ceeb25013d467a892a09e9f3d3c9514f4d9e9a4ad27a5cf4b256d48169028aeb1e913d065358f409e73290479c4ec79d8e3b9a796cf2d1e613b1e7638ec49e5b3cb47974ec79d8e34a2796cf2d135e3cac4ba8f289e4f3c9c791894ca717125c24d93899dca033a9c3cf5b114946c618991b0a39f473c445517d856e45f2821c385208545868b08892a223175c8885045a08a22326bccd79113944662b49118a26744cc4445127a24e222a8bad175113941662e19058a083410444e4f5f9ebe228a7d9cfb311394e167e2889ca5c70e3497152d7892e4b5a9c1c4a923c146b675491aca2b312a48ac51dd858647729c0c587111549962689264a6ff4794446523b840248ea92cc49724b1467e8cf889ca15342a445250ffa1fe224a835d06b111942e60c990b8a20b441444e537da31a227282fd05f111940be754902e9f833f044464fb99f7222729bdc40d1145482e9058888a6f306f444653778d72224a9bad0731125415e82b8f0aa07f40fc44e53739d4a02229b8c1fd11214dbe0fb8890a6db3a9c096536b83e622429b4c1d5111d4d9e22988a6a6cb1a1444853638d6e224a9b0c5f711154d7e2f9888aa6bb17d4445535b8d76224a9acc67d11214d5e33f8890a6ab09ac44d5353849e22629a8c40d11454d3e43a88a6a69b21cc453534b8a9a22229a4c663111d4d1e42e88a2a68b1a0c44853438cd6223a9a0c669111d4cfe332888ea67b192c446533b8c92223299cc54911113c5e7ca8f169d473a8c39353378e2e226a99acead0ef13ba60588ee8a6673ac43dd53319d561d5a997c6e711313a7e74f8108a65b1154453532b83ea2242994c45b114d4c9e38a889aa64b1bb444c53239d5e1ea2990c46f110d4c7e0dd888ca63b06e44464f219f2a3c8298dc22511254c661158892a62f104c4514fc79f8e228a98ac85f11454c4e1118892a62308a4449530f866a2272986c43711494c2e2fc888aa613152c44453078a8e2222982c475110d4c0e23988869b03360444e53018c8a223297fc0f911114bf6134889aa5f70cb444e52f99d520a8297bc26d11354bd607a8888a5e700cc44352f1805e221a74ece9d09654bbe3758898a5db1b9444c52eb8dd22262974c6e311314b1674592c4a5cf066c313888ea5cb22447028e070d054b8e17c843aa1f3222418390f8a5c30a0c1e152df8162023c06a52dd8e1e226a96dc09d1ef3012406750dfa1be3de444852d98f9e1f1474b52d79f6a123c8878886a5ab02bc05b8e90a5a73aa43a352d191320b54967c28100923bca966d1d5032a191a965cd951b36452a964c8a3258f0f9c92e52c59cf648da867cfa70b9d3e567ca90cea483151c8758e2f1c9e4902961c88d09a23c0a750cea103054b0644e82f9257f0a0c19652bd8bbe1fb42fd52bb8c2a432a95cc3cb2002469c8564e999d3225da902d20516254ade9028b14a56b) (ReplayFast.packedGroup 6 0x158444e888905fa425c44692b9050e2264141889b27fe426c76d8fc5091a0a2c36192e90f961f0497f940327ae3d6c7e78f95261640447f688911c1a107c20d81e703d64c0c453882927e94f5e9bc81eb2022224295cd4030ad222742b0888905fa3f1484b888d25724bec9078d811af2110c6ce8edb114e2204a02889927ae3fec1ef926922f61f2ca03d011112150161b8917d078622440c593e2a807500c302888aa807122c44e9097111a158444482fd0ad244d42e488990f861f349f393c91b3a3b6c9f8901111215006414888ea7ff1b0c2468ee5014a4664252888a9ef748ac7874fd9814e3f6284bd0970c0a222a7bbc89911461f049a38e7d25d9478640e87cb27d31b0499153d7a7ae228a84bc88b212e4fa444e856111120bf42b4838d071e226c8f08ed2a4f70d641b18e94a12f1584444889d05fa4fa484b8ffb09f6422a9fbcc8f279a32428aaccd5210e334a966d2d91f194fe674b861d0bae4d1284bd0970c0a222a84bc89d0ac2222417e88a31ffa4fa484b93f91146425c442889d0ac2222417e8ffd22f2226444592cd11224fa42b493ed113609fc97d8d7924b646d476d8e750f8e404284bc88b113a158444482fd11463ff4966889127d215a47e29097110e46948aa8899226a4fdc84d8edb00da4c2c769889b0bae17847f68eb11cea1f043598881262a4f844538f951cfa20bc93d930109ee4bb4382932ea4f7223c44e82fd1ff60f740d981af1d2a44a4844936d1e0a35240078213222609f47df5155a12e221c8d28da30ac215a444e888905fa4fa44518ffd259a22447e2888b21be4f9c9e482871db601b497d8d812616226c1608e910bae3fb406f8d3f238e39d435388812036229c224843f219539d68638e751f9d425e2b4889d0ac2222417e88a31f8a222c7fe92cd11224fa486f84d5212e4c0432792e70c2a223c8aa889923a2123493d86b311024f844538ffb1eee06d41ee909b22523b6c98585e11ef6226c3618fed23323ac4011936d1d293dee44e82831ef6110c95c53fda3321b0c44d527b914622742b0888905fa3ff426a9301212e15a47e290c71f9e39d43e58e970bbe4c2c76d9119036a3fea8aac8a3113a4f9c1438d9d25724bec6c084430582229c74888811f8e45547e787cd24f54fee22188a6a7df3a5c84693eea59b4b34302888aa7f3221c85893f8a2f3228c3b1909ca59b222c44e856111120bf44518ffd0836229c7fc8421083e4fa42b48fc5218e3f3c73a8f951052223c7ce92cd110e46940f781eb03e245e49fa93f9a2324fde77280a526014fd64478edb00da4c2c44d8fed1ff6382c99e83dd22523c128b8d171113945e644e913522f24fce1438898a59b223c44e888905fa1354980864f259a4fc444c91d121ea44a409b83dd012e070a9f8c89d050e45f497d53ef904a463a9f6c4a520c94f363c493cca7d733544028cd2a7d3161c445513385823a429ded3bd11454f6e44e82fd0836229c84693db22cf22748b39132a7cf227486c88f9241d44ce14392faa34b22742b0888905fa15a48d29132a7cb10f422290c0a7c71a2c9ef53e1882e4eec45393df91023c3a9eec3851b920f2a9dec7d10ec64ef489753db91321f44394881aa75f22643b188990d861f4424693aea7b3351c69f9368a36f01a48db8e9502a205247df53d7904a1f049a353d58fda177c7ee53d38f824f464179314a79f177c74b53b39122437c91593b2a79b1e0c74953cb9b920f22695cd2b001e22a29e3d3c711394f2644e888905fa0a1c6bc53c1982a1bdc609539397ee2fcc9c993c0a78f450c86c53c5904a43429e1c28706e20f0a9e0cc0b180e308460e8f49277f4adc6288c4f272e34a46519286a4571a1c347922aa77b39e49a353bb882e107c9dcc8a70d1622429dbc3c70886483a9dac6930d1248aa9d9c61526894ec644e918d850e46326decdbd1d2938be96e93271c5e393474953af8e524ba29d6c41b114d3b1e1f6925ca50b22748a18f7121b13d0e6008c1aa513300460b4eb797b22fa275dcbd917dd49fe93f8ebaa54b4a9475b52b1966e4ac2957cb37255d48169028b24a09b413456a503795762b5281cd04d15b5480e55d8ada9e5b2a4c5524f4195262aaa941d2831e813ce679c8f40a5474a8c796920324ff49fc7ebcfd7207240dc9449049a09241368fd904ca3c312a48f05003a00622328fdd1fb1e864a0c94251338ac244ca941cecd25053a6674c8ec69e673a647994ecb9d323b2a9ccce9927314a8e74c92a29e5b3a6479652039d32480a93fce9924fd3f5e74c8fd6a0733a6481c50379d3240da944ce992511412674c9048a09b3a6482651fb9d3247ea7a1ce991e854a1674c9284a5073a6494151919d3246428e0ce9923813b3674c8ecca7571e2c3b553a98f16148a9d3c78b08d14e964098700a747204c2f453a1902616c29cfc8130ff54e764098466a73721b43154ecf87fa0fea765cecb1d9d4e667658a2c9e673ccc9cc5191a32228a28e0d1c114513b1e7638a28a7333b1c5174ecd9d8e3b328e9d1d31a01470e66d91c29d8b336c7624f2b99b23b12943d28719a14a369468f2a9e633cc47955397a51a32629cacf3119313bb66138eec9dcf309c7735393984a3b9a9c8cbfb181d4e3e5fc8c0ea52b2fec6084eb59d6a2f8a950d2a117c54a6e94d9294a54f4a6c953504ba096)) (q (ReplayFast.packedGroup 6 0x2242a18c88922624bfaa17c68b229222441088f04a85b407c77790aaa857062c11654299dfe43046908d491151509e4518ed320221f34a12ce69218d508e11792f89ebb3d7444c4d839112128426793069fe33fc46c19090a843226425084a9110e226c0268ef4a83f229c88a9366a83b4454453541b95a249e4567541991320a04848541788520f22a0acd371b263a42a09c371113150461108f62a81f222490b908ea81b033481653e1963e475459053bd850e36ca9edcc1518264c9c37988aaa8132a840a78a9ea3df02fc05e8e90a3633f6c876517d9d4e421a8bdcdbb1d294de61439378a75f1f5c9f9923ca35f032486053cfa6c23c949e751a5914620743e690c6a80b228c3e193471cfe173a84bca2501ca288a993cc150dfa304a852d0a51135502ea0593271116425c44694050ac222242c48887014a403aa05c88b0b1a4c9e4459097111a50141e99326a80b501484b888d113a158444482fd0ad2228c442940b111618348d28139235e3d6c1ee83df22f222649f393af114e45ec3fe917d110e029484d8edb00da226c3f8935d1c023f147af517b914e223444482fd21be42ac447917b2362456a8bdc88f1b3a4eec3459149225222448bd8f9d23dd4ebe446888905fa450c8b692ff1a8e3c528d7d097111a502c8d28139280a222c4518885113a158444482fd0ad2437c8d7902d014a029c44385830b324ebc453908d2156223c88f8891227e1a2c973918f268a20949e753af914622748a193e7275e50228d2d40511161834a0588a3110a425c446889d0ac2222417e85690fa616242c5857d0b1a221c8d280a521363b6c036889b0fe24f6c4488e711efa4ef444c93e11eb649a486885011cfe172a9f0d1af22653f6645388a3110a20a4855881521a150267fa889aa63b22342c4858d110e029498e54079c0638049a2517d8b0616648464e439bde390aa05d4051146221484b888d113a158444482fd0ad2222c306940b11364c9c7ad917911324f9c13f8d9d25f635e492d91b522fa3b6c73a87c7280d4c9e84b888d280a15a444e856111120bf4a05889b0c1a49847698edb050635e2930c3931ff5502e8ac9064a60b44a482d5215910e485448b9304a80720a48f354058ac22224a0288a3212e22341e99403111616242c68887014a40b28d7c88d235e2222a02c89d0ac2222417e9405212e22341e9940b1ff54de6145828326f2226aa02d40b28094f8e44892e726894ede8b5883123cd502e2b08889212e22344458429280616242c68887014a40b2a02d40528061704a0554058ac215a484b888d28165014a018139113a222417e8fc50ace157486f93b705160a0c44d888b22b24f8c7ad83dd24c23f1c9349379262a229c3538ff9110e105c05293271d6220bca048e94a64f226c4488e7111164c9c9ae93451cd6380c74b53279136226470085ed0bba175474b86c125d24c9499384871c37386c4554e7191161fb42ef935ca57338042ef8efca4c315a42b09097111a502ca0287d711314f8e44e856111120bf47fd53b7a816227484b888d0ac2222417e856925f6483c6c090011b3a110c4538881276e062c78793e3229222448bd8d7724c1501644e888905fa4f9c14383711b3a0f0c0c79404a817502c302888aa81715a444e856111120bf47e29403212e2234a058899092e1f5c2e58dff25720a2c14192e925da226c7388e811d2e222c8ac87ed1ff64d7493485df1ff2224295cc89d0ac2222417e9097111a15a47e2940b11321f5c24b85cb2806437c9078d811b3a222c8e88887014a3fec7ad83df24d24c548bd8edf0d4e39fc44893570bbe3df2a05d403113a425c446856111120bf42b4913301224bfc6a3888b0b1a3c52a01d097111a22742b0888905fa15a4a01838d071e222c44d91590c0a3b4aa01c89d0ac2222417e9097111a500c45183d31ff5500e44e9097111a158444482fd0ad23f14a0183d327622264a05838d071e222c44d9159238a0db495c93d705163f64448906126be175c77e93e126f3226424686c325d13f6644e888905fa22341e992b908423dc486c8fd925fe07ac9bc540b913a158444482fd2806425c44683d31ff54f8644380a523d640b29fdd1591da54f5e44e92fb241e36747b854038ad222742b0888905fa425c4469403110e0294445909b1db64f5c1c786051da54f5e2b088892806221c2b4889d05fa425c44680a5213601b444d8edb111646947e293d70c0a4fea77ec7c11df94fee44681351112227417e80a5213601b444d8edb1116368c76987f51ff63d6c1ee940511324fec3598ff927c222448088eb10f823a5498a882f2813223c9fac1971e294fee7fd87d724d1501644e93e7050e4bec800940527f54f5e4458569113a158444482fd1f8a181489a8ed311321fd48b88ffb11223d6c80893ff8f86173c73f9314a807500c1c6838f1116226c25286051da53bf63e58e96a26722749f382871b3a4bec6c09132a5732234444809125fe351c9bc54038ad222742b0888905fa3f1484b940325721ab40c793b705160a0c143889b11321b0c24687d725d14ede44e8fc5111a40041e18db3276e37248d3836724ee3a5445392691dfa223c0cb913ea57315a444e856111120bf47e29097111a4ae41458283050e226c44c86c327fe1234974909b0f821f2c76d93d71ff2404444853d78ad2) (q (ReplayFast.packedGroup 6 0xf241e9888b045a484c04b8ffb261a0c1c178830521be11146e4889b114e1fd43f68ef9111e46fc406917d026e529681681c303c24fe277cd213012e07fc77c94a51d224fe40cc8eb124ee070aa25c88b045a2294a90944b0fe2226c1839261224a3d6c1ef9401213a2264a27889ca803228c04b905d01aa466c86c8899089236743e888a725aa5004868544b914a0e3ca2590a91139512e452838f2896437c89182fd1139512ea9088a5071e025c445952d1eb639d47e788a324d20f74a12822d2426512c70788a71faa080444788912a524b92707d1a70792484c414917d111e465c4488fcb268a066c78a93f90fda226c8379456a89722941c79521012e222ca9688a324d2469c1e48f5b1cea0f74a12822d24264c4c09c812f026a407ca168eef2896223c8cb915b112244447e58e51268a383c44d92e11139383e6fa8e93110e1fb448e86cb1d2e4b4c70792fd26062274771805501ad54b6451822d012e417406a919b113a226417e90a91262448ca8d90d91eb60f7c86888a71b3a4b54a00552b9d4e407aa94d2e70c2a3c52a93d2e5112154964519273057e42fa972cfcb26893e7e82e80ce9ed343444988fcea7eb04bc9fa5523a4ee36ec7825521a626025ca9088a31116181445283d32a463da4a8fc7f12a3d548e90888a5114608b4909838f261a3fec86f830705e20c1444d87f50fda528c8d383c924aa4c5c22282d52a46229c44c9087298216747cf92e4a947173c2e48fa71f6a528c4475523a1be489aa90c8a52a3a222aa8cc589110d54761c7951d275e2272a8ec38f20fa025ca8e8e6b0fea172444d8fb5060e033c7fd905d24d15476116838f20fa025ca8e888f2a3249a490885cf1f4e1fb4a8fcffb2a230c1c44d5519871e41f482e943d1f4e1fb4a8c889b060e546aa8ec38f20fa025ca8e905d24d248442e48fb501ae54447fd551d81aa033c0e28fb52a2e1722a8dd12308924362a8cce831d0a46faa8bd38129763c52909d115242550967319424aa2b3e9c3119340aa27123c974551185e20c1496a550f87be3a42a86d05d21b203546ce92d4aa174ebc44e55098266541e0cb931eaa0b222c9af892126b9540e4519501905e4d1a888c8a711224d5c80d8fcb101a4442a7fc4a10b263b4aa7ec19d29f704cc78a54c1a982173a6f4d3071bd24c22a7cc8890942136498354f79dca034aa7ac88f0d2e18547d454f387c642faa68ccd522fa334a9cbcbf7181630847a48ee718a24e5c9c9928717ba328c75c8d29255a313c95992b7167630745948c071e962fc456c8be717ca1b64a0d50d7a1ae53440568e90a9e3161ca6154efa34e1f5c92a54ed98963e5c6244e0d9c1a4c0aa75cfb901a14b4644c836b25a145f68be8eeea9d32f9c47b8be4a9cf2f4c11f8bd4a9cb023c78a8d4301a9538e90b9338a8673ed42479433019d53861049310a9bf07fc98854dd8afe4732774d399144a288c28b8ee8a9b7289428a8a22a8774ab456c943b25655366550948f153d50eea1d8b3aa9af27c405c89f29dd3282c7998ee913e1520660a88ff182550e64478829269250e4a404ee994163ccc9cc89f31446402477454d5911a04d481654d397a61b245ea4feba6a623d47f554d1982a304c131825b1151533ea67915aa7f34fe444854cf9cf23f32a66c3ed2181532e3df87c91d2d53265508ef7153d531e5f3824517c9531644981932625530e8678fa7298324642e854bfa55a313c75c92b717ba307ca5ecbed18053ba62728ee8a977163444554b98a8a426aa5bcf7324f152d684d88e501fd52cea2283caa963487484d54979676525aa57ce91295b067c7b754ab85aa2262a54c48f1f6a226416a80cea94f071406b54a5812e3be496a8e9101aa102ca49525f9f6a012492f85c8a9474b5406b54a1982a0984609549fa8ee222aa4ed2d501a9526e4149340a93327c427289f29af735ec8985497a5664ab2a4ac88f25aa43041fa8e90a90f145ca435493833244daa48c82921a1523e77b8eb32361523696a888ea77f3aec6048c231e923adc6028c1f277d522e449818b263152262c98886a90f440c2878eab1d2552167589276a90704e409a946d1da552062758e92a8ff20bc868506f86e241baa3ec6c725a551ee7f480cea8f3019c03588a8a8ef1624a199210a8eb49e444892f7832a46ea6e2cdc525ed51ce76d8ed2a8e302ec748546ba8d64c22a37c8891dca0274983946d8942221aa35c5ef26b151a63e19346a8cf3f2c3119344a8cb41741669457268d518e9629340a8c33bdc783545f914643442e7882f1ef95176449810d1df5516e141889aa8b33e9c4179340a8af1f5c44c5213a426229a8ebc4eb23ae3a4286bcc1504be304a97ec4cb09b63a4a906c89b241a4bf447a90d69f03362c860543da87a172c4438fb51f0151567f392349c8739447215453991e324418783131d21514636192dca89f0b348cd52fd91364bf4878822f241951360cd81952035483605a80b3241a4b52938ccd524e2334aa25c8a71146209c71e8fcea8930354a2190c91131511e04a925f260151161ce83971d29510e06a88c501ad51060ff8890a87f145c2878e92a87b173c48885caa8773d2c5945439a69237c49a0543797a608cc5ea54358fae4fcaa19c09d110d46a62d091a89eef4d1c73e88991eee24bc99750f58c1e222a783cf0721ea) (ReplayFast.packedGroup 6 0x3f3c73a83dd1f2a501c11693110322064c0c4940b0fae025c44c94b90d7a48ac44794b311360a041e5951f2a3250a271cce391c6a4662a03d51d1146542c452830b2aa645a49728fcf2246437c73a8d1d234e222c83e87d71132501c4538829111e025c0ff889120fa0c2ca5c91330332545ca135407a426554c100844507960a04a03889aaa3b347473191a72aa6222ca858097114a0c2c8b48ffb22460f4c1ee83df21be228ca8e818b285654b41e492131f9e39d46e484451f2a229c4148e0f22fa223c0d59197225244448448533016e3b7aa8ed50b012e229418594b92aa6347473191231ff60f741e988a307be222ca8e907d0fae1f0c0c881891132510c725953aa9733b6ca5c553ba0fa554ca9d8e890fda4c2c44d85890502547c443553ba0fa025c7be930b2a76404491c92791f6a45cca3d4e4b91461f5c44c87c321be0c2c73191a72aa6484c725889b050251b41e5920d088a223c453917d2329392e90987c30e161fb4a038fa11efa3ffc0ff81e724764c2c45392ff1c9638143be9438aa3b2294aa9950b06163fec1e988a32a3a222aaa1c2d5217d3476aa9950b1a3a557c6a6553d891654f26a6d55311462294185916925ca431a68ed5532a1634746a688a4aa7b16242e45261913a0b449304d1d812e554c445950b114622941858ffb1a3a062c0c9953d2a86552444d87f50fda3a5a68ed5532a16229418591691146222c68e951ca80f224438587f50fda4044a038e969a3b54b4863555f914a3536185912587a63feaa00c3d311460f7ca009268a8ab123c8cc550baa165154a989125111e222c49187f10fd61fbc452889b2aa2205c7ad83d328be06146a683d311463d6c8bc955f24d135361e988a307be3d6c183809724d2434482e8829113a4bec86c80d5019e229c13c8d4d1a3a4f1ca3c8d3f01fd517e7d3945ea89723f498b554d83325532892d12528aa54c444587f1114a226caa883d31eb6228c8bc889928961f4c863544b8ece512aaafc7672abb512c44c5125a8aa54c404b888b12461fc43f587ef114a226caa8830707a63d6c1ef91251146556ca86909d1132513c44e555b87a6228c3e995432a7a3a5a8f7c9f123de27caaacc8a521be4c32aabc89b060e5556140951eaaa70e3c4525455a8aa22941c790a91139547ea8f889aa2af16248ab92109de32f4c11c8bd49ddf08dc811c13d20455156a2a88a307a62292771cdcb1d2936f60998dbca833226424c848b283208c4443526ba4d62242a2ad455114a0e3c86f912305fa2272a3ac88b202251d498555478cc25116a478f04a8534c2ca148e89288a3a9c7d054b38fae22648d3888b0fda24747d08f7d1d4e52cca14c88b20224c2c448927903fe06548dd93712622502c07086bd245650a2a2ad4552a164e1c0c9954711360e447718eef111e229418383d324d2402c7e791a70fae20a444c88a705020f2c222945d281648ac35e4eefa8aa551c44d8ee30722025ca8593871116064c0c48191114a0c1c1e983df24d2402c73a94250fae2264140946d241a3bbc2c488872a3f01b48524eefa70e3b8c1e98fcf1f2a39d4777945d2816404435e88912456547a777d3871dc60f4c73a81ff20222242aa3d455270e222c3fb87ed114a0f4c1ee92e5218e39d48d387d71f42226475394b32a8e223c77783cb050e2272aa3d50b1116062c3f68f7d28aa229448e87f5012e064c0c481912a8e4044985889124f248e40ca917323764dc428184ff0842039406d85511fd23bc2aa3d50b11161fb47be891d0fea064c0ff901111213bc677888a91a4a0bf444e4d25a136349497f54b384f652caa2ad4550722551caa8c8a5060e3feaaa3d54711460f4c452554fa97642f478a554d815e4302aa5c1771121551eaa394550722025ca85888b032606240c888a5060e0f7c80590df2a92469c73187c30fae3e8444c8e831d121fb4a21828128da0f2c906888f2a965174855922b08362244808934525ce545aaa5d213088a4652906c3071116483496a806d2a3254eaaa4d52f24d1551ea2a8391012e542c0c5819303123a9c452830707a60f741ef88a32016437caa191a70fae2264a21828107965114777888f25aa02d40598da328f203fa777ceef203e50b48ca92131df5551634386bca8db3b6c84d90a528d9550e9c38dff1f6a033c82e95418816431aa2ad50b1116062c0c9889b0fee1fd43f6945521522272a55c8a3234e1f14a559350aa7f033c06b8d871a863a42a2ac8a507a6228ca2a8fa11d2e54f61e988a31eb649a4868905d1cfe50f2a2ac8a507a6228c04b94551f6a033c82e889d24d20b34a2b515fa2be229aa9dc42120222242a2ac8a507a6228c44e82fd1bfe1f5ca1a9454aa7340dc9025537814a40b2a9ac23125e154ce77b85ce9bd74c0c6f59198aa630e3c452544b913a09fc17d92faaa1722941c7950b237e2272a85c8a3114a0e3ca85944b11462294972838f24d242a444e552f913a496c9304ee38ece498444e52e5a22e4e12930c2fb257d46fe45283d3215152961b59227850e0f0a77cc3c711f60f229f7d3ef114d5486512851b1445547e0ca90c0a89722941c7888b28960f4ca8f88a528960f4c445822d24260e3ca90809706da0f2477c93171b7611344538ffb261a0c1c86f8dc9244e226c93b8e83101a1fd4a524ef9914a0e3ca25952106da))))) (q (q (q (ReplayFast.packedGroup 6 0x55e48604d87819e361c06b5633911e0654af45305a60a223a6f3ce491bce4d0aa44c88d1dca0254a449300aaf33e542038fce9b4f369c1b39578ac630e541c39000a9db2ff4a748eb6ac4f307c7ab962729d958be13e88a8ab4f569c44e91a125f6483c1868f70ac5b4cbc49792ecac573e9cae954edab6a53b4627928ca937526c4474ed181be3b42a16d42d111d58a67ab928d189e589e95b8f5529023062b12d405279d588e1cd839524ed58861f38414ac3f04d409f85ceac3b0a1c69155f382ee57cab0dc8270eb63f3ab0cd16b269158561899614ac2f381c74b5403a806223ab0ac30f279a3a947484f819b1a3e02840c8852101584e44485611b05584645182d126a1583e69f8e90ac1b2274143960b859a4beaaa1d543114558260c986af26253bfe45182d51dfd581e55f8ac1156e50247964e49a68239249a14dd7a5d2375c99253ef914e21fc9f75605913a0a2c97d56039112426c8668305226158067da80d0abff4d446c29316abfb064cad585d11c0e3e82afdc8a7110e57bc7948f2f228600747e85009a7323ccc80491eeabf30f6416182f3047646b2afbca251446536c8818890abeb3a541ac83e3262d57cea0d95bf1ee554e695692ab16ea4abcae29538a01328948048a22abe347f466b55ef910e3ca400d8f2eabdb27c405889f2abd73d14ab954f386b253ca811c36307ae408aa33d467112157a696a90c0a143365c6ca90a0abcf3ed406755e5a5b2381ca605023847a408aaf1c36307ae4c5aaf0cb750cf62dcaaefc1531d29550e1b59542abbb17b42f585ceab8b2b442f08acea51b31449468d292b89548ea918be6abb7134c74955cd833e3c52ae7d5cf113a57347f295a4ab9f573c44e55d99cfe3df2aebc89d1f6a123c44c82cd2bab53ac06755d38b9624842e65467a8ce3a5aa91c6d917c954b630e92069b9b04bc09b8dcd2a5a548aae8c1191139572644783952b91573e174830d241d573644e8e911fca0bcc97d55cba42e2242ac5c89d11364b2cac55537911a04d4a9b55c9a03e44a40cb8f04a9c7222497e94e2a86f22342c984d92601539ea739437110d571e0498e90ab8b328c9435257808e495aae1c0472911456e446915b1d2d425684a93f8a9170824a4553e1963e2c849f086211121570630b933cab7f2b4456795bd8bc205ec448515b9f0a48b630e933ca99f533c916915aab7742f4ad555b98b42168c88e8fa6ab6f350c78255b599ba40cc79555b397ce1b5c5f255b1a7f24b1473f934cab5f223c30a93429c2f385c9a655ada3622a7aad5c19303161722ad4c1ff0459569e44e82b92b4b0c4469155a3a23a468aad0c8a305720f9485f559fa286348aaced47b2a09566e0cc91431fa1566621e930cab2f068c7485595ab220f1aac9cf8922b145be93c916eab23110c891558f871a226aa5dcee5297618fc816558d8d0e2242ac5c2e9241d562645187d70ec6431aac3cee509a23dbaac2d4d5110d560e44895818d0e1a2c44783e7114d55fe254888aaafb18fc78a557b911e065c78a8d511e0955e61e283c30716407a6f7d3071bde43aaabbd553078555d671093089aaf355ca964f47871a4b828a9d15311113bae8d38409218d4a8e0249138a77f44541049362aab73b9493284d1019e3ed42e44ee9913a0c3486c54d3a9a63ba2a00d4012ab64efa9c9d4012ab64e4a9cbd55b28024e5a947d55b251d35366a694d325453f5e6a694d31fad4126a698d4d209147ee6a694d323f53cfe79f8eea9d33534c74c4f33a9a63cca8c8d4d323214706a6991c09d9b534c7665039a9a6353481c4f419a9a3d02941d4d325053b2e7658f46a733534c9cc4f31aab63cc293fcd4d29a649fa946d55b25193cb66a68f2ca50f500494351fda80247f29cad55b272934a6aad8d28a403556c900504da9a6353482655739a9a2a5aab8cd4d15313b6676c8ab2aa6f54dc4465157a2ae161c446556f8b1e494a6f7cdef1c9e3a4aab6c88d0c2a417aab5c605111555a6452838527764c32ab3cee509b240b2ab2d115114e1a3c345888f1f3a22428bdcdc922f5558e7e588909dff0dac92a4ef79f4e3bdc77f556183264d82a3ccf5b21be3f7a7d1cfa3111d552644788291ed550e645293871ffa454417a8e90aa2722643619512a32b3ed402385caa127484c84993432036392490b520d8d361a2c98d546d9112485c9a55125a24a2292a3dc5dd0baa22aaa9dc06d060e426a725cedb094a5446a88909aa2233e544148f74a32f1bd437788aaa2fb106421d4e0fa5aa034aa96cdcd1b7d545e44683d3227d38d626c858f0c9d50a64489357124e4d62a8fc4a9111552ce1cd835d079152e611c86c51131501e60a86fb1825347698684171d295476449810d262554a6a94861511193cd67ca93149daf1afc9694ed5a56a3d4c944d48125114b9e0d092e711213cfe76c8f3f156e3b5454f88ed15413b2ea698ecb147e28f476b8f34a90330a4a408c2aaab731c492d8c72a8033334aa98cca9db33b646a6ca8d29762a3aa69c97329a6226424d8970a9a725cc02b89709dab2ac476a4f35a7323cd2a1bd43729a62262a98d50b1116557c452830b0fe2226c3f787eb124654c440b900b1a9a45a4aa880972802556aaafd50b2aa6557ca8e54c58c0a5312a8ed51d1a3a398c8d395531116542c45188a5061645a49728ffb2246) (ReplayFast.packedGroup 6 0x3a0e06780d7015e3f92ad8cfb5008e460c8cc4de589d6479a8f1c8a50ac2227444482fd28163f7ab37ce9125aa02eca015439808e49b68c1926ca7f73e24445567da19e223ab3ad6752cfa046c320920b113658249fd5675acfa59d4452811b262642e44458f89113959f6b3e883f109259d4452881f103a190431d93872aa655647fd9439113a59bc44d87ed111550e608d9439111e3ea47d392131f5a478aa1cc11b26225384909811b114e227417e8889287207fc9898891268a406cad58fad111637e490b8de51baa56c43c2947aacfb2274b3e888f02363a0caa988a5270e3fec7398889261a5564b3a881f103a18ecb37889b1c2a229c20d889127da3e9c8499310a7db1fb44454e15911e20a4a1c87ed111550e608d8fa924264c42b3ec11b1d06554c9c38ffb1ce622249868d972ab259f4b3a881f103a190431d94e126224c4c453921303fe064c448934520363a246ef8df92472379490b889d1d56209ca1c8e15090a3ed404793eca8470b1c0518303284559f6b3a811b2c0559ee4488fcb242e4d944959358acf3521c0ff93709c97128472556779f964d7ab01c18b26253bde29e909aa41722941c68ffca7f74fec4454e839d06226c452889d2cea046c320888b2b263b4c87a9312a937106ca934e83914a22741c6966eab9720c4ae553ed819e035c1628fe525aa3a2ab3ad387114a59cc35486af0236190431d888b2cea3b4c76d93ed1d06437ca4d888728ae033c06b8d87241612a4293889d1136406c162907708424b544538e911d1702c4a01520b9112426c866920b060a583aa4dd49b11154fb604b907f111253fc4434e838d5e190445296751da6222c08d8e83110e526ea7f8e4a9d071abc3209387114a59ccb3a8ed31db6222c08d930d1fbe240c44d84a91112433418282f128ae487606b8d872c1d515e0249457238559ce452940b2ce559d6aa9888b2cea247444d966f113959d6b3a88872aa6222c3578641270e4c2caac809d2aa61aa435988a50236207c40e86430c8218ec9c3921d261a3ff420d88912036175c74188891ce759aca854e839b2e502c74486a90d5e1acc08d889d05f20bd4741889aa43b3a2404e95530d521abc35988a5103a190431d9387114e4874412918f258a39cc9868ffd2682470ca058d97227a227290ec6a9103a18ec9c38e9727f2381490e813503860654a4d5675aaa6222c35486af0d66229408d881f103a190c320863b270e59d444d93ed0fda1294aaf930b1ffa22249869559202a158444e933905ea3a2c72f85d70bb64fe420d9487114e3bdc74d93709def48ec0ff8e4328053a2e4528ffd05ea4e1c9868d972ab2207c40e86430c8218ec74b8e83011e50e475592171122106c45394cf104a390c8c791e7258a39cc7d695a89d073a5c741841b1122485c755882d1d223a2c72080b125be035c168957328093a2e8f3903d25aa50ac06b8fb524713a0e45394cf104a390c8c791e7258a39cc96a85cf2ae6035ab3ad553113a59be45282f91ff9487635486af0d66229408d8641243a437ca05841b0842107c04e966f231e59d47418e8b26c159d6320809d2cea59bc40e863b270e3a6c7d481c3026604f474a8ef7268e1f5c44c92db00923fa68878fe89def21441f58ef6a43b190408d86af270e59cc04e9675243a580ab3ad05d109e470c067521d911602744528641270e214498691c31b0e554c8a2921cace722942b0889d111259c617e8fdeac071abc359811b013a59bc9a387d711324b6c166889ca43b4874b01566f903a19049c388411052173c44781951f3a070c09e9546a387011c7da85c8a72f419c9cb51b591f246d28fed1fd23853b168fe8ec49db33b6456455719db22b1a765cecb2ae159b62cd8887027e165c446566b86162292b34c1111112159408d8892a8ab515444e55479f2a551a8dbc065236d400e2ce9002abaf122caeb557baaf62232725ce4b11115396a72888ca85f1a3ca175667a79e222a920d24111114bf635f92fcaccb486c4465573808e55cab25d64b11115926b248888a913025ca444f919f222232af1d5e3114541ce8398892ac37586c4515081a102224a9fad3f5111954eea9d8888a9571f0ca555419892e5062a84d509111953f6a7e888ca867125ca19546f812e51ba92fc05324bd52a624594a8a9ff53fc44556638942222a98ec58726394f569ea888aa7db4fb444550238716408a775d3871dd5522ea458892a8e743d4a39565d910e133cb2e52d389be207c9695661a3aa46eaa2ac2eb2246367486c52fd9c4a388c44384a325fa5152b2fc8910402106c8dd565d8916596e44384a323313bde77b85cea9db300c60294ed17fd59666798cff23a5595e168925b1f8d595617582f525a952fe345963caae73ed4029907b11314b1e45182d1258d3d169cc8f3b1e8a55cc4478b4d29ae413c74c92911e724aa47a0960717be2b645f88f4b180e2ca46118b3b1e924acca5f928caca7221c26c848f20f5594699688f12651593e2128e94ac9b224c3098f62ac9713642519306a0cf539c833889aac9315842689306ac8f485ca0793090ef64062b22d4351139590e9c79392a4fb0f0c93e9642a1eb43d4b21c1931125590645187d7218d58fe8d387d12aed58f645391151ed958ee1658898ac7343d40c58f62ac6f2c7c9738b20ac6b223c96a819901aa)) (q (ReplayFast.packedGroup 6 0x583c443932b0c2a38d2a4ad5e92daa0f4c45181b5292a1584ab782cd11395256b7881af1112525430991b51e1d5256a4a91171f8546d6343956523755256b6a95e91eb60f4ca4a8561113a222417e88a30fa646d2a4ac8a3036a5254ab755e9abd2181444555e98d7a2274af496d524261a3c11696f10d0e06bc85a889107be06d49a59443059a583c7d8534b914e4d2c9f393fb27c94d2e1ef8311228644c4074888909a24d2c80a96eaa7cb405417e9648ac1f367c6c6960eabd33d8c302888aadab59a4ae88f630c0a222ab78d6f12cd25b5491595d126c55b56b6a889907a6228cb7896c3035e0f7c7ad888f2cd2228c3eb95d121a24d8c7ca93b92bd15b56b6a83d311465bc4b348f5b07ba06bc21496c328224f947ec941d0d7a223c9dd93b907be06d444596d9283244a48d885cf275e2272a0cc88f25aa405aa0ec60511153f6686f88a3245620a435e90d11fb2469c913889ca7cb5b54b7894112cd210a49f2844724563be435e860d11155b56b7894112cd2229c9f2922b0d7a18144455411acd243d4a0853e5911e10641e988a32de25b0c21481af07be3d6c9f28ef921b64b5486053e5911e10640d783df25aa4f92b61d6c32daa5072b78d6f1113210acb0656f187a6228c7ad96410ec6496cb7883d328325b44215842907be06d47ad80d52496223ca2a92d4a497228c9258eeb235e0f2422288a6a497228c498951b24955bc6215842907a60f7c0da8f5b2de2226486491792892515496a909d111d5bc61e988a3283206d4b78956f2816184cab286bcade30f4c7ad9495914641743e990c6aadf033c96d80531f6a55bc443509da1be228c864909d0fa243648688d8d10523a444538ea51a7e106c7db92ff1122144c8e35419a83210ac1e981af07be06d47ad88a3292a5bc473a91af234a229c20d889127663f2c44556f1a1be228cb78841b1122471c82e960d2cde226476f96f38ebe1d6490b56f19146229c41490d112625bbeb068898a92b223ca4a88a72c6a4b546ce889d1d86483cb229656ac6b0354860905d2af152564478419292a4b54b5b9634a83310ac1e988a3035e0f7c7ad940b2dd248ac9dc938528315bb613f92faadd70f4c45190f5270a42f4b7156e98d7a4d8c87a822cadcf3f9474580d4a8333f3c7ca96e4acdf227418890d89d174b54745966ea35f228c41488811f9d371e1089115111e1a7445356e5911e4b5486056e3835e0f747ad8fcf1f2a1af4b71868f0d0e48ac44891bb22be05dc445930b26c2554c8918f8911395b8e8d28f5b1f9e0f740d786bd2dc6228c86387d31ec63e54775888f1e0a222cb7285d10316050c8948dc7277646ec345915eadcb3d6c86381af1f9e3e5445186bd07be06d473a8eeb234a5b94860888f235e032c96a9419277251d444d84a922b20bc444456e59ec61f5c44c8fb52dca046444e56e5819e0b3444e56e3aa8e197c44756e18b0e515ab6fc047019d5b762e793152db739fc90a552ba34e3e84a9583caadaf1f5cb6b8898adb359b42c38f14adaf451485356d5843e59a444090ff2d86224434e8211111d570e17e82f91112226cb6595c32ae548ce72b8e5b11163e2417c9232ada74ca489183ad241d5b4610e90f52aca3c3ab67c8a508320bac7ef56cd843a43d47b1935b125a5072b65c4d9008e221ab64d6872d8f59a410f935aad8b1d643ae875b23362262b61d669043e4d8aaefc1592bbd5b0644e925b021e4beab5fd62d113158861689620ad7b349c45455a5821e5aec8d082bb2b494be616292f8ad77227490792fb058a450ab5cccf323a55ade82e80d4ad6b181478756b380a6034a767d01f22be362c9964f17889e353c78b82171d9e0862b58cd731ade3ed490e566b82260cda845d08b1149405680a966b11114bbe977891926495abe7109306a0cb222c2549064ad5b48ac8dd56aba4564c32b54d0152d4f3e2417e9306ad4b554c3f896a3ad2e226ab50cbff29d22ff2b4fd25f11315a766a390c0ad3722941c69550aceb59a4b3a90f5262618144455675acd259d44518641270e2274b459610ad2f5a5c4525699aaa65562b4bc2f91ff55a56452947912065562b49d6690d525a469099310ad1f229c41a878510124d32b46c60d11155a2e8d3836d06d6172444c82d128655a266cc91c327da35d40674d5991460ae476355b9ab72223a704c6cf110d48569858e051fd938567da96011c2a34dc06755c78152571ab43c88b2b263b4ab40c5c921ea184c9894e159f6a58040678d9324854fb68e1921caceb59d444e55b180a656c444c51e3905e3ea2b3ad3872cea478c452888b1fbe3e249f6930ca3c74e1cb3a889323c659a445286430c82385417e82f905ea0bac444889b2d025a1c915888f21263ed4a2b9573242a596c44385c90ba2382423587c31fd95a1eb3a88931136229486f938723c659a440f86430c8218ec9bb8849110220fc453841b1122406c90b8eab1d22023cb4385c91f6a3562b43d5731ab15a1674496839d1e468ab40d675112618144454d59a126035c6f2cde5111d3856b3a88a51ffa38546ac838d113612a4445567fa1be10849dc901aa75b437c4498fe3275a471a849ce830146023c96a8fe501a14ee620c842127713566b3a93ed1ff936e66dc8d591d294fb6aa98f7f11253856aa996691126222404b909b1db63dfa739d5531da5) (q (ReplayFast.packedGroup 6 0x6d40d796d90c0a0f4c7ad88a32d864c547ca96f1113a221444088a707be0f74ac695c90856106c20b8891282e5b24417957727663f2c14382831132226c8f0c7f523c155de44e83c70886483c470930ead93223c78291292362173aa0bc41b1122106430283d31eb64c547ca88a307be111488a9417078e0a0c44d96c9123a1fd480896dd105e059444792d5211157264519315114e448c80a82fd05f20bac7c492332c92226cb6e95c32b924454abb882f111e4b54741832701a555de98592792022597c995935b2cd24872ae4cf95114e3dd48af95c91d4e20bc7f6558d836a06bcb6c860507a6228cb78889d1102229c1ef9553071a10a421791451efe226c4448edb2b264bd4b34811326b64454b1e8f112c1e44c4ac690c0ad870f4c45196f1113a221444088a7035e06d41ee91a70f861f34a1a96c3275e3d1c1e295770852226c80f888b1d4e1814b6c8fa12ade599c93c88912376371cb6456c3911606d40d796d907a6228cb7888851102229c44e90f5286a0f74b618edb28e6598caa9952aad870f4c451889d2d8622243eb8899021e4f22b61d6c32c8b554c1c68f7f2aff55fc44d56c3ad86222a978c0d328860124b34964b110d5b0e1e988a32de2221444e943507ba2204453952b21ea06bc0da96d92dae598e76996d59d124c2ab6bcf892dad5bc61e988a3035e06cc0da83dd1eb65bc4b6a888f2cc6431c73a8fcf1f2a5b0cb2087cd11324bc4b22888b0c0a5b648a2923d2da23c14aa3947502c248647da85d0a5e322247ad83d31146598c86387cd0fa65b0c73a96d5111e06bc0da888b0c0a4bc4ab28f9d2ac6466a978c1b5035e222cb6c860511123d6c1e988a32cc6431c3e696c31f9e3e5473a96d5111e5bc41ef90c128ea3b6c84d82f125a9486676d8e4b0952221c90c92f0ad87222c1e988a32d8659a4b3181af036a1814b6c96e2acc72274b3183d311464174a4a96d5111e06bc1ef81b507ba3d6c30990db0fa63f1486880d5019e3ed469087d30c26223c782816324a6172c2c895469f8b59a408c8f62acc70f4c45196d5111e0f7cb31889d25aa03241758fc49aaf2244a4390b4acc70f4ca4a8f5b2daa06bcb3190db2181598e1e988a3292a3d6c8bc8899113a0a1c92d96c325f64b0497293e51136547c4445495a92a5b54b7883d3114606bc0da83dd1eb64174b31901721823e548688f691132355ca08963501b25adc02496eb222e221c80a94f91115355eb31889d0f9a1f0c8d38287078a55dc6ab888b23763ec4b6c93ceacc74174b6180d501b21d8c44c889d0092445c7e288871112598c9f25495adaa223c1e983df036a3d6ca4a8d21a5aa3ab445196c320ba460478988990eb23edc80c8d210c3e45c43274d2191223e74302888aa92b525445396d52de20f4c0d783df1eb634847ca8f691132223c87f92d51e272274175960ca1ff223c96a88a320ba59a487f90b52c1e3c4a690c1af2daa3c146909495114e223cb7883d311460f7c0da8f5b277e46ec85a8d612c1e34b46a4905d25aa366486c905d113a4c3c08b962ea77f223c9df966921ff43fc08c889ca77f4b5475680af1146417444e91811f660a1c44c87591f6e406430f864f22e3161c4455495adaa223cb7883d3114606bc1ef81b507ba52548b893bf03965acc82e92d5207e59a444e830d023252fc9b156b3a37642d46ab960f08b94efe44790c12d864efcb5bc5052d6d45c6a4a96d5111e0f4c45181b507ba3d6c7ca81d321a63da48d3889922e24174b5980d300923ed43e68887291e163c7d885d0a92b5b5444783d3114606bc1ef8f5b292a2264a0e88f1202e417496a903f111e228c86991a72822492c1e282871139492e82e844b1e27227414382eb261d45c692d889d050e45c4a089227078a10bc7895171a4b64e14691842f2833112c1e5541d911e3c1488a82091f623c3aa4ac88f11463da492d8f951e0a4224b61903f25a95b56b7883d3114606bc1ef81b51eb65b54a4a88991ed23e54414941d27f659043b1925b01a950761e98f5b292a2264a0e925b2c8150761e98f5b292a22647b4958928393da67b488a2a83b0f4c45188291f2a06d4b6a80d52de206bc1ef941d283245c47b6541987a6228ca0e88911052229c10093770c0a222aa0ec61507a6228c0da96d501aa033c1ef8f5b230250744438fb12dc2222aa0ec4d90c9e164c4454fd99caa4d929fdc8a70d0e4454b1e9171ac1e42d28c0c89d11120bf497f960f21b157a6aa99122a92b5254af496d507a606bc0da8f5b230222242b0889d059a4b0496d80cf236a226c4438fb522e2163c71a84d92cb6185c366956f1d2d46d645187c328fd4606b6a9116a5bf4b7ca3851719146222c30292790f9a497a8cdc88b0c0a5ad4b6c955f26c155be44586052db21fb49b05495abd25b54b7883d3114606bc1ef81b507ba3d6ca4a956f1112466c88c889d1db60a1c17e92e525fe45c46c091811dbe431c8d786150d0e4d9480d88a71d1a46947d0952b1d4e15fc821519b9146466c82e8e75235e229c451919b20ba3ec48d291b51e1e557c9c096672cbd466e96d80cf2336221c7da858f1f6246d4787925f0ba2557c44587c30f9a3e9c72585fb1f964b14746965f21553ec6302888aa697222414382fd066e583c97f5117913a0a1c16682fd25f555be2b09443113a0a1c1668d2325b6) (ReplayFast.packedGroup 6 0x4c4c87a90bd2172222c738930b228a1fd491c85d720b25b7497294a320ba5152a20d5c911260434abb551daaee5724449951d114e41cc089889caa3b55dcae483d32a3a43d49c0889311465b044458ed32616598c3fa951d031648e444e81131df6484c0ff94412cf95256705930aaaef0f4cabb95c9036a3d6ca4a863f09a2137c26684d9110e3cdc44e88871146224c08c9313233643d444c94570fae033c82e95cb2d824c2279bc8931146388444e8119233622643eb87591f8e4c54453883129c2223aa4ac3d311465254abb95c9112606d47ad908f1e6e246c3be877b113a046498990f51116161c32796872616598c7058df50fea48e47d08e931f6a5b743ad875d019d572e44988a31f8e4c5445394e126ea572a79bd5772d824c1aa4ad4952b92224c08c889ca91b2244924c1ff0402492444755cbab96223ab60c4a911155256ae49603112555deae488932cd2580cae483d3036a3d6cabb9495114d3e7eb348f9ea92b228cb34889326264c4485e90f52d26222c2548ed32616598c3fa923928825b747cfc5011f6a3e7aa20c7c320b24044a209548aaef228cb34889329c24dd44478891262643d485e888b09524af4769930b0fea48e42eb9059219d4cae448948726553b5e44493391dae485a719ce211dad35167da80472d96221c2c9907aa113223c80b88f121114f4e9e988a2a5bf227415d966eade3105c1c29122ab1b554c89155c9913a572492d958d05fa5bc40878ec2ade30f4c45196f11102229c442889d2b1a0f740da83df035e572496f8d451c66106c448841921be55dc17e925b10aa525444c87630ebe1d64b6092170646471ca4680d4a92b227417e8fc3292938ce44e82fd1c66448a6a2c3dd036a0f7c0d783d311465bc444088a7110a2274ae4958d25be55dc17e925b10aa3d6c8c08763270a351444c81130c9e0a1c9879143292a448c44595530c0a4d847bf935b1db619b479b8890a3032274087918101a935161ee81b507be06bc1e988a32de222044538885113a5724ac692df2aee0bf492d885503661d8c27e84d5270a22644438113050e4c3c8a194952246222caa986051efe172476d804d25ea351478554958852105c221843f292a3be296fc587111555de44e82fd24b6211c42a8881114e59a435386ad207e4b9496080cf01aa436444d918125aa450cabb80b10c6a479aac6c3d311465bc444088a72b92496c423885507be06d4444958d2cd21a9c2b086ad207e4b0406780d5113655dc96a863525be479aac6c3d311465bc4440889d2b9221540d783df036a5634a0796c311123b7c719c88b0c0a4512a07c88907a6228cb78889d24b62204453842b083610fca078891261e38cc14382831132226c3ac96470952222a76fc8a71f62222492d9123202a0be444d8edf2ab6547c9848d57222a546c4454d57911213446ab889925e24b546c9903b24823a42aadc4d121ea5b34aad95770442034c9ad92d51b26223c7488687248334fc85a4edf91125aa444556c38b0e222a6abc75f0eb2485c6ab540f913a496c215841b087e224498782870506226444d875f0eb2503aac6d58d0b0e222aac6cf5b07ba06d41ef81af07a6228cb788881114e2274ae4958d2d863b7c444925b10aa49049fd888b2a37496c302935b2ba2556c11696a92a354fee915963d22464fec18f80d4a48349044454fb188320bac891524191121d8c3ad84d11132193cb5490a724813b7e42a88811dbe3ec444788a72dc64454b72c20926b55b8ea0b96c89dbf161c44556c391120f4c45196f11102572442a81af07ba43d4b6696c3282e5b242c3888aa82f229c6d493c7882e457ab61d0f507a6228cb7888812b92496c42a81af07be06d4b61863f09b21344aad88870442470c9ad80d324564feab61d0f52b1a0f4c45196f11102229c44e95c910aa06bc1ee8f5b2d863fe48918891082e48ac9e3935aad875aa444555c9ab920f4c7ad88a32d864c547ca958d282e5bc444e81af07be06d41ee8edf202a10ac17e82f905d6222444d96e32dca5aa444556e5913a220435996e4adc743d42c89232adcb3e5487a88a711125b94418882f2dc63a34b34856126ca221c2c795772ca63f9c067536591121584b3490f51f2a229c9b2864f23864fb430b954726563a5c80f81772add4d962c3888a9d1b1854327858711155b8e44886150d0e193c71a935b0afe164444396690ac23a5cb7188910d0e18548e38e8d26c95b9687a96e52cd2158491e858f0b22558c4434edfa1ea228c98a8f95113a22044538ff92246106476f888f2dca59a4a05909302da3ed496a85c90b9642242c8948eadcb5b34b724edf91221854327858711154f1e87a90bd043a193c30a96c8ab930f4c7ad88a32d864c547ca958d282e43d4b78889d1102229c0d783df036a0f7431f86391116572486f842b0836105c9e396cd292a5b241108831238e3b7c2978e3a9dbf227445391531dbe450c6c083b326cd4f1e20c841b21be2274b3486a7203614948a98fe5278d5636ac6888aa92b43d4b66935b24565b22a0bd41711155b8e90b8ed71132466e16692daaac7223c96a8e832112523c8ca55658efa485a71dd0df0836471c44893b30cee485c3278e3b25a5551e8919329063e0c6c0675577a4be55da91ec88f25aa430488a820926b659a4a218e832aef2264a2b9652a82f)))) (q (q (ReplayFast.packedGroup 6 0x3524af54e8d9d1a590a7a2d3e11a92419c7468f44aa734f84a9c5401a0ce3a34a005397a7c23a349cb4d4da7c235248338d4c9faf4f846a48fd6a093352482451fb9a9247ea81ccd4920714a0e6a492829e73352479c4eb5a0ce3ad275bd0671d6d3cc67468f30a4ff4f846a4927e9d77419c75d53959d1a4e52826cd4920994a8683392a0a40b4f849024f3f9e7e4f849c65165a7c23cfc8b250c5a7c22ca2ad3d06717b942367468c4c9db33b645704ecb9d962aba7eeced915c5459e9f08b2a9ebf4f845964f67a0ce2f7a71ad06717c1351e7468c4e9b573a3462851799d962ab29f8c89d1dca134445282fd2136044c44993f122f22494b348883114e106c448935b24565b8c20b92f51b463d8444587f11116161c9b08f250bbe19b4a65964d1ff6497498b8dab1ee2351cb64564da70e0f4c99e5179913a4fc48bc888b0fe23d94452888b1db6593471a8f63217208b28bcc89d09a23b9445282fd2136222c7b2c113112618347b2508197ce1b745f250b1980e2fb4ab8cc232ae15936b34940b26215a76098813b1d29492ead994bca897512c92e4d218836471a84bca25212e3482af4cedb1efd4fc62688ee5113a229417e93f1022657a484d822d1db642e29f8c89d114a0bf49f884d11dca57a49258883124a22147ef88a307a25a7476d8f7ead3b229c17e911925ea48f444896e326b63db434391432c1e5a72925c89d114a0bf49f884d5110e1344772924b1146593476d90b11116160431e860d210245e47b384f911324bfc7af93d522ce2242b26c8a527e23b9488c964ca497227445282fd2bd24fc426a888709a23b949258edb2162222c2ca85810c1a3d9c7878f631fba4234ad388912b023f2c862912f27622262ad3c8a7113a0bf497f80dd247a569c1e883bb0875423644e82fd25fe18342c085950d16423444893b124ce037444c8f71225e4bec8ec8f84a497227445282fd09a23b94087909aa47b229c06e923ca7e3224c08693109ef73dec4495243811e490a9c9c5990b063a5a946ce8d17ee2fcc6068c211e923bb49469393189e5a849f85631850658c2a0ec36d03160f229b1c3e71e095adeb3496b6a317065444680971e293fde7fb88a4a1e71fbc87955adab5a2a82a73cbed2ae3300cb14ce8d2c5145d67e4888caa5b54b44464ed59e863b528d0d41b111558a660f9628a2ef45dc8d09174a2ef0c448bb56379116404448e93609dc33b844474feb9fd6226279fced915ce3cfa76ccecb1db22ab4b1b888f2ae2502455b56379d963b648d58aaca7c34f84b1b888ca0cf419c44c94e72316226aa5fc595103a4c02b59cff7114958be13c828511513b2e7658d4994d259a45334ef1911a161c7e0518ba3163bc44434d2d9d56485a6b0cc0717da308c6018eed2c4d4efe17e80fea1ff4e1c9865171ab6a474a9e7cf970506226c254915caca7221c2c79652add7224430a9217203558d6794801d1e5d348628f88909c772b9c94554e997ee302c6068bfd29d22fc2ab1d553270e42a291ec0e322863a44ab7c3e51ed959c6b3888a4aa8f3e249f2540f9dca503a9f6c6c11d2d4d961c283891d2938067698e0126b93a366258f9718915b8e449958126b54fee44585872cc6433a81dd313045a181490986bca5e32074991551ba27a223a88ac1191db612a42528f891eb6221a6abd5910795556e7ea888e9dbf554c93e55d98b925764ae956c3acda40b2a07c4d12059572e0998e94abfb554caac56d5a5ce3dbab0cc88f106238a471196189b8b37148784defa6ba3b4c7378fcaacdb59b4445556591124c1cab2908ea89f043ca274e37a60e38dc6f74e35a1ea1834989542387be508a7d2cedb09423e9484d54d5911a0274a6a4d7d9afa3a429f8cbed256e302460e56d788364c32836d1a710a24d427adc889012a426a813d08f260e03a481354dfa9be224aa0ac0cf282a03429e5c8a5070a4f2c891505d8802073406a543b91222dccae2943aacfb187c749551daa3a2224ae48893021a59f28f1c88f1cba478a7ecc8911f963f64a9350a585024292b3ed51d11120f4c45183df036a59f4972905d230159f6b3e951d2b920f4c0d781b51eb641b444590f511465b649ff931111265b6487a88a32dae3f3c8d2951129195b5eb6c90f51112228cb6b93150f9a1f5c44c95111122499c44e82fd27e1544644490112cce3b6c48e9510adaf224c98896d921ea228c42289350b9e229ca70888f0b3a43d4444889d05fa426c76d94731fda554c44d8283222541b6ae49603112559f6ae49312aa3b57241e981af036a3d6ca8e967d20da4c4c451889311363cdc82e80cf1f6a43d4b6b888b2db25b844438e352446392cb6a95fc9e6f496c3b1889d11320be4b7656d7ac06224a836c88b2cfa547444d95c907a606bc0d983df036a3d6c83e96d920da224c45184d109b2221ca2b8d8701ae415c6a08e911d5a4064b6b88a729c24c44447883109d640f2b6bc8a31f8e1f5c7898898a0db41f444988a30c9e41b44538fc70f861f343eb889926225b5c44781ff1122404472592190092221ab6bcfc71146185c7d096632dae2272836c89320e653848365495a0b2171ca4a567dab92224c08c889ca883437c20d901aaaef224441488a7083642d4b079162a937437ca4d551daa3a2244abb95c911260f4c45183df036a3d6cb6094412c06) (ReplayFast.packedGroup 6 0x3d447af8b4320a238ec8b38b3f209e4a5c9408e35207241247a690c516764acc94c92a91ece2fdc60592ad1d72569c5f98c0718463d246d58f3f25364a849c88ee7240a4abc95294011d76419c60f92b71a8e34a46518ec5194248048468ed51d6e35345f38be5048e5be2b81d703114a0bf40898ee509a24bd478891e911464e149c0909b1db6222c8c690f52172598c98595530fea42a47fe92392a3a5b74a4a933ca31b5c0c97a8113262547a617e811321363b6c9c0811305fa47a487a90b92cc64c2caa990a92c9a382c966918d113147a608993129e234bd4b8181132c054bd677284d1114a0bf4b81811321363b6c44592f51e22228c9c291e927021814af4930b280a554c7f690a91ffa382cae451e9ae06062c8f455c9ab924cf2788d2f51dca134445282fd2e06044c84d8edb11164bfc78893810c0a57a498596632aa646fc85491231f765634b268da30d7a3d84705921324562244966888f01ba07ac89888991ee20fb49a590c09e235c0c0c591e9a5ea229417e97030226222cac6903aa5eb3b9426888a505fa5c0c089909b1db6222c35892f5234e47a445193851e224e04af495632db93c46452970311164bd48f488a31102229c17e8113270a469c35586b109ae13240c58371113247847888ffd1ff24c5491e955a9e23228c4529703111647840c588a705fa044c9c28ee509a2426c76d92ff09ae1324aa98ed30c7a3c4297ad7030d623b9426888a505fa044c84d8edb11164bd44518881270a229c9f893812bd24c2cb3195530fea558c7ff923921525b7444895c9245a41629f8d2f51146220445397031dca134445282fd0226426c9f8818b1eea554caf44f7582260bf489183c9088a08b2788d3151f2a3c4491e8fd5111d3c46453820108363c447ba8fdf22620eb46bb92faa5eb5c0c3588ee509a2229417e811321363b6c97a93812bd24c2cb3195532ac646fc99e8e0b259a463444c52f5a7e22294b8192f50d561ac477284d105fa044c84d84d5110e3b6c44592ff031650ac9e58d4b1ad646dc9c095e92cc6554c3fa941d2246358c86f81e71f7e4fe40208eb12d3a05ca6b5c27d078a35ac90752f5879e0e248545703913a222cb8188a505fa224c302958d1ec55c0eb8188a725ea224c44088a323d2222ab81c8a505fa5c0c445889328262292b81d70311264bd444088a323d2222ab81c893114a0bf4445970328271814ac68f62ae07224c97a91a72e061a94a0984ff23f1504e4499703114a4bd417e91e92236228c3529413260a0dc479092f5114a0bf444984d12aa60ed4af4810f1af14c168d396b308360eac9828fe0a827469c27e8763282647e2b81c89325ea47a445282fd234e134426b84c91dca5c0cb3484f909ee4464a0586ad25fe47e476d91231fbe3f841b88e73076a226431885951b024becb168d771cfa39148988fd8ae07224c302935aa60b3e547ba523d9146224430a93d310623f667ec8e92a5eb4bd444e4ddd9d72569c5f995b6a76b5bf49b052f59126229417e92f5276a448ca058f6311261814445523185fa5aca9dad2f5114a224c7729553111657a430291191ec55bfe9468f2aaa4f219ca9352f5914a0bf444992f511465634b7f8ffb1ffa3fe4ae48891276a4d6c4458f610b0e4cf2790c891114a224c17e8ffb2b92448c4518ffd2b1a226424b87d70ec658b498a8f21246244d29dac60511153c867228e7d245a224c44585870c0a3bc49ad85d3111e3c849da814f1bba16bc9d0883cadff229444982fd09a23b94aa995e9021e426ab7dc10f222d570674b8f852b8147862ca91e0ab670e8413e83ca9e53221c7978f290022005c45455b79d7630248338c232b6d58d6b1a8886a76f223c9db8e92a0672264a748cdd20663cac5f9928d2b665beaadbceed2c514bd697a888aadc724b49ad52f5914a0bf444986052b1a4d6c97a88912dc656dc1e996feab6f224c343892d114e446c30285871ff656dcaa993611e4a177c966963b08295636772911928165634af452f5914a0bf444984d11dca446c49688a71ffe106caf48fdf25ea0f4491e55b7911e5bc47fd96cf082a0e247b891292b6e4c12b80c3ad26515bfe2c388932b023d8499e964d109a4c5a7b0c6310c6e19b47b096fd923a4c2a84bd0971d2545ae8b5888eadf74f0474952b5a56a4232ad7d1e71cfe56ba8b8d17123954e5e94894e7272d358694894e7a5523d9a8f8c89917fa47c4a735497a18a525aad9c89917fa56cc6b05571944a3b4451154e7980e539aaf5ceb92bd55006a008ebb2d423024ab856f995a22b3c9c6c17927195bde7a590c4adeb3a6479c522d8afe48b2af9cad12be62b3ab21d643079542761f390bea8933ae4ad3512f91e64ca29c6c175115147a630291e8ac870c8c9b352f5a19a239c97a55cb827a572aaf5d5a7251953b684b8a22a87740dc9024f61a6c219b499e568d8da64c927b2cfa70ba54fc62688ee5113a4fc408988a505fa426c4458edb0fe242da8b5ce9322d63d929f8d3f11126446cb46892509f64d6ab46c89322365a3478750b7a16e222a7b2c83723cd4fc69f888a31eca3d8444293109ecb22744458f6526223b94268889d114a0bf44458f6521361fc4af450b78c1242da9f8c89d27e23b6c44587f12876044c7bf8892a8774fc476d888b0fe2473a9f0d3e12875419e83394ec9a93)) (q (ReplayFast.packedGroup 6 0x3d02796d2831e5949fe93f95a69eaf3d5c6d54f559eaa351a75fcebf1c693af675e8f669ea33d447af51ffa3fe3d7a7a7cf4f22cd4a2e9459166a943222476892feac4b58944454da59b4a5282b74d6e9262146068c088889b9b1a3c6e653c5a78a228a813d027111144c6898888ea2ef45dc44e54958b865252719ce231c6537be6f7888a9e2f362c78b4ecf9d9e229aa2ad45511495826b349608a3eb59a48fa55a5a4362232776ceed111943e625090f8a2ff45fc44654bfa97e22327d8cfb11149422e845888ca3c7395c8f156b5ad6a224aaa8d4e11125580eb018892aa23554c3fc5231a4622292b7dd6fb1139512ea2588a2aca3594445356b19a725ac2836d38720d94bbe9778898ad2b4e1cb4a553bac06224aa79d4f31145524ea49888ca2d340548b45699a70e5a62858cfe52939462e8c5888ca98f22645ff94c721613ae659d8abf1d71500664796151921425e60594e917fd5ae679596b8a8d32094a344d49a2aa3a5c6a48f2a9e933d246d55281a50238d2a90ca232a42425a8e0c0a5026a45fa764d2f5206d46468c88ec92381520620f9128a92f525c71a4dc9a706226aa66c0b7299945ee44685872601373609b812f2292223c88d8dcd237645ec6e44eed825e067478a4ee79dce3bb4a408c20a4974fdc92555919db643c287ccedb094a43e444d4d9ba51a366c6094eb995b25bda862d66d1c963b4a954ce870fda3054615928cabbb1f0caee552d911a1604a965497a5264a027a5cf4b292d3526a03928c9e773b648ff8f5f16863cfc828929b254245e49cc8f3b1a922aa45628add2516459c59f904f25224aa47b38bf7252a2afc56c8f4b218a2cec95992ad1d72569c5f9928d181a56dc95292af240a40dc7968f391d3227c44f984e709d24f6aa1dce9928754f1674b8fa1278949b61ee902ca00b3ce475c8f2d2b4e40dc5f99004aa6b0124a9a4d9f9b2a367c97f554daa9a223aaf4cf3b1a91540645187c12a014bb6992891325d93726a178dc92251437686e88a29d43061c7505005a00a56dab7cc89916e645e45618fdd1122571456e8f511ebe2d0c8289293250238d47998f3b1a922aa455f8ad91e9e459c59f904f25224aa47b394e91e7e412c9508bfd27224f8475c95a717e656dc60392a518464abc7769205206e3cb479c8e99144a288c28e851923e15bd6b7a8f2ca00b4014952524bac52492c749549993e227cc05d9498a4c305dc74a5131a2361a2c86081a5112143764148f68a3af228c8eb90dd226146368a491d52679475e15f82c9226152664f889f3293257b48eb543b9e7250eaa0bcda5282d3d36448820f1e993c46449889d021e229417e96fb11323c4445388811146463416892611136222c2c3860527065be490a94c09e23224c7888cff113a22947ac888123965c0cb7d88990fae3b94af4889105fa043c44585870c0a49b467991d32b222adc2e7914f0b92221c7da94010d0e16949ad85392a7654448f0889aa803227417e96f12df62ff444c810f193e223ca00889b05060e347fa955100da444cad291231aae10fc9df93d91b5a46c2a00c8931116181481a8bab2802589c20c9093166156464458891113a043c17e92df11265bec5fe8899193e564444d93831efe55c4b0295531ffa3feca8e8ef124ad55c6449810f05fa500420c888b0c0a3b9416295712c0e4eb48a98fe4ab232274141838d1fea564480056079126222c302858705fa043cb03951d2d0e563eaa98ffaa4db222c44e810f05a24984936889b2df24784b1b4f1191262294af4918d113a3c4445155e9913a043c17e841b2bd2228c7fc94012b1d57a644e82fd021e498444d94019116161c302940127063b4a8a9c53122a55b760cc9088a4db227408782d124c2215c42c92fb11363e5c936518d913a5c0c0878ee511463adc16883d124ca4602b41d6830bf5401690292aea8774a94796943b255d589e445858716e63cfc57388912b8a3b648ff8f5f16864a9c9508a0b23c258dc72e95230b4a53249c7888f169a45e4a6b905115863ccc9498add25024a2c71a916717ea2cfc605904f25224aa47b38bf1180e308c776962718062fb4ad38eb927c22afc5548f3d9a923cec79e8a3f29b63a6292bc8990fae2ff4b81810f1122581c5128a232a42495c28f8fb72a26221ab03c891111647842c388930c0a58dca919399206a5c0c0878bab16e62cc479f8ae72b8a3b648ff8f5f16864a9c9508a0b1dca223c5a6940929ae41448bc8e9925263cf49408d491c6a2aa49c88ac515ba4a2c8b38b3f209e4a449548f6729d22fc46038c231dda589c6018bed2b4e3ae49f096071e7228fc25496cb0a723dfc9858e8326b619b420c9005267958deb1b888aa3d340042219054a4db5b7c93680ce9e23222c302858705a2043c44896fb2582226444d94c12df2485448e96670f9e49648fc52b7a56e351a84ec36d21394bd679c8f2cadf31f1492c85c89d6f228c1b69610ae07135444397031136134477288a5113a043ca9d4ed5903a3f02b7fc58723895986b308890a4e34e1c99e54cba67a17242e88e07299555be453841b2add5556aaa889aa94330ac44d8da9294249c4b7f526ba532539ab81d70311393d364488f4d24d558de7e59636a803554c8914f4d834a3a42b7ec88b21ea5bf4ab04e3ba2f22b0c7ee8f331e7635245548abf15be) (q (ReplayFast.packedGroup 6 0x4e1c44688a507a646e44478fc7114e4f4444e8d9f1126044c17e8fd32c1a4b7c44c93751122553c805889aa373229444e8d9f1126044c88b888d114a22746cf88930226538445383d3270e22643eb8fc69b3f2274087888d114a227417e8d9f1ff6222c30295532d36226c7b38887014a5454b36902ca89f18141439435113217248e28fb52125367e44e810f111a025c44688a5113a0bf46cf91091102229cb7883d307be0f749c3888b0c0a513c8dc955308520e34a8a96d3113659b42c4831122860c5418b830d22b2221c9fa948126ba397475887c327a23a5498a888f003257647a68f0d0bc24db4aef81551f7d46e6a27888d114a227417e8d9f221246e444088a72de20f74445860522463baca9e888723d622649f3828722ee355c97d835b0496092474a80190266414a8f5c6052a7a221c44688a7238a47ac2c592df28e93bae44e91a7286a355c9074d9f911a22948dc83d307ba4e1c4458605113a0bf46cf92691dd639d47e79641289e1f34a1a8f9511325c048d7888f25ee10a49ee940b244e0f2cb6686bd2af636fca1752f7a246554c1c6951511363df48ac8e7126ba224493c8f9d25ed5c0644e88a5111a0bf48dc92691dd60f4c9c394351b02483c73a88a727ea10a46ab544f911a22941e983df270e44244458605113a0bf4a278881114e583444c87d7229e4c5444397012cda587ca2b95151cfe3fe4b13889127d2226a9fac8a7111a22941e983df270e222c302889d05fa448cb699553071a0c349fa5515aaa60e34b43889aae03223445283df289e442444e82fd2c1a22643eb888b0c0a453c4438881114e4b7c78a9481083251d4a9f858b2385520644688a5113a0bf445396f107a60f7c1ee93871116181489196d32aa60e348a1830d1136068c8ac8e951d6245baa3ac88d1e2a4b9c1e99387083246cc447922b27a2526aa27c88d114a0f4c9c39641222e2262884c89d021e222c83e9109111a513c09a88871116431644e88a505fa431444651f7a03e40041c291f6a18b025c86295531ff54426884889d021e51d2b2fc8a707e20c449945475911a513c0d888a5026a221c09781372cda222c44e82fd1c9651d444088a7203e5bc493b8eb10c0a221476995531ff24004448828320221fd444d5475911618149c3888d114a0f4c73a888b289e06c409a88871c9606acb369475235e229c769930b284a3f2c93c88912cbe106c787911b237551d69c3888d114a0f4c7e78f951cea222ca2781b1026a221c72581ab026e59b44478ed3261650947e588911f3a51d4a408f04a89f3e4444e944f1126044ca9d544f913a043c4468097289d367e04b888ca89f222c302888d114a0f4c1ef9387113a0bf4a278881114e367c0c5822d1faa5c04224888f06220c34891900b27a2554c9fac89b22b245bea828ed30b163f2c8b756d3913a483cb6994351e69369e915940b26b5367e44688a5113a0bf4a278881114e2214b78888b0c0a0f7c1ee8f152e020c448a1830d1b3e46cc0cf81a3111e2244343935b0ac25394a9f832102da47dab80c88d114a3c5444e82fd289e220445388852de2222c30283d307be0f749c3920f1fea50d444d931522b23e54b808429083622446d394b31d2a3a9c9fa888f27a248ac73895151fd9369e453841902da0ecca9f8da726cd513e4458605111a22941e983df270e227417e92691cea5904a1a87d30b8a22646c0944f284e15848a296392785509e302909b28623b6ca138890ae035c048914da7a8165b328dcc8850fa649a26cfcf1525fe367c8dc516d913a0bf4446916d207e59bc8d95631ac6235cc44796dd212644a40af8da6a2e345c47ac51cba3963d62791cf231eb14f463e193d09ec30b14b0a4e9ba2923a6a6f5cdeb1c5d462e44e810f0fae4374b2b888f24b2462cb3685c8ab1b590444c5109913a224c0c591089fbb2b747ee51bf95523b2aae4c3852be9454e2be915311455456451888f2a2a4f447be51539efa3e849e85515908a1f0c3e69514abeb57d445153ad911e59b42c595291dc1581ea248ac127c1495e178957188323f7a6a3c19d033e351a7aace91033a3b3a7a1cf431ea951664478e5d28b1459e3f687f51f4d555e44587c30f9a4044b1b8e4b2aae221aaa7c18b11164fa4aa78f7d22ce39c29f4c88b0b9e4854b1b891d27d1589e183902b00da487407f4dad9f023a42adfcad1159e56fc9305597ab2e3c52aaac89b071a55529ecd09b219a0bc418291b8a2cf456418284a91db6456486682f123713d7e8f2888c9ecf16242528ed2a91f523c9b454e1a9c2224aa8ac88f2a2a3a5a71ad5351135351e7678e90a8e327c44f995ed28e13d4e6c68d932c794a262a18ed2a18b43148164dbb9b764cb2947d483111546be9c383d3235d399e733888a9b47368c89156dd911e02bcb6e50678c0a3d8a75dcebb20cd541e446812f2a0d399e769935d1cce3f2a8b8d171114d4b66b4492d911313cc68d387d326a13f46086822ca25f229c80f912f1fa1540e45187c32a053d567aa8f3119464a3c95a92891ea536ae100822c9af743346bd909a9ea3439c20a508da3a22262a9ad535110d4a1e9c391a710a24c5a798cf31250d4e569ca92869ea73d4c8464ed99db23d427eecfdd1ea147fe76c91feab4f3f748ff4ecb9d962b127a0cecb158545e68bc8ac2a5074a0c7a04f399e72) (ReplayFast.packedGroup 6 0x5bd481b54e9a2aa3caca748bf3180e308c7738d49297a58a2910c48b092e221c44c804f1de94fb656c92f515814b769c3951d1e014ed69da888aaa17446c100935aa317502c91586bca4c356f493054bdaa4652f2807c657169537fe843934e9ef30b547bc552f911e4b5474890cb2a9a4cf2a23d3d71dca025ca23550da1ea54529d9c41b2765437692c85c89d934acc9588b4d240a46ac7645327993e22744539171206a4c9ab18d6312b9d5066a0c8d22a9bb1874a6e54b58da64bb2b38c6170b0a473277dd0992939367e9ca8c1d19464adc6944df19f6a424a6a7d0d925f635946a788a8a3ab3b6c76954cda99a223a6fecdfd112247543298df10d3e3c749cdd39b0d4144b6896888ea2c33d8cb3a91609f4737947d18e92a5db4bb444c4f31a3aa224298ec61526754f5e446809727ae4c744468f311126367c7b792e7205a59b444e81131df6484c98990f5114a59c486f81e11da63b6ca5a901aa7af367c44e955321514c7644e82fd1149367e6cf88a3111a0f4c45252e5911a367c45183d31149514644d84a528a13fbe343935aa18b0eccb284f31913a043c7988d9f1146227444690c51116229417e8ffb1b863fbc97283b524f64c740d193d69fdf431444e8d9f2c214b966cf88a3113a2234302968aa18b367c451888d07a62292a58c7d524a15b1622190009b6b4d446da925ca3e3474c7915327913253a47738bfd17e64a346039327184647c2798cd9f1146223445283d32ce158ee3ea963b1e6159c6b38889c9b3f22946cf96c512625bec44c56c5ad8a52c487a8fd311395b16a588605111552c644e810f111a025ca58889d1b3e496c45282fd21b24bec44696c5218a3f0c97288991fa60ee406a92591b1a3fbc6ce950f07be3feaa87ce9129ca59b42e44fef913a0bf47f750c5aa765b16a58889d1b3e496c45282fd21b22234b628d9d218a3f0c972889901aa49642e48d8d2cda40b4a72950ea18b5b14a58889d1b3e496c45282fd21b222347e192e5285622647c18449110e229c44590c511024e1c1ef83d321ba543444756c5a96222746cf925b114a0bf497d8f9721b22234b62952f1f864b9444d8899287a49642e48dff2cda40b480794e51e2a4e1c1ef92e72302450cb6088a7110245247b4918b1cfe224444d86bd0a7e14ac80d950b25ba219c9f656c5a96222746cf925b114a0bf486c92fb1f2e2234b62952f1f864b94a15889b113248847c180d500aa221c361888b285245647178deb1d4a59b47c8900f1e2a4e1c1ef81c52286223c453955d91024372a58c88d012e224ca588ab7175622746cf925b114a0bf486c92fb111a327c599955d111e2d2c7f191ab114e472c8bc888b2cde48ac6d38f7b089210fc20d8a0b108e221442c889116e633fc67995c523a654bc1438fdd15ba226c6148899168645643ac875f229e4144a90929325022b9c738928b167e413c94894e71e7a3feca8a858b263a4b9c7704f3d97fa3cfc5b9904b25424e449cc8891114e0c3481a83dd07be450ca3895fb1d4a3cf479690331552581ab37c88b114a22746cf925b05fa52c4aae888f1fc6229cb3790d9061a2234a14952f25ca226c8ac9687287a16948ab83df22dd557644e8d9f24b6229417e90d9111a4bec449888b2aba50a46ce94b122da59b4a27555da96222746cf925b111a22948b6966d0b925a1c92c955d113545b6449889d1b3e496c45282fd21b222348b68f15114e45249ef54b1911a025c44e8d9f24b6229417e90d9111a222ca58888f1fc6229cb378f9f1122106ca14965b07be3f7ab2dc89d05fa22348a19431033e520c78a4f9f91263f8c453888b113a367c92d88a505fa436497d888d0d0e4d6ca9792e5050e226c44c8f9f1f06221c86286c307be450c8c094e50a7259b4b2d54b19116224c44e8d9f114a0bf444694b1112245fc8e0937f2cda221c1ef8e4b1da6554ca148ff92a1a502c7b154b1911a222c45294b107be54dc8628886a963367c44e88a505fa52c49c2950ca9632234449889d1b3e496c45282fd21b250a4a58916d114e220480e54b1acda4a3ca585429aaa6448aa2ec449241d367e44680971b3d46e6b4d889a9b3f22746cf88930226222c83e888b2372455c4528d9f23722274449811305fa2234a8a8ffaa37346e444e8d9f1126044c44588a505fa22349c383d328ba1f5c44c91332852223c884858922a6221caaa91591ce222440cf96d8a21350a444e8d9f1126044c8dc88a505fa4424a2e87d7113244cca1a8d811f9e21143e687c3085222341ef888b2aae2244a1890a72616598c91c9279292a45cc9098ee0a85322746cf8893022646e445282fd28ba1f5c44c91330852222c44694df03322244b6c9556a8bb229444683d3270e51747e388a6a94314c4a50545d914a46e4214888d07a64e1c86f889d1b3e224c089910911160bf4a70841b111e22449e8931528ba16242c58f7d110e3f2ca1494b51db601b4738889aa8bb2274449811329c2223c17e85cf0cbe196ca2094b51db6485444d8283222651727e7c8a5237210a444683d3270e22746cf88930226442444582fd1f9e445c3eb87cd0fa63bac44c88a7226620a444794df0332224477d95312db2589288bc88d24d222928dcc89d114a0bf47ef888d012e22746cf91b921ea3f4a8dcc89d1b3e224c08988a523721f5c88b8898a373)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3df46a8d6371cb63fb2a7dc1a329f5566e45188a51ff60f741ef951d1ff2224444088a71f625bc444d8ed722361a1c44792d52b360fcc1fa8e951d22490cb6e8d5123653b5e4518881114e3ec476b8ff9112222947fd951d25ca22244458605095239c489190df07ba0f7c44296f126b60464b0692df1dd622647489243238a4b9c0d193451d2a175c7588f7d1fd9471644586051ce2228c78a96d91da64ed43fa8fcb1d6249dc8e294a29daf228c7fc8891110222947fd951d25ca22244458605095239c489190df07be4e1c45388852de259a42b086a72c1a4b7c77588991d22490c76b8f152db23b4c9da87f51f965214a514ed79112224445192e71a86066480d96b7111e14942948ed71c37228c41893258eb24c526ebc8991112226c3af877d0d7e4c2499b8dd7264a142c2888e1aabe34c3c470920e9bdb37b46fa9338a8cb519445153eb913a0a0cae74dddadee481459d92af25624aae95292ab1bb947f644e8fe52b3d5b4e92d96d2a87722941ef82f51f25502e44585870c0a223c4529515296e4c347fd96971efe4c2c20d92331136459ca058890ac0f581c444943b2ac93b1676291fd19ba4facaf84dbb9b7658f2aedc4c72bb53e4e7c988a4a2df22949158fdea35b08d416091aca96f22942548f8911360e347fd554baa9652da8abc395070a0f22b03c4d32ac950ee2639575aaea2222a63cf332bd23d0456e928b167e413c94894e715522afc56c96f716764acc956944917e647fc5a1905125264a0479f92a725422fdc94a90971dce531cadb95f7287555d690b9574a77f06640e152bb914a106cb548fdea943521c511562b8b1658aa918c2f505d6229c8a1956f1d214946b1d9250a4c739dc769930b2cc6398c91b4ee39dc6452ab37c8c11edd37363458dcca8b71fd4a2d4ef791163b4c2548283113544068699149038536566ce8d9520a950a61b69610a1fb222c30696a51da5434e1e988a49f7710f41e5557dacda3b94abe51818b125b640498886a183221c04e96d8ab37223c453959b218142d6a198898a30b04641164f81a236450c453868f22921a2c7c091852169373e44d83871b9e452aacdc1972b354afe95f889ca9d722748ce805329d5359608b810b115151b64448e271c56131ca36509da73257a48df8fdd16862b745548e9925ea2b0456c8f4f167e4a7494992811e7e4a6c95096f716764a7c94894e717ee4a5484b904d240a4ac4956944917e656dc95292af1fae2d2c84e8ab6a5ff128426790eaa96f56f4a5b4e9d8c221254395849f1d393d5613e83a1078d552e2f0954aa12f2fdc84b5189aa46462444c5363a6c6223a895c891237644ac7aa518d8b0e51dc446504785d6411a771cdb31dc60f1ab20d52111253c469e690d89e13185444782091e11433e40e8fa1219d36e66dc90c09a6746c47835521914a4f5c44e810f05fa548469988851e225904aa9838d1116226c9c18f7ea817223c7e5882f225959069eb88a5113a0bf47fd92dd111534ce9eb88a5113a0bf4087888b1a66554c1c6889b27063dfa699c88b0c0a548444e88a505fa4f5c7fe8d33111652248918ffb2df62264b2088a7021e3f8c80e8f631e1e223c448940b22364ee47418051008e221c2c99629231a14e497f8d251aca036c97d918104fa3eec86990fc9a672294b7d889927ae222ca90889d2dfe161c30287d70b923ed469950d39f2a3da2699c10f2912563406756159f7621943af96149acb043c16282bb1f21563692d82d1059a5632b20c89d114a043c17e964121b20c5c97d8d6527ae54844459257270e5224a8e90670b0e1814b5a92dd286a4cf488d97030a72426c6928d3321a648aca1491d4a1a7223c86980cf1f6a47e48808f06ac83495c9c3889d24b60b4416696411131495e44588a5113a0bf408792df1ff6495c84c9553114a227417e810f27ae419c2c386051dee3b4aa5ec88f015e52f279ec8a5070a3cf2a5ec88f1d2a44a4a5e4f3d882e415286ed3d70b0e18143eb90dc9b4f3ed428180cea12b229c8c98807212954864519521114a227417e82d1021e4bec1da93d7114a227417e88a305a2043c97d8da72a423cf4b3789251e22498cb14566faa42229444e88a305a2043ca2a82fd22464f5c97d90d92cde3cf41ff83d12a3a4e1cb71935b114e446c9159231228652844478891015e5c0c95d933a9e7b0ed47fd5079a70641e2a90d5212cde229444e88a3021e0bf416890d91e7a4e1c1e888a305a2511c79696e3277e229c890888e9e5b181444553bfaaa6043c45293d72dc64d6c45386872286224406e93bf1db63dfa79ec89d11460b449bd55219b4e229444e88a3021e0bf416890d922463fec45293d7217e10fc45388831e22498cb144da7911659bc3028f629def3b6c77b566f914a59bc1c6889b113a554c9eb888b114a0bf408793831efd3e4684c9430acdf227445182d1114a0bf408793d72cde3eec89291231ff651547c893872942229c4418f112c52498c9eb54a1914a437c44e82d105fa043c9eb841b25be224484c949d111e4c74a5091c6acdf222c44e810f114a0bf445182d12cde3eec8918ffb28aa4e1ca44949d111e18147bd566f914a0bf47c8c8a52816448a6f5d21b0c2a59d43274e2fa6b619b49b05629a70e547498054bd83524222b71d6e31ec535269c3951d26395b9688d96e4adeb) (ReplayFast.packedGroup 6 0x15848f4889b1f7604d4443888b099e128495d8da9112249dc8308eb10c0a58127ddc88f289e4724a4588852cda222444e88a5111a3eec26893011092212c71b9379110e418cb2283c89c6f59141e14fbbacda223ca2791c929162274442888d111213449038561114a43d40c5815d2d9a3b3c9ad888b1e0e5b14aa3889b20aa0a0c7dd548ba916223a753c593240d48261869208a89f513c1b688a2a97b554c82a53bf85de4152a27d44f1126062c447944f1126082498c4da991122294b548f3ca89f223c44288ef23d2226ca279521021a3f528f4c89d114a0e3414182f923d1513e445888906ce223c4408885113a0d74477944f1b520dc49df94bd1d4e223444c88a5234e47842548e3702e25914b2986050b0e40a47f2913d23ea4d6cb628ee509be034cb2a80b925aa4154817841b0d8a224495e96471d2e1d6441686d325de4cc47cb83192be15b1644488a5239a5aa4847866f2452415271bc8890952223444c87630ac2134478184972d7e14247238e36a89f229480f8e9523ee3cf420b831d2ca14efe442836d113a22949df944f05f2502aa83d1fd23ee36a4a5e544f911e0d741b6889d114a0d9c79e8e952252065c844944f021e030444495072c8a502c82a82832d8a57c2a27d2fb1d860ed482a843f08923c129dfd3bf111e229444e88e12d9e222c7f296dd292644a4b6a96f0a77f223c09b93bea393472445153bf913a0aecb678fe524864efab6ad5472b86424ab02d3931aa552ae44d86871d6e220483d88a5114e401473896cf113252ac41787c128160b4442c836d1f06105444383e707ca385436192432d7e4ba40678e812c0a570cb6a9340a0d34b9c89f507bacd204649ad54ab9136354c9c98f8529aa221a6a9ced30fea40428f4d1e92be15bd69cc95e91e822b749458aa9157e2b64b7b8b41209e4a7c5a58b3d240a535cb7a5005850e0b34a754fdd96e64e64af48f411fba2b749458b4515522afc56c96f716824a74949928122ca4a9c9508b3b253e4a44a738bf7252a425c4478b4d29ae4f8474c9004aa27065cb64540b9136566ca059513114622946a982fd11123b3c98683dd270e52ac17a82eb202a2204453888b1f124ed4919966320f6552c83492e50f86513c79694a3233a22648e28325293a50cc7b2888ea38b228c4428881114e47f48008395203e068c8e250699146229444282fd11123b3c98683dd05ea0bac44088a7112244ac88d820f2a165b1c44785611f4e41a4a9596b71dda587c4434eeda3fa575ca518f651dda47dc0b096dca0d350d419283292946033c776817102da41a283dc2fd11120bd41758ee52d5259a4b798287064a027444c943320f53b3e8a2888aaa27226cacd940b1aa652ac4518881114a544c767888b0b1202744434ecf912259b417a82eb114e40b478a83dd25ce067c0ce819522863a44897888f1d9e0fc47ca911b1d2a4d0475985b70b6a16ccb15888aaa2759b444d959b2816354ca5588a3114a0bf444482f505d64054a89902d1e2a4e1c1ee92e71b663e5ca1a8287064a0ca418e88991d3a1584353855b0ac65394a4e80d51d22223c05d91e72686211c2d085a31116454ca8f91672b453a7644c888911462204453889b1d3a407c99496511f2a223ca8f93151c3637a43af95749d3b222444c889b1d3a4b9c45181a3032e3a444478eab290a1a1c06a80bb2d824d0c6f495750b42375a6d9d4ab2cda544c78a88a3114a40b41ee842f1aa60bd417588851102229c6d996b72062068c0cb888f0d0e4d6c08c91fca06359b481688a720625b3497e8ecf22be1aac8d98f95111639c49d656b79146229481683dd085e4e1c78a82fd11120bd417588851102229cb34856123fa068c6a194e5203e5adc18d83cb2652469c79a4db385fa547c44452fda6b65b34343888f1d9e46caa89c8a3114a0bf444482f505d6405444088a71dca544cb7996a911155bceb34808f23f9544e77288891f2e50d41438899013a221c25195132de64ce26a9c8a3114a0bf417a82eb202a2204453841b1122354c04e888725fa162444552fd9dca222444384a3260e4ce4b34808f1d2247f47558287242e4bf444c4d539146229444088a70836224421594ab110a40b47b7966d1aa636cc0b4953d0f864232a9ed66d0836224420b953d1d2a3ac4846d2332c6d54f6b3682fd05ea0bac80a8eaf027a222c9da88871f124af4a9e8f2d294536ceb36842d082e4ebca7e85c91b663a5409e8daf1116221c913908c9b6736cc9de8325065242d2a7ed4b324ed502e302888aa95752ac302888aa957228c4528881114e0bf444496452a3a4c3420d889105d6405444595471f12161c97293b529563cb4a0590931be24f7eae191f89e5b59a408c93090ce64d6aacdc8a51136566c796888b27be59142c388892a2a044ca9053df914a222c796955327ae22249119145110e59b49ef809d20594f7e45295531e5a4f5c4449223110e4e1c21483df27be224404e88a3114a3cb444593d711124514b3695532446221c1c48881114e3c54a7e819f26ca407c8a1965f265a3a4488d96c72da640fa9efc8a3114a222c79693d7111245142c5966d2aa6488c44384a925ca3ac49b2809d1e2a4b9c0cb888f0d0e5162a27c88911461584b03875b22db20b498a548591123aaca8f9607ac0e2222775ce912b8e53ea972ce711116)) (q (ReplayFast.packedGroup 6 0x55c4aa99243251e40b2a5ad11b296a50ac08c889ca87743247f354b58c0a3d8cb719089114e222444e88a52d5252d48b7944ea96b1814b719089114e4e1ca5a8f010d0e223c44488a5113a5aa430283dd07be5bc489496dd228657c4141889b211e12a4ab286731d563a447d8955326b952d630290891112229444e96a92dc6229c88d8891083652d4446943b07ba448caa9838d2afe520c9ae889b204e57349b78f811b764982a5ad2dd1149403e8078b4cad8b4e1c8698f00ad5b42247e8c18b1fa15646875908f2b214296852889aa25b4cfc89693490c36446cb564df786420c8c9324d538f0e1e1445554f7a70e4152810d0212bb6409aa1cc3250652033ab6ac76327e62272b57c88909525aba92bc88124ad592e44e830d05d6483a865c89d25f6348c81f954705ea0c447754e55913612a49c39629267a14dc30b8e970fda468c747935e9ca3394472a8fcca9435284512526fa10e203c93753e5a4ca4c02719c8a321a650a2746c88d28de04d48164eb59d7a4a4c75a8ebf1d193cf67ca93eb2a9a4b5c33085d2ad07226c3f69682a667174c36f9332a7bf227497d95d51f6a4f7a9c6d0df0836471c44885251bd54226a9088929ba336746cb90d89bb34d046ec9402a33346646e89320a98f46ac55b94c6acef59dc44554a7911a04d404e8047294e3c5269cc61f240d3a7e599951d166150fe512943f14455046449811920e55736446808f2b9951f63af947ca17742eca4e51c99812301cb508beca263223c0579130a85350a44515507acd24362a00d0352802229ab75c8692035495ea2788a6a7670bbc21d4ec791460afc7635651811e46caa45c89d023248d49078d9d1fc959e6b3c8890ac733e547b65571aae22292963c8a5258e221c26c85932c72513c6f596a91ff558e645296392b863feab1cd2c7110e164c26c84a1205258e4a4596510ac237ac84996972765367e7958c151b3d4ece980889b2766181492b53b38c1a1fc48b085faaca358e4104942aa9174b1c44384d9114a5aa47fd5639a58e221c26c88a52cd25aa47fd52c7a58e58e4b34811920cd58e60239029114a44ecaa38ffaa58f011c81488a5258e513c44291e92c72226c254948b2ca2583482a88990836437c91593b323c222448e385d71f96177c28685131dfa20bc7db9315103e5bac36996bf092e44ea6d4cee509a23a0ab28d6511b51522e963888523d2226c254944f20522294302907b245641541948da8a4af5484444888f289e4b1c8038fc5200a22646a28f0f223612a44528a3d24ae58e46798f7f2aa63d54a5990291d063b94a458289078657541b382c52a0d58e61b69620a4af513c44790f50316495c44490072c72554c1dc91c9111a53fca088887008e57548878fe52d760bac45251c9ac720ebcaa9888f289e43d40c588ef2392495c44490071d3e34e47b194ff2cea5b44a088887008e3e0c849925b2af22294186841908b93a7e444809d2446221a69cc18b289e495c87a8889111658e4aa9948320593f7644894db2b8a3f7269ec2f505d642c2b18c2832c6158e6b1c888d289e504487a818b24ae22244479007205205b48495639911e513c87a818b11de495c444888b200e504480288992da24ddcb1c96211a7a34e4b3a8f691f2a21c4aa693eb113622946a29209212534f64478ee52d9640a47414d39914a223ca2790f5031623bc8e492571112401ca0890052da256ccb108cf3147a0634a45c899111e513c4459007193e40d4a048cff205247a444d8c2909523514741948b1122106c82a965501a23f9418d8d39011a34f474f888721124dac2c9814b271a4c2aa45c88b095252fc5d58ae7200e282c44794d71e6657a48df95a716622d0c8b28b4d20a24a6c9508bfd11324ddca6d95c52a5a40747388add22e23a5c9459523167e4e3c827929725022fd46058ee71e8a2dcc33a8587276934ae695936aa89f223c44e944f2c82044c0c58fd4a89f223ca2791c9291622144448f3d23d2226c254888aaaff0e34abf4f3d911e513ca45889d114a3cf41c688892c425914a05888c9e7b3cf47fd52bb913a0f2c22195f09e7b522c444888f289e4724452930d0836224444e90291102221479e92bb202a0be417a889b1c6659549f283cb1116111421e8da92196221cab3964b0b2659a4b6a9206a7cb4f94194832501a2570c4454e3391122274446902d227e3b9469e930726723a44b3485612de6144c2868eab21263e5c1438e9311321d7c7198849287136a644e82f527ca570cb2a8da92cd22384a7b96a89b53443c8fe5651864a0ca4aa395c322713cf64528f3d070a105c1ca9651063a40027ddc4a911154aee447944f2392522c44e8885257622347dd91e9113659b444488a5110236a487a816702ba3b3c44590291aa6221c6fb84d9200a59a4b62907a9aa7222cb36969d027604c475883f31aa6224420d820f22bd37de44c888b1da6226c9da888d1112221c26c86c3240e4c0487b8e0b1092212c40f8df71fda52d499c8e3725db3e5c97693370da6394c74954b591321c1ca5a8e209c6f222426c889d111e53e499c96690cee3a0caea8891018a069c8444da9a5762234447944f2392522c44291e91136222444e88a52c8a0f249e190632ca6226295dc88f289e4724a45888523d22274b10940a9f7759b4444888f289e4724a458885113a) (q (ReplayFast.packedGroup 6 0x598c985901928b63bf48b68fcaaac7440c7e891f71fee22428fbc88d2c8a22927e8c88b0c0a22744469103114a2224b20810d1fa21acc0c582011c66224477291f7213618f4ab191d4a207222c88188a5113a0bf480a9613114a227417e888905f2226c88184a3185228f417582f5202a221444091cb0c0a455c4468b3109b2164ca7c95c3297e4ce498091cd2c5259a42b186b30d4e156c426884b107e207c42496591bea5784a279005175656d4b32967111322244361968329423a5c57393b525da51c45058f332bd253248df95a716862aa474c92f515822b7c9458b3f253a4a4c940889d200a2ff444c95231e7e4a9c950938f206a327c8fe945101ae3a0c0588b4b2692413c9cb85ad1c224f6aa28c08d2ca5455e30291572206229444e82fd11120bac17a94512d8a52acaa994ff2ace40b4b798e32ad8b5144452842f2a3a5b12a28d103114a227417c90151f2e0a1c44c94512aa651bca8e8f92a957513c30288a5113a0bf444482f91136440c251930d295648a2a37c89d2d8a455ca3790051132440c45282f91f2e226c36192e928153e4e30288a5113a0bf444482f91136440c251944f1f2652ac44852e99132216442b848f25d15b168ab946f114a227417c82eb05ea47f40478f151a860354168940aa8df1814452889d05fa222417c889b2206128c1759015110a59a4194907b260e4c24a37900109b65b1444886871a3a485ab62cf15205a0674b625157a206229444e82fd11124054442966d111618148a291572cd20ca4a7c90012c4622328abd66d114a227417e888905f2226c88184a3110a18148ab94391122351c215944f2956599426c888ca873221444e88a522ae106c6a3515785fa2224302966d228a05ac0b395c322ae53f44464d47910a227488188a505fa2224302966d228a351c802889905f2226c36182eb05ea2204a1c9001072a0e6c93b9653111950e66a3966d1112226c25190151f2e0c9418e9439266e50540688ee51a6e4ca499c93211d220ecc1ca8e531be63aaca7e94371d26207c4464d47808e418c01694392001440e452889d05f2226c17e888905d60bd44428881110e011c8818d471d1a59b409a813120c604ec7dd888b0c0a4514b319001221a0c9418e8891282a44ba746cd472206221c02388a5113a0bac17a88851102222c7469407013a54fc78a951d0385501e4528891280e2eac20d8b75113a4014443804705f230a444d82fd147a222417582f5202a33fc64f888d1662438457392d2a80f0804a1550e1914a227417e888905d60bd4932941521c257541889329075a4b7498652d3910e44ec5a58f3f20964a8444c91e128e2282c79995e917fa40d48e5925b05760b447f295f719e63a9404695ef22e2474c06b928323f635047658ac120a6569c56f94b916864a2c9699051167e4a4c827928125224e449cb94e7280e40cca64944920723d2a746c8a5113a222c7c486051a8e440c44382f9113639c4746910d808e227445282eb2276223c3438f89200a226417c889b05fa2224446910d23c21854772926501ae3f9405891e72b5e20fcae04e8d914a22747c48605008e0bac89d888f05f20bd404e953f2956547478a510d913a2294175913b111e223430a868705fa222417a901526724c742868513107e207c7498eab1bca44347484f0b910e011c772926501ae3c2c6a08fe49a8f440c44388a5113a22046a38e8d1122222c452889d05fa22242b0901528da0be444d86051f1238ccaa396071dca134c4468f151c5252d4973818b0d563f549db4d47826a2234aa3888a9d1b2294445841b05fa22242b082eb05ea40543028e332a8e542c772888d1d1a3c541ee8d46a207221c80a88a5113a2204b348119063e440c066888b0c0a3e24aa3935b111a446c09a8f15296a224420d8e8d033a4cb4b62c3dd203d52d6452889d05f2226c17582fd1fde581c68ec88f1d5646ca881c89d114a2204445831f11c259a4443804705fa222417582f5202a18147c48e3320f64c24772911b01a64b544478687245622449968f5322060e841d190631d22441c6a18d411aca3bc69b58d271e1555c681f90e09f27229420d86051f264c34aa9889d1f1251dc76951f78c0a47dca27868726b638cc75b888523d255c41c490a91de2222444d91150c0a04dca0794aaaae3181471995711de23474a3b95149a3b52cc68e55718c0a3bc4772812f03865b3c81681a31fca18fc9329515215222228fbce331dca5ab444690d3113a47dc0978f1503464faca0551f7ad5a22341ee90d31146221444e91f70506502ab56ce331dca1814a8e85871f92223cb7296ad1112134493296cb1aee22748cec0d725aa496c8ce82d11132228c44092091f2a1f5c98a4e339c66229496e957111221814a5a86bd2d8a38cc92b95990b0e486aab8c605296a4d6c35e96c5113a046444088a72a1650aaaccc605296a1af49ad8e332d8a566444e88851102229c8f4940aab33221444088a7113a0464452860506da213416884151e0256642c39514ad8b228cb628eb711395666acc941c9c6722949eb8889111a1814a5a935b03161af444e81192d5238ccb068881110a22644538dab1faa5bc496f8891111e55c49c390d307ba0f7c95c94b31f6253f474a92432b2d4ae64449553228a0e34abf889b26ba559495c8e1aaae34f5c444888d1ff6) (ReplayFast.packedGroup 6 0x2a7c7ed8aa09cbb395c72e94c8a3932fcc8e456918d0e5a42775ceeb11195bce05196f2ac0b39c4b0255c98712572298ed31d1119401e3029006a03b4074449521ba4362232a76ce2529d94dde449868726ed3e1617c88a4a38f13f492d95e79dca579a862c8911b8e1a7a78ec88f1122069c78e55c1ab822232802d005113958c6b18889cac0b58144454f919f222222a95c7d32a5549be408926ea6533bac4464d7b9af622229ecd3d911115876b0e889ca8cb0b44a325209a412229aa6ed4dd1119448689088a2a03b181480e4fef9fde224a9e8d3d11145516672b94589ecf3d9c4455469a8d2228aaa2c6052a893f0e7e19640a3d3496c3b456c7a2365b1a7d7cfaf113957c6af8889ca0cf419c4494da7acd2369ab71d6e311254756aa991d4aabb55744515643a70e55627e4cfc911195b5eb6b88a4aaf3496cabc5381a7024f5aab1d0a911395486a908892a9db38a4a76525591460b5492a56dda35646fa8efd0f923bd44a608c9264ade33e54aa654fd85a24962a59cf5f1121380e9808e032675566eb34925b0a0a033aa1fd58d019d53b6a76943f11115c0e26897031111495e92d90c6a7db413c94f8b4d167646ac9f696f69d9302547bc4eb99e723ae4764564f914e4d9c99683e32c9d597644386cb2cb93eee449820926315876165961c9fa3223426894dca483350c9205103a20622947e88fbb224622741c68fdf21a6502a7ddcfbb24ae229491584191fa2440c44e8ffb1116181483d951525be490cb36858720593eee452925724563f44881889d110a434c7dd95f10506566a7ddc41b112254749eb888908520f7c1ee841708320c4422184492286490c800828306420c8c44d942b1f763c54a7281a30ac23a549ad90f529653eeeb368fbb026a53f493b90611116221c87a8eb12c09495e7e89103114a2274447925721a60f741ef96f122525b748a195f10506566a7e8d103114a22744428881111a222c7e895632c8638ccb3485612c1a22648f49329111e495cb148593110e44ec20c90c52c954ca6446888b1fa2590c71988a52652161c9c653299116590c881956326520ebca7b917aa6532274442888d2ac63f4444596431c66440cb34960d113247a496f93292be20ee4a7b917aa653221471985612cd24ca445251e9914a011c6a288871136164cb1491e8a6532234b22889d29ee4004a1b83212ae2221ab21c8852ac6062c7e8888b0c0a22744469103114a2204b219329238e3e149ad86871e1659149634f0b89b2221cb6584d11dca06340c388a5113a0ecc1d09063075e57c482a8311062e0c3478591071d220f6c6bf901f20a635746ad8d2aa20f034c6a191071a8234fc77888a89e171364b6584d11dca23841628fe501ae4874785953f015a5af49b54f85911a136444396cb09a23b940c6818711de2274b3485350a6e583493280d71132496c16282d11f0a56cc96394f70766418c9e995f12d76592c78583172c1e350c0568d411152415c693889b26d64784738915aa38f437c20d922b238e14949ad5329911a5b2c2688ee50c0a2274452911b2d9a41ec29a85250a6e583493280d71132496c16881cf1f0a4ca46f290df1a4137961d9889d111a181483d926505a2496cb0688992d96134477280d70a6a22946f28fe5016237da994c89d2be211448004f85aaa60e348a2935d234618f474793d31f0937de44688a5050637dc1dc889b265253dc82a91e11f2a4f4c8f386311ca93796756964b20320ee441884eb29ee37949a493150c62498ab21cfd1111a136444396cb09a2558c4458605113a440c4528881111e590c88d907b221e44ecb5d8419218b0c348625643910a2294446889d11163f44b65888f2c8a495c9c384d11dca558c0c5908922062204b21966924ca0b148ce5643a70e136444384df2d9613442668ee5031a061c477889d2b66590c96383b3072a0e6c83195f1061a3a0c47080d323b64b541ed8d7f1d2a0054829564391de227420c841b25763a0c4488283050e0eccb21889b11323e541f384a92aea1f5c99255639fa2222c302889d110a223445295632cd2238483d8e3322363b9426896cb09b2034c44391f7228a52cc7aa93c31132534c4479257016a4e1c99e8f070832105c20d92d52d3a22441ed8d7f0fae188474a91292d92414c21e8d5b002a3a846b24f07a3ee2274442888d29a6495c9c3933d111e3f444458605114a4514ab196691c66136444396cb11c2134477280d320f6446c8818881258e418c7838df7076258f40e981729e0f2274af883c30896059478354d3913a22147e8888d1116181445291f7228a4f0c5fe88991eaa52ccab196691c66134450584df09b241ec88d810f147a04645d5810b022e2cc479f9103206a33fc64f888129a61a1c91595e911222dd4a7b9055267a2b9c30b86530ca2403c32a89f31542412c8df8aa92542569c5a1905125264a049c892c707463ca476692f515822b7c9458b3f209e4a44a73909726660f0c8d3836d06ce33cc70d95bf22e250fc56c904d1bb94cce1d282831bee226cb1e84a908061f5c7f6933327a54b1e8008df7265947de44685871115558e445888d0b0e558c8818fd123ee4b1c446888f1ffa45d2963d5632206222c7e891f72c1a2264302889d111a229496393872c525ab499e96cb24ca36a429a861d24b60b44756964b1da6)))) (q (q (ReplayFast.packedGroup 6 0x33fc8af889917fa53048e891350fae221c50585c92386471c1ee83df2a3a0274a1993d701ae361c92d9541111228f47e393150d564f8c76795f7114e45c47ca889d193e4fac81593991e7a505cafd82f9050640d4aa695ed29f6350c0558eeb2bd22d2c8fd8ff71dae46ac8248e952aee435c95d8f4125062b049018b73185648146db95c52b4e4f84b7b904b167a4ac45f296f5168649fc94c90511d69471e45187d7270e2234980933d1dca4e2c8e38d871aee3f1c98a8f950cb62274904952ea2bf229487a8221043a3d9c0c5946111464e1c8af889b2dfa366474d93011dca3e1c166889c9d37366444d88a3270e0f741ef951d27c64f5c4448ecf09523b4cb3196db0fea1f0caa5923925ca22449b78e9b26e246ecb58842b22654dbe9b788909b33226c4519387283e0f741ef951d27c64f5c4448ecf0952158476996e90fea552cb6d87c325ca2244b0d936f914e106c7fb936f1b3244aab0dc89111121584b0d914920424dc2b6dc5cf2db643428afc8a50442227416692c09f0f033c7da94571f0e1722775c88d1dd60f748af51f3a3e6415aa30c8a5270e434ca0f908b1dca4cf4a308e592bca3ed406782d1113957962e485d12bca498c44c8e4b243551861e7938721a6507c8458ee5267a2234a308eb32cc6392c4438f791132530488085c9234e1f5ca928d33080235ee44e92c1222a226aa92d38721a6507c8458ee52a4a3b6c7e488911af612a444d889d05f20b4495f5101a1a6422c7729387283e392c4438f7911324e2c168889c9a6734cc4475461a8c2585e2e485d11cee585ab40c18b1ece087411090f5114a5a043f787eb22024e1ca2f90d32c9a422c446941f29963b94a30d4a91f6a221c0678f7908022264a6094f128c1517e88093872d021fc444d87eb0fde22940c58f67043a088487a88a3110a1f4caa0945f21b654cc86395e71e0a3cdc0d69562a2035a04b52889cad035a0444e55cba456223c1f583ed2b02224420d88a727764ee4ae395cb22015a067b388a5044243d4b4088850fa642bc9c395412bce54749eb88891da63bdc7c550af9ece229485783bd1ff55a061108f6703162294a39968121ea228c168963b1e1622648a784972b124e2c7da8887019e2234b14908324b93c2e1108f6703162294a39968111460b44b1d8f0b2bce4e1c1e09350a1070b44110809f208250527add1511f7a5052785c2211ece062c45294732d02228c168963b21ea434c9a88f0b06d20d7c7ad8097013a222491188869eb73d9ca3988a5044243d4a548da7019e221c27f8f5b2d52420c8928dc31da63a5409992189eb7222417e8f5aabcf507c9808ee51e16033ab1dd63b20da434ca0f95e721155a06b4092532962228c44c925105a241b4869941f21163b947bc888720d643a44444ef3a982173c44c91a7009e3bcaac4d4332961432686492faa15f0be47c490aeaddb227416696eca83f2234b819300a7cb4f944465241a4823a4283ad07511493d9e7b3941f11462294445966d043a088487a90bd111a4f5c2c4858b1112221ca3b938707be0f74ac4842b2b7240549eb888d1116027478a889d1f120be4175935d26124f8caa596e9229219cc89555b9a02a1acc2b185610ab6227404e8f892336563417c82eb1132033c44d91a3293a1f5cadc9194ab1342f444688a50442222ca0f818b27ae51dc1ef93870b12221c44488a321ea56243598561113a583404e958d1132369c76192fb21861f5c1dc8d8d28aa543aac4d0bd111a2294110888b283e51dc1ef8589110e162c451966d043a027478a92e7113a583444c95890d5622049f188a70506402cae7949b03325162ac4c8a30fae22749c3888d2dd25504ac491491d86539476e4f67a83e222c10e822121ea3d9c0c590bd111a51dc2c488870afa223473588a3114a4e1c1ee92d911361fb47be8fa11d624f8c9e28e752a8243444538f951cfe505ca1e8e952daa432a9f1d40b11394b6644688a507be17b4aa988a325b21aac440889d114e0a0c17c902b2d66402c6c08e9121be4f8c8c052d9914a22341ee83df0b12221c2be8e6b2aa6228cb3692d91d2e3a143f69583234e1f5c44c828107964b0444e958b056e4ca4ae391b32859560e9c39582a5b34e1c45187c32b053d9e85e888b0fe2226ca0f88a3110a2294110888d102e51dc9c39583aa824b02a0fc88b217a22348699476a65b229c996941f0836560aab1c7d31e16033caa0d25b2a8147562058fc69e173ed40b696809f0f17444438e4b24c5548610482012d375a6c0869520a19b3b6c07f90cd060e3e1a90dcf79110d5a6eb2088a52d364e1c90d93d72e063b94785889123aa558ab4dd3d724365c0c77288a51e162244b4d91d591160e3444d955320fa45148ea93611ece3c94866909b0bbe221c96c96891f42228ab4dc8a51122223c9eb8f0b1f925474ab1521ba436222c4528f0b27ae223cb14969b1136224430a91cd2a76193cab195532d224c4c83e96fd076e51cc85c91451ece3c942ef9159110e433c18280a511464c5caff90cd1f2a4f6476892d923ce3ea491281c32036138c4118e93026621a4ae488a6a437229478593d7111e224490d8deb2a8a35243589515113935269eb8891114a3524ab15545911e2244aa2888aa58f5c0c32755a5ae06569296ccec925b13c2e9eb85871115440e88188a69fb7) (ReplayFast.packedGroup 6 0x54749c3888b20fa52a482e969b20f2499a77dc8a5111641f477d90992d36392ca549079286149ceb2093671146043493994fd113949ce9b388a324e60b4444e5273a4e659ac8449641114a4d9c4518ee91116043483e9381217e4d441e891d7111e073477d90c3110e4e0c769955328a94e0e452938321f2226c1c68da2a3af22949b388a324e659049a883d127ae54749c390bf2cd6222c086907d1dd24e040e8969b23ae477c83c94311f223b9404a908527fa221a83cd3e5211949ce9b396411146222c086907d27ae469c1b691f8acd722749b388a3057e4224b20888b021a41f49c093d72cd62264a7e9273217e469c1b691f8a4e749cc6c58ee5012a49d44439079113559ae45182bf050e550c6c5966aa11322949b388a32c82222c086907d27ae4e047c7970325ba584444e5367a6ce590444e90892a42554c9eb888b0b0e044ca399312a6cf422476d95212aa63dfc9eb5089ac820434844559dab3a222a6c2cd8526cd42268448fdf2a42554c45293811116426c6e48ed2a13741f44455089aa42422484d93d71116161caa988a520fa4a24b14509b821a224a944cee52512426a844d5212aa64e1c45293d7111618142c3948925ba3b4c2a1909b021a4222a90d52111224964447889d2c82044c7e15259a2462294a9088910836229c92c888121be4f5c7fe922b10523f3444e96412df6044cac68f6711323b0c9d796152ab93f0e0ff9414a4b3224c08688932626229489195211122106c45393d71ffa3fec92c87d711325bec4525259a7ae56ec8ea92591f8622628ead25b23a9548645293d71ff654747fe93812a423f044475521aa423494302888aaa432294b20810d2a42229c9eb8ffb270258a4b818ffd288e4c4cb01888b21ea3e1c69b925b0816461c44c4d259a6e22643eb9641021a505410292132a42229c9eb88a51ff64e04b1497031ffa511c44086bd2a8214e406a80cf2136349405a8d311a9d34deb7d88a4aa430434a9094149e4b222c2c08f24a97f30ac3868c28acc35c0c85e96289b470bc46d150cd9dca5c0c06a51dfa3be43326cdd4531b363a428c4d5a511194686b81908aa72b425c773889b18524f049468c2128923d2495693952566328c59d8d292dee4adc56c8c1d15a22b3c8d08c0702ea05e48c48bf0a76710841c693b2add316242f68887268a027497396d8ace7223488f88c11ebd4bfe97f8888a00f401c4494f61913a48d47b095f0a83f4a2c7a78ae92b8a2b62a10c89905960dd4a1051a581a6238406b5047a08e2292a57d243295d46e656091ab25e94cee30f933aad533b4c7349010ab0b5c0c9eb88891dca133cac24ee9821a5052955d0f525c93b5676a888ca53f47fc9cc95e91d323ce47658add25162d148fd8ac115b25bdc5a0929d25264a048b292a7254240dc9028b3d253e4a44a738bf7252a425c75c92ab1faf47ec81b9205255e3f5c8d58b4ca143227408c82d1114e428477452399ade35cc047949ca82b505411654619f0a4bea837c18b20dd4e6e24b91f8a30b461408c94159ece4c42b53d0152d4d3d9e7b3888aaa834e1caa04d97a1a6422a798c6211e613ef60678ffb261a3ef46cb9414a18b43149cd8f1c9ecf3d9c10e822121ea062ca3092392d5246e4451888d114a4694a0f97032ce620748e696e92cc23fecaa3889cacc3554c1c48ed326c2552c6e4866d2cc1469645291a5111a228c7c38ee5239a52fc6bd8d369b930e342168dc89a6f3b4c846949527f6554cb00888f1ff64c3469b80b71b2e35f28d2c88d234a530444c82cd1139469692d91a5280a48dc88a889ca46f4c2cb319236a37348e47b3822121ea46e41df888d1f1e469c452889d05a24f7a8dcd0f504423d9c0c59461247222948dc906d26a24374b7d8898a0db0b4444e51b9914a22348dc9301283e3b9483682d1113941b67c39350a37322248dc8415113a41b42e48fb50b9e3b3c7fd930d1b2e445485482f51eb6498a8dcc2d11139528e15f83e508295aa691c888d28c2062c7b3822121ea5aa444e50a9914a551c7678ffaad531acc45291151da6598cb54955305a20b3415d82c521523fecb4b91511146226474888892466551c44d87d72ca60234a515115914a52dc88a91b911115aa64528ed3211a554c7da90a91ff62224b549547271148e691c88a4ad0350cc2e452639da6598c9318e69294548e691c94612d02062c7b3821d044243d444e950d1dde564c451968b2c21564e44e95931da6598c8468e691f6a4c348a89093111e48ac7d385cf108252549a05593913a564c7c48d7b11363ff421d8fa5058a0a0c443948b013a515cac59137aa7e44da777c89d1dde228c8e391351132557c76d8f89214e4f22aafd1691da64c2caaf8ffb261a59cc444964923165aa498496e9111e3b9433994b29ddf2274b4582d12c2241b46bd884d226a1724769955f1132140c27f88892d524ec291cd46103163d9c11090f524722274a86968b05a235ec20a908d1ff642a48a888891c2a158427f96a8a11b172493185d0a4733d9c110889d2a1a062ca3091c71146087487a969721523fec44d82f524663e24b7e96632db648e48d387c30fae50d4aeb908d24f222644438eef23364dbcb39961b2dd1471e9f1889d22bf0e34b4b5461ad022b9c0c4819103162adc7b3821d044243d49c39461114633cc4528e9f1e7e)) (q (ReplayFast.packedGroup 6 0x3bea869d5f52cda43f488d90d30d0e1a3c9158891205a3bec7779230abeb57d4302888aabeb57d4707888721fa446c82e90d31d9e5b8c453888b1a9e4c2c8928ec9202a22443399308abeb383c44390fd2bea0b44b3486a32d164b04844889b2d0235f444c82872bae4232707d0fd21a602747078f6f2292229c816813d2ad6487c88d8ecf203e4cb46ca831121324c34b558e912b965532707d0fd21a6383c44c8eef2a26572c9864e0f813a57d416890d311161814a608e0f113657e487e911b05a2434c97190232b9636e47744e0f911618149ef8ed3211a3b3c8b3909922a242a47da8e0f111d48c621d819f246143f687e8605111543f6445907b21a643f482096a527ae51dcaa995f505a22064b4590892d02220444c88a7050e5062b52d5532bea0b448698f672d4a51dca52968b11325a048445041a0f60b448698ee928ee5a2a87ed07b2bea0b4486990fd28ee3b4c76796812c433e248538898a1fb4224869907b28ee5a2aafad0d32bea440ca1455f5abea222c16890070c0a3f147c188871a9e434c2c490fcabeb229444586051f8a401c16890d306da1054afa962107d60fb4453904127ae4524ab492771df644fc921964522a157d6803888b0c0a3f14452900511320b447c188872582226c36190d306da10546a7888f2bea554c3fa96ab1e1e1af482e941d2df658547de95fd089a3ed48c988a7210e49bc2c19302abeb0b4444590070c0a3f147c19223110d464e8559193262d5a063eb9680aa270dac16a8ee8abc718148fc8fc52865437e86f88a4a50f226424486d52d7d471e44e9675238e222cac988a50c8619049c396a702323fec94391449f2f3e5c91a5287a1ea1814989558f914a5a9cac79360acf72094413967a9f4b471c9c386432cea222cac990071f4a2272b75c89121f25baaac9c8930c0a3d8a8e3c88b2cea471c44986052dc6229c9ad911b2b26228c3209387114a3bbcb55888f07ce4a1caf194172a2657d2b55d6ab1149471e452888b2b26228c8e382d11139471eac988a32cea190c9c39351113a5a9c89283b52469564e44588a52b262134b3a8643270e471c44e8fa5914a5a9ca5b8ffb2aa642e47e95593914a21349c391c711255abe6a78886a8b351647be529fa70e18ec8349255a5ce59ba835d06b24a94f969f29254a15342a492a5381a7024a7a7ebd3811fad531e92a9381298d46e69c091b8a843508492a5367a6ce5aba97fd36725fd3ae69c08eb8acbb597492a54a1a94249527e8cfd124a94e369c69254ab234d9cac853eda7024fb2894d12924a95916b2292549bdb4d9c6f64d459a8a4952aedd5db24a93b3e7679254aaff55fc92a546da6ce51b277bcef724a942769c0909ca96f52dc92a5575a6ce55d26d4cda924a95bd69c096f49fbb4e047ee9254acf359e492a4eefac8a495297ad38125e93ce69c08f38abd34e04af456f9a7025be279dd3811e7538ee9c08e3aaca7594c92a53cfa79e4952a07d40f24a95b2eb659254aacb4d9cab2532ba6564952813d367204d55ceab992549e8b4e047a2567bacf64952832d06524a940268049254ab0f561c92a5437a86e4952afbd5f724a9538e9b394e2aadb55b492a54dba9b64952a41d48324a951ae9b3946a9bd34d9c6f45487a90e4952a7fd4ff24a9360e9b38d829a9b4e046a65049a70241228fdd38123f541369c0904ca5874b0c92a5223a4464952853d0a724a9491e9239254a4cb499492a5217a42e495284fd367213d43768359254a28b451492a505fa0be4952847d367211d41168229254a033406492a4e219c42495299cd367267141b63bd9254a7bf12a492a4d7d894649526a7c4a124a934c62af9254a30f156492a4d378a8249527c3c4d324a9511e26f92549a4b14d492a56158ac64952b7dc55b24a949662b09254a513247c92a4dc9899a495284dc4db24a951ce2679254aa43136492a53fd8a2249527c8c52724a9477e29692549b47149492a50f98a264952875d36721d54c269b39308a60f4d9c9835069a0d2223285fc1cd217d5616ac2970307a62232a7cd36729f14c7692a93871126434c343889d111a4c7483d82d124c9475e92a888b0fe212a4769523fa6ce48fc92a5489a5ce522271ad2551db612a471a54fda06a22726d5c1191ece1a1c34788911b56229aacfc89d2472567aa18c1991edd401e92a90071116158430286bd2236417444e5007a4aa401c4454e4b911a44fc986955925ce07849a2509985ea0f7c7fd5267a4aa0b4489450799146431c881c88122055a6e44e811925813ebe2248faea0b758a48e193889b734eec9dc922b111e4b546dc905aa0bb0464a0a52cfa59e2262a54c11928295a7e92a965501a2430cb4f4d2da6ce495477292431a5a4ce2b4fd6532d3d522630a8f6ea0832274168918507da073406a904124854e0e92a966921aa499277dd0d3038559ae168943a9d93229420d930ca113434cb084ee9a1a610529c0d367147949569b38888ac17582c44e5395ab4e45945a1905120964a4c950928125164e4459f904f1ac24e529b3c8a526ce0bf444e4f538d1e3d4a9b4c20f26d149ce7d09532a7af224c3028f0ea7ff4ffc45156418c0a5b827e4cfc9111d4d9e452936711465904086888b27ae49cc44c836b24aa4e04774908905aa550c76488872cd64e1ca8e83d11df64e0ca4488a527ae) (q (ReplayFast.packedGroup 6 0xb44302948329fe221c0238ee52e064e0c933926501a65b8c9ad96c71b26229cac094f32c1e4f7c2c38ed2ac1f224420d8887008e226c14182f9220a57c4748960f1a8635049b590571b9e5a72a75c89d1116520ca7594211efd53ae44588a3113a2264302948329fe221ca759103059a3f1480396dea9d722744518899111618147728e33050e440c1668fc524b253aa73cce79224d502eafa88a32906471c445860529fe221ca059147013a5904a1f889ca817229444594831efe4f7c302858726c23b6cafa88a329fe221ca058f250bbe3e847778f8911393bbe2c386050b923bbc85288991f6a57d4451809d2a3a226c8e3889d050650fc87890b32be2220411f9055114e4bc4224843f2286530caa6540b9dde57d445191c70c0a2244a058ff9013a5904a1f889ca8173e2444e5483911a57d44519483113a2294a0582f9071a3fe49118890a28f57d488188a2a4472234afa88a32906220445388a5113a502c17c8885071a448c20c8ff916e6222c3029223110e0a0cae294db19e633fc8b89035193e2ccc57391032be24aec55b8449087e41745d591471db64f7c85990f1228651c411e95ef1b724e049ad92591415451e446888b0c0a488c443809d2bea228ca418881114e229444e940b05f20e34891841905064d7476985df2cda3c549739147111e48aca2c5147911a027444e82f92be20c448d95483a906222c3029147112222348039223110e0274afa88a3113a3f148cd88990fae3bdca1f958d1ed23ed4aec85df26ba4f7c44d92c111493bde9c3888d111651dc9c3888b0c0a488c4439007113a3f14afa88a31da6515c9ef8ef7113622949bb82f9111e483c8498d9d20e9451e446888b0c0a488c443809d228e35cc452937723ca223a6b9c88b0c0a488c44395f5114659b4a2b809d270e2274a1fd0071f8a50fa8a3c88d013a1814452888d26ee451c78a5483911a222c3029483111e4ddc4525483911618144469483200e488c4438047013a35cc7c194a72d6a446c44e94652b1a44ec7ca9387263e452490488a4a94f35cc44586052446221c803889d294e41726b9c88b0c0a3f1444e4d2da02a0bac6968d3ca6574cac99c4f818146023c9218d9d1f0135c64468d711ae659429bbd3771139458e8d392cea6ef4ddc80395f511463f148b18f0f1ece4174a3f889124923da486888992336221c913889b05f25bb2913d1a71116489c911547f911657d49bb947f2c1636ac44d93df25c936ae17c900aac17582c8b18f0f111657d49bb947f20ba36ac7e290df085607a472d8fcb26ae3e449ae96e92615396e44595f51146396c72c96cf1aa2226cb7688992aba3bf445395411f5d5b3e72c8f7cac17582c8b1cdab26ee1a3c343922b22c5582e7e295f526ee3c3c82e888b2c16229c100889128fe5b3caa995fd1ff65a5c7c4889b1ce21fd4a3356cf91165b3cb438ed311363e24141945d20e95b3ea3b888aa8ff228c3e1947eac17222cafa8f67200e3f1445193772aba20a444c90d12336469c443960b05f2226c9119227aaa61fc4913560b850e582a9bbd5f511464e1c8e3889d1b564ddc354905d11164454b678def05d62274afa88a3238e36ac9bb86a9200e41749c3888b222a5b3c6f782f91136405445388291ece3f147679643215639bc919906526164b149a092e71c1637b47b78fed210e3b943e18ef926724d1c44c8e511f6d4d069a08fc3212637c480d85d11b4656c2737d3872cda39bc834913f1c960724a314ecfa70e222ca3b8ece9bdf229c414938728f23fec85595531d9e4d74b368e6f258a41a489f81c926815b3e44e8fc5238e4e1cb678def1ff64b7c76792432d8537be44e95f526ee41741008891270e5b3c44591151ece36ac35488a3202a0be444d8e711bde554c73496990fe24c34a3384450f8620bc77c9347113238c43ac92171a5a5224a204defa38e4e1cafa88a31da637bcb3687c3105e40b49a38e311a594dde44e93872bea228c7878f7b26ee3f8c88d96ab22de554cabf83891d9e0bac17a935d225639bcaa5888a9b571af46d58f62a2c72274b349163113a229cb3495f51146592cb798f532b1a4bea7a9d00705ea3d4c06a831b2af258f28b1c8a72236401cafa88a3050e22647b48f9522c64444904831d06420c441d6924301aa10ec1ef8f529c3338648ae8e1f1c3a4d3270cce191c2d3d0e74c92f5206e48149578ee7254a3aecadb8c1f1e86514caf78d4cab27564c44e96692c9e57d44468da72706401c86a889b2ae6222c30291451b2e0b44067836d1eb610526d3c88b2b26401c86a889b0c0a593c9ef8ed30fea598c8a2889d05a259a4afa888d211a3ed46d396012baa3b941438d971132594ca61888f227659546ca9506ac9f222cafa85871119490630286bd24564c329dfd3b9277d3d4e88d92d5111e48ac7a99240ab27222c30286bd2236564c82e889ca1ab59a486a92c0aadf229c188956ea03f450c80f964e9adf223c6b790baadcb229cafa888d111e0f9cb729543282e2264a608ec7079e34ccb264ec7914e223c1f394171d8e4c5c92e91a706c649ec16496c903523a4420c8d951ed957d6afa889c9aa34f7c6a855f5abea229287ec5c923f259b481655f5abea43f404e88870b12222a87ed5f52cda43f488d82d121a6223c91888910d165604774941724f6065c77d5231832a) (ReplayFast.packedGroup 6 0x4d6a871cb3115ce2adc44e82bb2bee4e64af48f412b4e2d0c81a82cd1132223444582d111461f5c8fc849514164744443858729822ff4470925b19ba3cfc64f9553261638448719387267a4c549ff8f310cb63e5491b9215111e2d34757945b2466535c828958b2d763a6494d92d52bde3ce495091fb157e480c56f8f4f2dee2cfc59d904f25664a5ca9c92992502512475e93911b4a56b48d893692df1438e44e82bb11160b4445182cd11324744443888d0b0e53043eb88e124b6554c81490e324c64cf498a865b1d06223a931d553113a40a444585871132498ca60559591462204453888b0c0a4744443903b111a161ca6087d72dfe520c44e95532b2a598c9858e051fea4e1c86790292a353fd6445888d0b0e2274aa9933d262a4ffc32d9237242a223ca2d958b227956567b388a31102229c445948310322274aa993df1f12226c14195951fe95bee445903b111a161c44e94832aa61814ac988a32df64f5c7b393af0b9e5b6c92d9541284a501488a9236adb7222c81d888d0b0e181444e95931146520caa996fb27ae3d9c9d785cf23f21af47e29007258235ec44d96db22ce4e1c447969f2c02541c6ca92d4adf7446cb7d94a911395bee67f959319e6228c8038a0b113a222c3028fc5207622342c38b31193e520c5738bab1ec65becb0a94652582226c9ef87f10fea1fb48468fb52b1a4054175947122c2223c5a5868f0d0e4feca6188a722e22dd43e190352836531a8b0c88b111a161c9da8e1327be423445180cf1dca45ec8e691612672207c6f686571c1652544488f1d290e377c8628e970b9e18bca028e7b1d0216a49d493ab115614843c08e29232e47a43708ea2ab1b222c2c3889d1f8a4b0444d93df1146554c97d94351ffa5b6aa32d11b2b26228c445903b111a161c44e94832aa6181492d94652b1a0b34a1294051f2a21049c388990b9e474491b865f110e3b6c9ef8d251f12223c44d91cd05064efc79890f125aa08f4a47503b913a520caa9888b0c0a57d445188a520764f8c80393771ec63c3c4478fc52c960a1c14194351132226c8e887ed110e027497c93bb28ca0c94aec9123277237c29ddc8a52472527469e95e3a772448a97cc88b0c0a57d445191d1110e02747e288a526ee223ca41955307be0bd416292f920aa578cb408241277654247b98f7cac97229444e964b05ea0b1497d564ba236401c452889d2c96229c3459149112236b4ac682bb270e59d48a894ae9b5b223c91c8d2328aa36b2b25c88f113a592cacf91fd2de251929f1c8a52bea228c44e94832aa6222c302881927c6220414182f9114e448c73583cb234e3fe42c491d10b922264af895d728460d94224843f1b7241ea7fcc88b2906554cafa88a3113a22949f182f91ff22244ae294db1102229c891841916e640d467f8cf3103245c4141903b1756327c55b860515ce4f147f78a0b2be251c422491432bde4c3c9c0868716664d6c2c3938c9fdf4f1444e95f527c60a0ca419553103239ac1e3888b1146229417c8ff9112222044539123083240ec30292591fde5b346c2930fabe210fcaa64d85914e22748a18e911b0a4c3a9e2c887113a57d49f188a505f20f7c054823b25f139aea4195532bea228c44e88a527c60be48918881114e0a0c22195f0a0772294afa88a3113a520caa98f67207620649f1888105060be445395952be140ee44e95f51146520caa98f67275e22944458605200e4ddc08c888f20763f54ad486a9114e39ac2e48df122a25154b74d38723a939ae44895f52906222c735857d28ee5ba49c388672789520e44e88a51116520c7bf93df11360e34a0593872d2d50a64269592a9ff4f7c44d8f89071a429a848c8990462012413f82cd2121502ea05888b0c0a520ca7f88871efe3c0c76d93df1dca226ca148899046254d402492f31aaa227413f82cd1dea40346d78db71d2a37147c488a4a8532274a4194291efe502c4458f0323be28949ef889b1a4a511c2c3933d0c0a4d8476d92c314162adc59894ff110e0a0ca6688a319e659043eb88a5071a3e2487890b3047a08fca0093232a962b3c67f969b110a22048b88c9f2be2229c965914328e257bc71796b3227a3f244484e2f95ce2eac7178b7527015a6eac6969b1ec553364459483285218142c394c1114a222ca418f7f28163c0c69293df11360a0c2c3933d1db61814a7f8887071a3e2485992bf85a2226c1418f31257e48d498796c720f65b8c9658651114e223ca6683e72a5d50a644e94291146440ca7555b7a3f62b9c44592032dee2cec95992ad28922fccadb92a5255e481481b90491cba506aa75c88b0c0a520ca759429114659aca7f88872c8251848f0889b1f0a3d1c4524e03a032380a7a3cfc511360a0c907925b218e469c15d8f691f2a221c1c68f472296562c1e58f67030e06346b38fe521c63c3caae88a7062e418c8f9555daaba44c28f0c88b0c0a520c9ef85871da551864459429114618147e294eb1ed2401ca4194ff110e5904a30889b27be4784452935d1c02364c74b91d91062209c73c4d93904a20bc73cc8a7111e40fc89c51d991364f7c74791a3202a41b497d901923b238cab35cfc51ed2228c44587d12cd6518444d93df0e5239e440d546185065182a14d429114946f61f18361237950a644e940b11163c044459593220650a41e8836d237a))))) (q (q (q (ReplayFast.packedGroup 6 0x59a44469655200a44ec74180d11132221c92d8fe50b261b0c7528d3b239a4c2c87b91991c16377c33b8f191fda4e9ca80862f1e3959fea41955321fd443e445888d1b46161c8e64da39ec6227444688a52b26401ca418e69270e40ecaa98ee52a4218f46d186372d96221c887888f2cfe3fec17c82f511363a2c447888b0c0a3494985903b2d963b9444e9669200e566c802926501ae4874a9f88991fca02c4a809215202249e49a1911b26d53a2eb3495931146401c915938d114e3a2c06b567f914a0bacb3f510f913a59a4452910f1d0634f4b3fd67f20a93d8e4529007270e2234445903b2906554c3028e331ec61af4a9096cb2482221c447889d227a4ee417594f6adf7164ca909300a0772294445903b111a161c64f889d2906554c30296fb05ea42cc846930b202637a4709828705122264b298ab71116181444685872cc6520c3fa94c922f2423444c8497141653c444794d71e6657a45548abf15be2d34a60923717fa33fc3f88fb526160b1417a8d6d16622b9c04f913d019e2eacb34810b20f60c8cb718c8f2a564e1c1e8924f267a4ffc4518cf30cda3edc8b8889116ea4e52a95d4832aa63fea709c88b0c0a40eca419553113a5bec17a90b320261fd416292fb246a59a483d96e31ff6229c445888d0b0e4c2c7099663270e0f441ed924f267a228ca95954b1c1619b49fd90c51e3a378431693a30bcd37a6aa9889d05ea42cc162888d0b0e0a0c38692c1246a59a483d96e3260e37a4a7c93091c263b944438dfb0ce608ec779902f1c0a459c9c390c52679404e4458605207622342c394832aa62274b7d82f521664c2c8469663058a226c14192c1246a59a47e2907b2dc62064809888721ba4e1caa350139c26226c16282f5111a161c04f823b1de6404c8178e051baa228c9c383db2006493c99e888f0cda431478e8de10c5a4e7c9d093a32a22179c72b95bd236216ba859cedb1a9e4f7c443889b050642ca882d30b23a319dc87556fb911640ec4468587113a520caa986052df620648e891051ece04643598d7b2582598c846889b1f6a1fd4a5288a311024ebc45393fb2a6640fc44792d51b52082480b8f31239952963fa8fb5113a04642c39553294a2264b298919092e53c49c5905b111e5a9ca5e8dd1227944168e894832df62064445903b111a161c44e95530c0a2eac88294711db6353c9ef94ff1f12221c44d889905064b0486a94c121e25b1c83d96e3047a229c95d9387257e593295dd5f12906554ca5e92bb087e36e2a38cbab220a4744a4196fb111640ec4468587113a554c302908d1f6a51c4960889b0fea46849ad925925ba4dec447960125aa59546ca8ec2a6f74fec8d3885726f54b7696e8ee5019d468644591d10c0a40ec4468587211a3ed488291a1250a4e1c8045285adf64684353888b29064744302903b111a161c8468fb5113a4a14b538ee5019d4a1649688a7207e446c76194bd250a10fc9158d6ea343222c81d888d0b0e4682a38cbab220a222c81d888d0b0e1814b3496e328e2282c8d0d1a1215151c644e88a7206a222c302903b111a161c985907b1c26045c08596c72cd24414a4196fb19fe20645988c9f2aa62b9ca3883cf2c9a382c807866d1bfa22445ba89f32ade472c8358cf52dca45c432885cf2982398caf994c6a0d740ec9c3906b110e222c44685872c9a5bec44e94832aa6181442b84030b9e4824a979167257d51c644e88a71116181483d811702164414a4196fb2aa640a4a388ffb2397227445390352396222c30296c72cd240ec44685872616598ca418cff103233745988c9f156e2b9c80a82f924665a9c18f94f9261230a4a649447265a19cc1d083a311222dd479494a108363db41f3888f16964feca61885711322ffc67a8e3b23a54416a4196fb2076222c4468587113a554c30288a31102229c882930b1c22378cb34907b2a8e405498486731d922242aa3d4832aa63fea854c88b207622342c3889d0c0a42a26f1ce11220a520cb7d8cff19e62064451888122e2474481d888d193e227444592c11136378caa396ff2ddd378e5988ae7156e222c302888d0b0e598ca4187f5299222044539553211a3ed481a8a0b201221249fd8ec91fb940264458f031dca033a708c88b0c0a40ec4468587220a42347da94832df633fc6798819114622048b891d1193e227455b938725ba4b0c835924f267a3b94a238a0b292a173c6ea80cf111618144468587261638447059663114e40d45988f3f29062b9cb3496c720f6400c807866d1bfa223c862889116ea3c744f990091bc2378c6fd94a1209618b4af493091d324a849ce93a51e8252fc79c8f1b2b4e2afc7978b4315be47ec828928b24064a4c59f96f72502413c59d92912566539ca9c909717ee512494a928d2b6e30543fa8e4d1e3d441644e96fb114622044539035290633fc679881922e24744445903b111a161c5988c9f156e554c3028ae71a9e4f7c2f794ff1f12226c568889905064b0488296ff2be241eca388a0b0622450cafb95ef27022dd45b996970ce249c28e8d4832df633fc40c888b207622342c38b31193e227455b95530c0a2b9c92d82cd05a2238415d8899114633ccafb91d12dfe22044438a0b114e472c8b89641206a474caca8bab21c64f7c2f7889b15a24facaf695ef27022dd45b99697270e4b7499e8d250ce2) (ReplayFast.packedGroup 6 0x38d444881ff24924d22789c88b0b12221c8b18dcb113554667da80492a3217426e5d0f50f86372c71a88912492484c4458dbd03fe4d2410d88a50fae22648d3889d1e2650d49a98d232baa362446f924301b138d644593df25c9372ea418892a2c71f5c8b150eda906224a73bce770ba13f6e5508a9f1fb643b29aad1a70f861f1444c88a305964d42a9ad213249207fc7704edb9a9e221c9ef889b1db61f5c44c809d2a6a04f411887d30502469c8a283cb26aa372c71a52d19cee2292732c8a51cef39dc6de88a31cca1f3c44c85bb0b6a16f42df91a705aa4d441e9888d1e06548444392d111364f7c8464e779b7a228c73b85bf0b7616d42de91a72c9a584444e564da906224c1e983cf111a5934b0b8eb3207a223c10483e71a6540f6a4183d3111a5934449865b0cb240f48c2889c9cef229c73b941b1b7a33d445185bf156e16ec2da85bd15ce520c8ff8893175a45947f98d4f27be221c44d8c2b258e4e1c1e9908b1d3e59341e783d12586493c4468ee523be511c5a1903b2c2e5364a688a0b144a53f482896f527324a6c94b95e925424a045548abf15b25bdc59d92b32532539c5fb92951c0e4d84b338e8f16ea3054956944919fe3a1c64f928c9d0f33d479191d311463cac96887d519b9381e81d8e0725864f7c6158f232aa643cc7438cdd19fe30548e98f2b2a72223c7e08b75255a327caf5553994164f7c615889b1a9e221ca6b8e9925ea54e4a24928d193a0b4408c8f89050649d4965949c9cc3398474391551b3d4b1e6de88a3234e4d44168889ca95b3a44ae394ac9fe716ec2da85bd0b7e4232a6cd1ab29b136f63eb88990b7616d42de85bf113a2294a7f908c9c6b1f5c44c8d4f110e4f7c44d8231009238d46de8ff29f4b18547d292c6ab4b569444653f79922323c187889ca9fb53f49fb88a6a367571c8d954d9a9b2223a81dcb4d0cba2d2a6a2c047227543062c490c0a9072294a4195531a8a227481d889b270e5a5a81dc88b2076368c8a3889d200e0464b349066a00f520c44e8d45270e554c8a894831a8a4e1caa98ffb111640ec6d19147200e57d48028899114618149bb888f113a4f7ca4187ed23061f046f890931a8a471c9c382f51eee496c7189239293a34b477288912b6259b488f5183a12637c40239183110e222c9c98fed1c1a4ed27e2cc8f28a60c6c91c4d45911640ec6d19147200e18146a28899113a3f148024d45911618146d1903b228e4ddc80395f51146520caa98d451ed2226c44e90791f8a0be414192c121924004af88d812a8258c4b1f88a71ece3c3c7c091491b9a3c527b4d483111640ec6d191472bea3da47ca860526ee223c8039553113a446c1ef8f9d11225814443809d008e50fa7cec88b2076368c8a386051f8a4ddc44794832aa63e747e196332bc63c3ab02c89d1f8a222c9ef8f691146581473a882524b61d7c453923928aa34b496f8e90a237222c81d8da3228e181444e8fc527be3514afa8f6926ee223c451911b27ae3d9cad494d51faa224444388a7104a581288dc88b2076368c8a390072bea2274a4193df1f2a18149bb888f1146554c88d954d2bc6424c02388871ff6405417a8d3d2c663b94448947d1a59578e17595e29a8b222c3028da32076451c9bb888f200e520caa9951d113a41e47e2889b1a8a45448495079911640ec6d191472bea3da47ca860526ee401c4519483113a3f1417c82832582432492d963120f2229cb1f8f672da24074aa6889127663f926d1c88b2076520c30288a51b463adcac996fb110e44848818e0b11363d1caa9889906e241bc967881724ad382e445903b1d6e448488190071ece368cb7d8887114a564ca4195530c0a1fc43fa87ed1c16227408c93c31dfa2262705c88d1116160499e8e0b27693bf67b480471dfa3a5c863925b1b254486445903b111a368cb7d8887008e229475b95932906181444e9121200e3c3c7e2911b236a223c80288991ed23e547a387f50fda44ec7569209104a209c7018e96adf75bec4464f47913a226c1418fc505f243249608887008e3d1a8daceb71116181444e903b22423f1445295931b4650dc4438047236a226c17c92c12c1a50ec7a38898a36b40ec44588a51d6e564c8908da3290646d4ae051219d6e440c81d55c18fea1fb4ae05593a206564a75bcda3114a2234445903b0c0a228cac9836d1d6e223c44e82d12242229c496907b0b0e4f9275bc88b2076223445288a31d6e564c3598e3324ce227275bc88b2076368c451888d0c0a3adcb7193831e013ade5d5888b2076368c4518605113a3adc98e8f0316ea229c81d88a306da222c168912116962cc457391bd114a3adc1e788912b7e47fc5a1905125264a0479f904b254256841e895f7273257a4b6e8add25162cfc827929129ce2fdc94a903519fe33d4a419593103245c46d19437110e011c44686051dca5c0ca23938301a6282ca4c950b1d323ce48dc8ad92dee2cec95992ad2892327cb0792a90fea532484e95ef2c6a407a6d1d03b270e368c75b889c9b47368c881903a9b47520c9c395531ff6368c7b1889d2cd2223445295931146207c80394831cd2222c81d8605202a570c7c482f92672226c752888f221e59fc30b86150c66437c7bd922b271a3fb4448930b299e42aca15882f1c8639ec0f2912c9d4b227417c889b202a222c7c4933905d6)) (q (ReplayFast.packedGroup 6 0x4ce433b864e9fa35c0c7e893391d2e1b4c90b567ba9b64e64af494d714163a6479c8b732b8a2cc49568eb9156e50246a292f5110e2b04ab68b4d27c159f6413967d2cf55aceb5995411d92222c2c39085114a0b447dc9483114658e46ba8ed5111e54bc7fd8ffd23aa5544453552f85a2228c7dc9085114a222c2c38ec92a825acc6ba8ed5111e56acb1c82eb059a54ba76ac88b1f823b5487f8f891ff958e608c90849aeb520c7e956b3aa82222c842925b05a23ee445188912d66229c7e39387103a3ff4a5b83271f86223c6ba90ffa1ea062c9fd56b3914a228c92d841b2dae5acc10090ff23aa0c6cb1c9314aa833b244458587210a229492d82d11f72520c45195532afe42e4aa0938723aa4c5499e88a71fbe523498c5541914a4214abf95532172520caa0889120be185444794dd1fda229aa6ed25b05a23ee48429483175a55045b98ec91662222c448905f0c2a2294a6e83850712223c7ed957f2aa6541433686770cf2187c1c6889b0b0e451430390b919ba33fc67988a31f8e207440f86372cee5344a7e908f2672388464f8fed21022b9c44595c529b64e64af491bf15ba4a2c59f8c2911363c8cb4791d31e563cfc573888b2b8a47fc5a192a725422d34828929325024a54827929129ce425c77394db24b60b345fe92871e8a56748c38a0aa0bf0b448429483175a2dcc7648b311e7e2b9c44588912b8a47fc5a192a72542536c9cc95e9114a5374abf95532a0a175c1c68c29113642e41c48cdd0b0e33fc67988a3267a417c903881d103e5c0c6e494d9208659dc50594fd237e2aa4b1a82cd058a2b748c8889917fa4a2c97a9523167e2b049c7929d27da2b6494992912dee4a04a738b3b212e3b9c99394d1193e51a479191d31e5653a47a2944929324ab48269205256151a6168925b28d2520c4518fed10de478a993c2d1210a520c5d68b731d922cc444588912b8a536c9cc95e9114a53741c488a30b0e4cf440e94d91552417cabf90432c6a464457391bf15ba4a2c59f93ed2522539c8ff8b43253a4a4c94082cd17fa3cfc95392a12aa659dc44c9523271e4bd4560838d1852226c8a286030c0e42e467f8cf3114e3fb44478b4b23c64f8434a9449264d3f7e30a888f041252a26bad4831fa55506842925b05a23ee4aa088a71f8e35d47ef95f303d252a2af9c2d119e633fc79191d329ba33744528389114e228c92d8fb91f8e2074a688f2b111657cca6c881f210a0e34614889b0b0e451430186071d922cc4573948316ea51e490397031b9253f408c82bb058a3f0cafb8c9f1e7551e6452908505a2496c7dc88a71f8e35d4a3c8cf319fe3c8c8e994dd19ba0e24451881d29a23cac44595f329b255fcaa995052a96207c1c68587228a180c30390b91d922b9ca418f310c6e0b145ba8c2911365004a508ddf20da327c6e391ed204e4dc26e3c8a71662371c92481ff111e411479d96190b4616949628f9b1aa64d3279dcb4b111e2eb48ff8b43273257a48df8add25162cfc94e92932502282c7cc8ab71e75377e44d925b26724c1c6ef96791bf247b44478dc7249238648d488ab2692376c6e982cd2d7d35d645283892afe222caa9950505a2228c40e954b103e421480a8327085a35d48e781ff111e54d430a932aaa6b421445295532afe0c9c8e790152a0a0e3416888a32a6a5a147f3532b9e6218dc9955541a10a2294abf9553083608047ef8327239d3b264459085114a520ca8e94b71d92554c85c8fd29d930b4492d8fb9238e3f1c45388a52a3a222ca5b94832d2e3fec764889b064e2244a70888f27a24aac7e954dd9116161c452860929ba475c44d95412a3a5a5aaa0d08505a2228caa0887f114e229487994dd2d6622449048615111618242c38fb91f823b54b3291892ada4e1c41f94f71dca221c81490df1fca470cb33913d0b4a4cfc05891a4a413421416888a32a8221fc45394dd111618247dc888f24124e1ca27902923f20b3408c952f9fca4b5c44c520985a2228caa0887f114e42144478209111622947dc925b262a3e54904952ea9bb222c3048587228a2292a97c2d124b63ee498a8f950b0e0aec162952eaa832294879888b0c12161c8a29540a1e7222c17c8f89113642de3f890b6aa830b447dc88a32a823feab33c891238e222c30485872d52599c87994dd0c3a477c6928d3728d54216a4188929f730b4445187d7059a226276fd4ff26163b7ca825549a38e193aa60d01526713e467c893569f5b4e442c38fc3282a223c6e38201114e520c1118feb2c063eb4a6085d1234e2264a7f954911460b449a85549aa9241626c8c0d1019e161c6c8889b05063ee26c8d39127be3b4a7f5d55322ce5a5c44d56a19dca5c0c0675389911a161c98092c327114e4687a860504454a5694a93912d422fd26e5c20929513dae90b90ea9fdb224c08c910aa2c7470c7da8e650ba14b6e772809d1e275abc8754e09a1ea55f47695575a7be55d2a5cd4b91c1143b63eb889921da0b3444e50eda1ea1f5c44c90ed0316222c6de951924261f0c789888d0b0e174496d888722c6226c71a93df11223fb40ff92491ed54b6e445905f1a9e5252789c7cd0fae1f0c8d390f50316086c4458dbd1e26174496d88871a9e122c06880cf011e028c6e5889b1fd6364474890852022224296dc88b1b7a484c3eb88990f86458c96d889b09e6) (q (ReplayFast.packedGroup 6 0x4dd69ba858702320b4488a96fb2602221cb50939128ad4dd6a418892a7a3520c5d64e29ad662234a41889311c238a498990f524b64e1c1e994e1111e4f449ba88911c6a226c1c6828305f2444ca0a5313a9064c4a714ce292d662232846d08d1da64c2cb5185d720b2173a714d48311262384a9d82d111464454989941520fa51dca8a8e29058a0aec87695ab22fa3ed47f29243226d45f6175917c9c5344d41668898a7834924a0a5565ac72576cab25139a9063f4aab2d3df2ac955d6aba889ca1cf17b43369206a1f343e445252d79f6a4b5c8739138a1f3227487c93c11c52226c08c96b3258155d6b5992c0a4170be490550f9a906224a9e0c8a5111a222c9e0889121f255d41e99483112638a444d8ead071a3f0cb578199032e3d7c45393c707ce528c7a84f5f911a222caba83d32782224487c9483112638a444d838d1f865abc97396eb242652a444e53c786c60d6474a88a707ce08249e34fc3a02a44929e0d575111a0f4ca41889311164f047e18f5f110e59a47728d4f223e393c983511f911a222ca4188932aea0f4c88f8f5f1f8659a47895575a90655d4448889303fe52a444e5561a90655844494e778b1242b42458e76aaeb55d445256af911a3dbc89f8ee511825abc99c5575a906224c714889b1d5a55d444e949302323f949605575913a222caba88a710d243e4a4188931d0659a47e1969326ae177c2eb8e291136228c7d09669270e229c45191d525813a0e4469483112655d4453886921f23a0ca26921320b93a0e446888b21f23a0c8758d4f110e44f409a92db1e2944f6a418fd31d0643d4446888b21f243ac6a788871c52226c17c94831126228c04e81191e2a5b64b768899226a223444590eb1a9e221c714889b05f23ab4a418893227a00a4a8682832b213a0e4469483175a2ccc573888b2b8a47fc5a18f3f1d062dcc95392a11c52226c17c88931d5a0f7c8f795751e46229c87c8cf3185653b49cc95e91c5a3894a7e8ee51dc63c54abe888725fe427caa88a0b1c9a08141038c9f1fa6046474c8cff182a42c484996ed1e7250248e981671a6a2ff47658adf283e2adc75c8b3f27da4a64956929d252e3afca739449252a425c8e4928d184230747a492b7050634a49078ca31d8a328490092b518323aec60192a517da3f5c5f28f271d82347c6b4801f11513b8e4469483112655d4453886921f25134909905caafb3b94714889b05f222341ee888b1e2a04ccabe90f50c120a0c1c68ee2aafb2234a4188931dca3c5409a957d1c52226c17c83df270e55d4453888b11463ab47048ed32cc64c2caa985d71f423f1c89e94a902324b5401f80290042009c1028207216243c485193731a5e58ba704c88d2906224c7728f15026a55f444588a31d5a382489e8edb1f6a1722704c8a3226a53fc44c4e83a906224c0ff905caaa3520c4499367a9522272789cee511823c4aabad48311265744a704d4587be06640d690b09c532274a4188931c5238b4710888b27be3514aba889126ce59a47e15575a1f24ce26a2d4831126351444881ff295135167728cff114a3514a41889311164f7c7128e291c5a43e4aba96691fa65544b4990f5114e3c8c4348e83111a513478a957d1c123dbc6d891d70fea0f4ca688cdd2d713a0e44594831c5238b471295752cd258e4aa888a71126537cb4996eb1fa643d47568ee51d063ed49ef96cb0c6242326a2c89d1a8a0a0c9518d751a8a229444e82f92d6648d26bacd45114a227417c8d75254607fc44890f90412229c43492131c5238b47108e25111a5134445828327be55d4b0493392cd255f47b096870e064cd2951d48311253fa60248fe9254535d66ba9483112535d682e889cac7343e4b1c4d459a8a222a872c1cd21c946ce8d9888c9a8b3514a418892a78322341e996729a8b351487c889103fe52a444e4d459a8a227275ccab71d71502655f8ac1156e502497a4d45a90635127e3c5c909fa3f1ab1cd3df1c5238b47108e252c7255d26a2cd4527be38a47168e212672224c446811929be2244a7694d71c5238b471295752512282c74c8ead21262eb4449811929be2dcc57388912b8a2ccca7693992bd23ce47658add25162cfc9f6929129ce3cfc8ff8b43254e4a8494e929325024a547128e2d18524f04a7e8c9f251a51249568eb9156e05b47e94d45a7be38a47168e211d5a4c2499c96691dca5c0ca9088871a8a5acc0678fb51aea224c5d691151f86224461493c115ce53b49cc95e92cd23ab44438d45156e3d04ad38a0b29ae3a6479c8abf15be4a2c5a28b31167e4a74ae293ed252e4a0475c929929ce459494d92a1252a38b471294fd2cf6512464f928c9aeb161c3028fb8ac734a2499c4fd187a6228a92cd66924b24c4aa60d4831fa62272aa4c6152a92599290bc7610eb64e1490b94c0ad47554c8b396a29d4f54847535061911a5c0ca9693df0b0e125c90390612d7e187c74b8fd10da63882b54ce5f0b025aa27dcc5d125a247e288ad48302323f4c452951d1116471ca5b90b91f5a4452842d2d10ba13b263b092169dbf2afc56f543582324bea88ac8912d6644548d3888b0b0e2294a8e935126aa1f5c3e994350f9a22647e58edea22b520c88a5541914a222c8a2930b1ff619dca60511582322244b59888b0b0e2294a8e8fd32a1a445483e8ffb2b764c2c80a8fb52d42) (ReplayFast.packedGroup 6 0x4332a1ad483286a43d47e9543591164d7ca1a9637114e52dc452881f103a471c2c38d392022598c9ea87c3104a496ca7a90f92dda3a4c7db889b113a1d6cae888992d3e5832a1ac8a526be22747c493df11360a0cb599434ac6f161c9af94b7103e471c69c963724b6213c8948e931f6e22743ad95d11132497c14395d4a2534d7cb1b884f24b62294a5b881d21f2223caa4889d225204646bd93faac6f52dc9ea881d2c6e226c452920b11395bb669c889d05f25bb269ccdc91a715bb69af8fb72ba25bb444c53d58f8652dc9ea881f26ea4d1c9039503105a187c83954b7a70e22442c394b72dae41dcaa9889b27be3b4aa5bd35f1122161c45293d526ea52dc8a2889d217a4ebc7539249268d52dea41935f270e224444e8587114a4f548a294b7217a45a4b218ea7242648ec71e923f2cd2088a753d48326314f569af93d5113a229485e94831fa622729eac8a527aa3a9c44d53d5913a212c424881d27be4f54b548e970b0e4ed476992072d6618dc30f91050cee59a499c90151c421c1c38492fb050e5a3444c4ea7a6be227417c82832d6648d2903d35f238e161c90397031d4e221c3e1889d02325acc8e15491a6ea5242936c13d24d93a26679937519e9549e34b95269dbf4d7c5999115166143eea418baca6bf520c44951c39dca18f48e180cea25344a4714888aa3a3554cabf91d126bd59f644688911052209c44790f92cfa3a4c80c859521f546ae772970301ad41ce839888ea0a33d04ad38b4320a24a745a68b3f23564a2c5548edea17b222c85e90f5228a062cb5991151d1248cc7fd9387023250dc443916327113a2644596b31d1242e49ef8f8911360a0c91a4e89911642f487a96b31d124ed4985889b1f120a0c91a4e89911617bc74490f5031642f444894c311325acc88a94830232537c447922f21fe3ed4b5090bd239a58a4a4a8efea987530c44781ff29513e3685e818b21ea3e3408c888b15ce5acca4192cd113630a4b2993df2dfa430cb318ed30fea43fca64888f2caa537c05b8f9711224044b7088a319ea4f4496b8fe90b9e4b5474091dd29724baa9e8d3d116e62d3488a8b31156e45e4ad38b4320a24a4c9408f8d14162244a6d95c52dea4a44a739097111e535c79995e915522afc9f094492392308c7a48f3f20964a8494a8ee70bae1fc466e87f519fe0464b5993f7193e40fc8508e6123e15b8644590bd259a226c9ef90f51da61fd408c90ff111e062c7c696b32ca6430cb2a91452dc2416c89d8dd120a94b3608c96b3258139868aa8ab71e5639847ee92cd14154dd69ba889cad5f4b9c33b96aea0e743e47495375911622949ba888d2906224c8398fd3230a0464a9d90ed07a651dc9098d5f21ea0b44b4085c92d162264b008fb5082a0a1c0e693531c2a37041758337208e3c5a839d073114e4dd444688a52906224ca14925921ea59a498896931a62461c1e9953b1cee221cb3792e71f1e2244b3993c1033a07844478dd92806450497184ef09c613846de8feb0b42226c2e490fd2c5638849ef80a91d66447493d91a3279e22649be82cb2c3a0bac20a8d8b29593e3e9ba888d114a0f4ca3b88a526ea2234a4188932852496487a96692a7639dc443966f2622078c973969307a63e3ca8691352ab222649a282cb2762177c20a92331f2a071c7705073a6ea223445294832852496487a966907a638a4a709073111e2244a9d92c1113651dc9ef908ca85350a487a9138a8534dd444688a507a650a4a3995852976221c89a82d1113253fc1439125111e3d748468890a24b22949ba888d07a650a4a5d9145224950a6a1494c4a24b43e41e99099224a4544b5395872bb606648124f5d911a0f4c823889906d61054b378f5d033e06746c78dc11d224d9484c54c5a6ea223445283d3298a5a9c89294772a2959be44683d32cde545aa14d4830232224a9bac8a526ea50a444981192df65c0c45293752852224c8e3884d103a4e1c7d688912a5a0b442c392072216229c9e691f903160db48a2931b241a1054970889b276a475c33c909507914f3688588a726ea207cb7d91c71f5a22442c39703240e187c168952d114a214c4288843109a207487a8609241a4f3444c90612582226a9e6c8a7279a37fc7d551f9a216229c7d6889126ea471cb7d97030b0e481c30f952d114a50a444988511086213440f881d273647e42e78899279a3cc49098fcd269e219c9224f31914a4dd440f82d11f5a22448e396fb2e06161c903861f2216229c9e68f312b4a54b4a148893109a207498d94452442226c9ef96fd1da6439c33c94cea88b223c20283692889442e9ba91c72df65c0c2c392071e623eb444895a5111e0b44a9688a52852224c428881d270e442c104936307ce43d40b09273082a4e6c2e78eb311320da469952e1a852224c9098843109a207417c8283071a4b84a7b83cd21be41c4222918e9f5b22949ba9429270e224c1118fad296e42e2b7dc8a526ea50a44498851270e0b4408c96fb260243d48fc8fb51aa222447d68d909aa34dd48e396fb0b0e2294a14889302320b44428930121ea47e47da96a1240e58042e788531086207cb32861f111e43e405c96551d2635442d58e811e124cc478888a69aa304646a8957511354c06452937528523f4a9e6d3cd2c395bee45293752852224c0c588a526ea50a444981190445)))) (q (q (ReplayFast.packedGroup 6 0x4b0ca70969711363fec80a888d21324544aac8d8324b243d4b498d31230e222c71a93610fda1fd47c4963926aa17b4a5b85cf1f4e16a4447947b1ab257a4a18968f110e5974a7152a1a58622746c1925929c25a5c446889b21ea59a444594772d0d360e6c1888aa8fb51f49504d83a58653846c190151ff5360e44e8d83111a5c0cb5392c329c23fea6c1cd83110e51b46da88a7113a4b0ca70911526c25abc7fd969722a242647c496a711364c247c395652c7219cc755943122d536d644e92c329c257a4714888f1b6a4a84b3691891f4a45f4a078d83110e571c816926d02663a5420b930ca81f40547fd566da5862274a70966d281e5a9c7fd5431ab8e50c474852c3a70e222c9618fd12626229ca8e87630fae49a2a8ed313114e4e1c44592c31fa2538444c951d111e524444e8287244a469c3e193af24fa38d4a5b8e771136424444352259116226498988a7270e4b0c7e8951d111e2274a4894ff050e1a5c414922507ba538493490d10ec23b24749963911363cdc17c966922463dac97f8ee509fa13b444394030c4e54a4b6c81332b564532a8ed313114e4e1c44592c31fa2547487c92d124d21d6c85395db2cd23cdc44d93df242d4b4644c888b29c2469c96887d30f9a1f0c7e595531c6a226c140906f1cee221c118930b210a59b4a8c91b305de452c6d09122aa332264a8c8ff0a617222c2e1930b29fe2272989d3131b962272853d4e10ec61d6c3b0889d1132576c7b596a7214d4c4e44593131c522272876d0ed26214c4e44e9663111e4e1c44592c31fa24c4ca9d92c121ea226c9ef96fd1c6a39c499f87c31f4213c4b155361aaa64d84a0693b511355036a06966129c2392c7fd53618b0e5032725c2f911395036a06966d2aa64c2c725888d1fa24d84afe8d4f110e23047b792e726b2477ca6091c72cd2563c44e540da982471c4468fd12819392ea6091c7111a3f44a06888d1fa2554ca70966d2616353c44388c11ede07b498654c1911a3f44a7094c103d24c32a60d213111a3f44aa994e12982392cb369361261657f47c84e4ba42622347e88e4aa983484c4468fd129c2392c4468fd129825384b3695612c1257f46c1934524aa221ab04d0151ff5554e44e90f527a93b263ad8ec8a9c35384446888b2c6e4b0aa70c88b29c241f4b31889ca9c3538444595532c12223c7dd957f2a0a3b4c2ef93492cda3df489f8eb1032e4d929a4d11511395826b04838d11354cfe2c58f7d1f4e20bc99f8927269158264458fbb28ee582444594e11f763e948a290f520fa4c640e480cd1edd5826a70888b2c723eeca3b914521ea582498c9565242638ac71184e32b0e39249db91e71cca459c7ca8e451c7e512cb5f55879f764b9cac391d0a9c33a5c4484fbb91163eec9c392c31fa253843ad842f071a4e1444d96692ac93eee74b8890a9c3538474b8890a9c34e1c9618fd129c24c547dd9669262643d473354e1aaa61f343e18fcb2afe54127ddd38725863f4473390f5071a226cab288271062229c7dd888e9ccf4e1c9618fd1085210bc73388a729c2402c44d4e679fa2554c93488252afe399aa70ce35105e20b444795652cd2538274bc88b1f7322747dc88991d2e4e447e88f9922724634b3190ef286743d4a1994ef0b913ee674b93911fa23bfa9c8c89d111a3e64b59966327223ee47da963727115bf687a908527be3b4cb7e8e3522ce5772a48c7d310fe524274bce97113a3e649b3966326be4454a0893c1238e229c90990ed208e59b42c4918d2182573444383df2dd249a497381ad23ce13d486196e71f660ee4a2a50479f324d9c44e8e9726be598c9e091c721da484c87a95ab208e141c85684f3262a221c94f91e6a08f3e6444e8e9726be4454a0888a72cc6471c87690f5208e56ac7da9680a08f0aecb7482c5208e52bab40d68127e657529afd66321ea223478196b31f723b94b818fb5019d4f069e0935ea9074d7ca4182229b97372c9af5391a7224d7aa6fd48329bd445688a935ea1f743ec7a1505da0ba4d7a6bdcd7b26bd41be837935ea4b704649af4fbba9063eeaa08d48328213f7687d8fdca9c3520ca705449a1f65122b7ed6fd26bd580ea419602aa77520ca9d5693ad264d7aad5d5ab26bd56eeadd935e9fa7520c7e95609ac124d7a909d21326bd4c46a419310a3a7520c7e94e899d12474a952d0fb254948d691a935ea7ab520c7e9566382324d7a808c20926bd4c6ea41931aa633520c98c51c7a9064c42a5bc18b26bd46b617a83df2359459e9ef91670b7216cc7694f03911a50d47814f8d911a50d49614e97a27222727d0c57d1efa3e844179314a6cf4d7c0ff9366a10b42142e45269a70e4c5449a9268a95352a49af55e99c524b227ccd4831f322272868c75b10624c5292ed4831fa54a86950925ca6eb4dd48685315a6ea4c52950c3e5114551f615c88a2ab4b0f4445154afa95e2232a8cc0532a31457e8af88a4a13342644524fc19f8222327d2cfa52b49426e84d947ca39b4734446529ba1f64a6c95052a7a1f64a9c9505399a73257a2a4bd0fb292d49ae87d926a9ac343ec6b050b791164f7c85b4fc18b0e3f028e6d703239958deb1b88a51d2e226444e948326be3e347e95637a86a4e1c8d3961111393a5ea1a93871dfd549ea938e969f73161c7dc51cd8b0e4732a1ad435113943369af81192caa) (ReplayFast.packedGroup 5 0x35ec86e507fa0fe502280cd0192811372e30a9408a88f511ca0454119c522cfa92ece2916854cee2c394089b9350246bd8dc926753f066bd8fc0a96f52dc92e889c9e7f3cfc714cd7b166150264468d7b9af622728dcd1b92812223a6bdc8a51af6222c71488a51af64a24b31888b282222446e5888f227243d48769603258250f26bdc8a7113a43b46bd965722be229444e9663111641f49c396952d3251dcb43889a9af7457c452889d2cc6222c83e8d7b2a764e1cb4c94771da554eea9d88a71fa22244452889d2cc6222c83e90ed1f1a4b046bd889b25ca397c72b8e5d104a455488a8cdd10fe4dd288acf231fa2224467f8e89114a222cae28c9f113a3cac88a9144aa773f4444888a5113a598c445907d251243b4960953b287b35ec44d943d0b4a4b928afc88b22be57147e88890a2bf222c79188a71f1a3f44448889d193e43b48af966311364f7c452928922724174a9d907d2556484c7388e5f1cae39749f7915519ba33fc7448f2b228a44547d396e9287944561ee83df270e227444596632a762adc44894db27322aa455f92891416445476f8c9f16e62b9c4478b4d1fba43e4a6b93e127ee5004a298fc5289237c48498d451c4e35c4b0690c111322ff48ff51459122222c9ef913925563974b31953b156e41f49448a0b1dbe2b9c7c69477228a5bf484c8ffb111e3f147ee515f913a229c7c69663114a4b04b74915ea3ff2b9c8ff91651dbe2d0c953939920a2525c94a8f4115ba4a2c59f904f1ac2425c77391c918462fcc74c888b114e3e34a6c94d125ea3cac81b924b240a4abc9528ebb183e3d5c87d8d4f005638e484d50ed9f1a598c87691d29fa3222c7dc88a49f1b3e347e888a4aa43163ca9095489f1b22747c6947711154a76a6d9399253a41445a18ae92b8a3b627c6cf8d2e06598c877943327a93e3677f8898ae0752dc9ea889ca513222c9448fb911214a2694497031f1a222ab81d70311324a243eb92c3113a125c7e9949f2b555c0e44e9703110e222c92d953b20fa39dab81d2c3113a5c0c8af889aac1b2274b31960cae072274b81888d235a222ca7f9289258653847818e351fa652dc3e19639113a0a1c75595652bb659a48c39693238e571c80888a7104a471c80888a7113a22347fd955922a2405499c93fd2862467c9a688091cf6202c92695d2ab8f52dc446888f28ee5bf2755c88d1d564544a1895c7111e4844b7e4f03a1ea3f4ab81d2892e06222c781911511394a2694492a11b06496487a889d25865384b599351234e05bc4458587273658847695289a5424b0c44e8d8324b2445487a928911164d848e685870bde5502950d2a1113a)) (q (ReplayFast.packedGroup 4 0x3edca23967d26293c8e44e94831e4633fc74488a5296e2adca6d93991e82282c6e594d71d323ce48dc8adf283e504471494df16e6525c57395a724ba3cfc94a888b2b8a3ae4956944927da49ac91a96b3193e4b0444d8c292ca642dc8618cdd016e02bcb2a8fb321b2366c7958cd307660ec485f931aa9bf537c6e5c88f1b965484443888b267641fcb328e9711495996a41888f26765994a238fc1114e1a5c6e596eb1bce406473285a50b3a20dca938fa323ce39b48d594431c82391c7da932ea46b520c91a9653013e227480888a52cc65acc45380d52c6e3724754888f1f82222a754cea921f235b474987d71f6e209c98a4d6d913a598c6b682f52b4a439497d9611077e4c6a808d289114948d644e96b311360bcc1419234a907520c8089387113a50d4a3e9247110e598c8779611234e229494495711f6a56eaa41c89d2cc6520a808d011111e3f044455011a02252a444e5247913a491cab6888f2d664b249c390dca48f50d49235521aa425022714ce29253958deb1b9408a19b4334a044d7b9af634e4a0450b7a16e5022a1ad435281146ae8d59408a2f735ec8bd567d9af659f279fcf3f25353ae67148eb8ad675acca0453ed9c524fb289ccd7b22f5594eb299408accb35ecb3255bbab765022ab6cd7b2ad9491e6bd9246a1bb) (q (ReplayFast.packedGroup 1 0x222ca4188992c1a2274b5988a51f82223c8669138a907520cb31889ca907520c94488a4a907520c4538dcb21f2537c445933b1e4650d43eb8d7b22f6) (ReplayFast.packedGroup 0 0x1116520c7dc88a4a9072244a4188992c1a4e1ca1a8efeac1b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x1000000100000000110002000000000100020000000000001100100002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1000000100000000110002000000000100020000000000001100100002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x1000000100000000110002000000000100020000000000001100100002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 44, 56, 60, 113, 128, 169, 184, 188, 224, 252] 0x1000000100000000110002000000000100020000000000001100100002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 64 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 92 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 112 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 126 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 61 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
