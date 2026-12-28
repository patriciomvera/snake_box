import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ca334648c5)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x13e25c4781f) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ea35462895)) (.fork (leaf 0x19a2744688b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1de33c6584f)) (.fork (leaf 0xfa1d439855) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x2023c4748b1)) (.fork (leaf 0x1131a7) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1ae27c4b817) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1622b41882d)) (.fork (leaf 0x17e2ec5583b) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x19e334658c3)) (.fork (leaf 0x1021c436869) (leaf 0x11e80c))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1c22844e821) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1a228448889) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021f43685d) (leaf 0x12681c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x2023846e8d9)) (.fork (leaf 0x1b627c4d88b) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17a2d44e83d) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 94 [90, 78, 30] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ae33c638c3)) (.fork (leaf 0xfa1b43284d) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x108139) (leaf 0x1de39c71867)) (.fork (leaf 0x14227c4e821) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x19e27c4788b) (leaf 0x12b826))) (.fork (.fork (leaf 0x107151) (leaf 0x87)) (.fork (leaf 0x1722dc4b837) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1a233c66891)) (.fork (leaf 0x1021e43a839) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1e638c59873)) (.fork (leaf 0x3543a85d0ae1582ac5102a) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1141dd)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xea1a432863) (leaf 0xea1cc32863)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1ba3446684d)) (.fork (leaf 0xf61cc29833) (leaf 0x120810))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1da394668ad)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ba36c6589b)) (.fork (leaf 0x1aa2d44c895) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xde13c1780f)) (.fork (leaf 0x1722d44c839) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1aa34c62855)) (.fork (leaf 0x19224444809) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16e2d459893) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1da394718c5)) (.fork (leaf 0x1ba2744a81d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x1ba354668c5)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(bitC h 27 0 3 (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 85 [86, 87, 81, 93, 117, 21] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x10f1c5)) (.fork (leaf 0xfa1b435865) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1de3a473867)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x12a824))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfe1dc39837) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1d22a452889) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1c23746689d)) (.fork (leaf 0x1722644b889) (leaf 0x106605262))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xda19426845)) (.fork (leaf 0x1f62ec5983b) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ba334658c5)) (.fork (leaf 0xea1cc31833) (leaf 0x11f80e))) (.fork (.fork (leaf 0x10213d) (leaf 0x1f23a4738a9)) (.fork (leaf 0x15629c51883) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0x13a2644a893) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x15222414809)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x12622c41803) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x1ea3545a875)) (.fork (leaf 0x1622b454831) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ce39471863)) (.fork (leaf 0x1ba2744d895) (leaf 0x11161b268))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1fe2fc5b89f) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 95 [91, 79, 127] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1d232463889)) (.fork (leaf 0xfe1bc3582f) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ee39c53867)) (.fork (leaf 0x1c22844f821) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1c23646b8d5)) (.fork (leaf 0x12223c46889) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x6a054)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e234467851)) (.fork (leaf 0xfe1ec3986b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x15a2ac5282d) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1762744d88b) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x1ba3344e88d)) (.fork (leaf 0x17a2ec5a83d) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1da3344684d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x121892))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1de39c6786f)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1ae2644b893) (leaf 0x130830))) (.fork (.fork (leaf 0x10915f) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1f62f45d8ab) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ea3646a895)) (.fork (leaf 0x13623c45883) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1e62d459893) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x103133) (leaf 0x1ea3a472865)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1368bc))) (.fork (.fork (leaf 0xde1b435863) (leaf 0x1b235c6a8d3)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 94 [93, 90, 30] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 93 [94, 85, 125] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 1 (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ca35462845)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x19a2b44888d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x110a1f)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1be33c4784f)) (.fork (leaf 0xf21d432855) (leaf 0xd259d338))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1722a453889) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x114197) (leaf 0x1318b2))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1722dc1c837)) (.fork (leaf 0x1f62ec598ab) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1b63346588b)) (.fork (leaf 0xee1d439863) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1d239c72869)) (.fork (leaf 0x1141a1) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b235c4c859)) (.fork (leaf 0x1a625449883) (leaf 0x12e82c))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x14620c11803)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x2022043f841) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x202384688a1)) (.fork (leaf 0x1b62ec4d893) (leaf 0x110619268))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0x1be36c4f89b)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ae33c63847)) (.fork (leaf 0x1da1b42682d) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ce38c53867)) (.fork (leaf 0x1822844f891) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x11018f) (leaf 0xf15db256))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0x5702e)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1a233c64851)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x109147) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1622b4558a5) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1b627c4e89b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xd219422825) (leaf 0x2023e440879)) (.fork (leaf 0x1822f45d89d) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ba3346284d)) (.fork (leaf 0x1e61cc31853) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x10f1ed)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b634c6589b)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x13e25c0f817)) (.fork (leaf 0x17e2f45d8ab) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1ba3646a895)) (.fork (leaf 0x11e23445883) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1762d459893) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x1ee39c6b8c7)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 93 [94, 95, 85] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1ce324638c3)) (.fork (leaf 0xfa1b43584d) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1d239c638a7)) (.fork (leaf 0x14227c4e899) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ee3646b897)) (.fork (leaf 0x11718d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x2023fc60881)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x10c177) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1f63cc718b3)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1fa3746689d)) (.fork (leaf 0x1b22644a889) (leaf 0x1328b4))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1a233c2884f)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1a23346288d)) (.fork (leaf 0x1e61ec3b873) (leaf 0xc758723e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1d239454869)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1aa2744a893) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x13a2340e80d)) (.fork (leaf 0x1822e45a839) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1e635c69893)) (.fork (leaf 0x18624c41803) (leaf 0x12789e))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1622b448831) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1e639c718c3)) (.fork (leaf 0x1ba2f45089d) (leaf 0x13583a))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x118a2f) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(conC h 11 (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b234464889)) (.fork (leaf 0xfe1bc2782f) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1822844e891) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b235c6a859)) (.fork (leaf 0x14224446889) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x2102202402803004)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x10e1d1)) (.fork (leaf 0x1f61ec3583b) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1da2b45282d) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1be35c6789f)) (.fork (leaf 0x1b62744d81b) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1ba3544e895)) (.fork (leaf 0x1822f45689d) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1de3446788f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xced96242))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x2023c4778b1)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x16e27c4b893) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xda19416825)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ba35462895)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1e62ec598a3) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1da39462865)) (.fork (leaf 0x14227c4781f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x1f63cc6d8d3)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 94 [96, 86, 78] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ca354668c5)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x17e27c4b81f) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1aa3144a855)) (.fork (leaf 0x15a2744888d) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1ea2e45a895) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1de33c6388f)) (.fork (leaf 0x1ea1d439865) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x15229c52889) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xee1cc1b833)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x19e3346588b)) (.fork (leaf 0x1021c434831) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1d239c728c9)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1f23646b899)) (.fork (leaf 0x340580a012223846010) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x11620c05803)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ae35469853)) (.fork (leaf 0x1021fc3d86f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x2023846e8a1)) (.fork (leaf 0x17627c4d81b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1822fc5d89f) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ce35c638c3)) (.fork (leaf 0xda1942682d) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1c22844f899) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xe615429813) (leaf 0x4f01e)) (.fork (leaf 0x17e2dc59897) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1c2344678c9)) (.fork (leaf 0x1021e434839) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x101147) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x10f1ab) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x13e2744d88b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xf61cc35863)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1a23344684d)) (.fork (leaf 0x1e61ec39833) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3d83f0780ed1d43305606c)) (.fork (leaf 0x16a2b4548a5) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x16a2744a815) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x13a2540e815)) (.fork (leaf 0x3703e0600b916c2a04c038) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x19226444809) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x16e2d459833) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ea394718c5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x114621440))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x1ea3946a8c5)) (leaf 0x202304588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 118 [117, 120, 126, 102, 86, 54] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 92 [91, 96, 84, 76, 124, 28] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x19e324638c3)) (.fork (leaf 0xda1ac3282d) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x10f18d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x2023fc778bf)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1ee1dc39837) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1d22c454889) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ba3546685d)) (.fork (leaf 0x1422644a889) (leaf 0x107607262))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xda1ac2684b)) (.fork (leaf 0x1f62ec5583b) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1da374668cb)) (.fork (leaf 0x1e61d439833) (leaf 0xc658523e))) (.fork (.fork (leaf 0x10a13d) (leaf 0x1d239c64869)) (.fork (leaf 0x1662ac51883) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1101d9)) (.fork (leaf 0x1aa2644a893) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1822e45a8a9) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1b635c69853)) (.fork (leaf 0x18622c41803) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1822c456831) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1e6394718a3)) (.fork (leaf 0x1ba2844e88d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x17a2ec568ab)) (.fork (leaf 0x37c3f8600bf16c2b84f03e) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(bitC h 29 0 4 (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(low h 95 [96, 91, 87, 79, 127, 31] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1b232462889)) (.fork (leaf 0x1de1bc3582f) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1c22844e899) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1f23646b8d5)) (.fork (leaf 0x16224447889) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xb215422815) (leaf 0x7506a)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e2344668c9)) (.fork (leaf 0xf61cc3583b) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1da2b45582d) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1be36c6789f)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1822f45a8ad) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1a233c6588f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x2023c4778ed)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1ae27c4c897) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x1422741081d)) (.fork (leaf 0x17e2ec598ab) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b23544a855)) (.fork (leaf 0x19623c45883) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1d239462865)) (.fork (leaf 0x17e2844f897) (leaf 0x11762726c))) (.fork (.fork (leaf 0xf61b43584b) (leaf 0x1be36c6b8d3)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(filled h 52 (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 93 [95, 89, 85] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 37] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xe21b43584d) (leaf 0x11a804))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x15a2744680d) (leaf 0xeadce252))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x2023f47a8dd)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1ea1d432855) (leaf 0x123816))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1622a452889) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1fa3746d89d)) (.fork (leaf 0x13225c4a889) (leaf 0x105e04262))) (.fork (.fork (leaf 0xe619431843) (leaf 0x20230440841)) (.fork (leaf 0x1f62ec5989b) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1b633c6588b)) (.fork (leaf 0xf61d439833) (leaf 0xc4581300))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1e23a473869)) (.fork (leaf 0x15629451883) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1b235464859)) (.fork (leaf 0x16625c49883) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x12222408809)) (.fork (leaf 0x1822e45b8a9) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1b635469853)) (.fork (leaf 0x20220438841) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xa213425845) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1822c4568a9) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ce394718c3)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1fe2fc5d89f) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 95 [93, 79, 127] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1a232463889)) (.fork (leaf 0xde1ac3384f) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ee3bc73867)) (.fork (leaf 0x14227c48821) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x11318f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xb215429845) (leaf 0x5b036)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1c234467851)) (.fork (leaf 0xfa1ec3983b) (leaf 0x12589a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1da2c4568ab) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1762744d893) (leaf 0x133836))) (.fork (.fork (leaf 0xda19422825) (leaf 0x2023fc4087f)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1da3746684d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1e23bc738cf)) (.fork (leaf 0x16a2b452825) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x13e2644b893) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x17e2f45d83b) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x15623445883) (leaf 0x128820))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x112a23)) (.fork (leaf 0x1762d459833) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1da3a472865)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x115623444))) (.fork (.fork (leaf 0x2d03a03c0700d219832028) (leaf 0x1ba36c668cb)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 52 [51, 50, 56, 60, 20, 116] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ce33c648c7)) (.fork (leaf 0xda1ac2682d) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1822844f89d) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ae34c63897)) (.fork (leaf 0x19e2444788b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x85)) (.fork (leaf 0x1722dc53897) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c2344678cd)) (.fork (leaf 0x1021e43a869) (leaf 0x124818))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f63cc59873)) (.fork (leaf 0x1762b45588b) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x10f1dd)) (.fork (leaf 0x1b22844c889) (leaf 0x10960b264))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x20238440861)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1da374688cd)) (.fork (leaf 0x1e61dc39863) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1f63746d8d3)) (.fork (leaf 0x16a2744c895) (leaf 0x12f82e))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1722d454839) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1e636c69893)) (.fork (leaf 0x13224444809) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1d2394718c5)) (.fork (leaf 0x1ba2744a88d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x17e2ec5b8b3)) (leaf 0x2023045f8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(bitC h 45 1 1 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1d236464889)) (.fork (leaf 0x1021c437869) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x14227448821) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1c23646b899)) (.fork (leaf 0x1a224446889) (leaf 0x12d82a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x2402803004003004)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x104a07) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1da2b44682d) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1b627c4d893) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x17e2dc4f897)) (.fork (leaf 0x17a2d45683d) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x19e32c6388f)) (.fork (leaf 0xf21d439855) (leaf 0x122814))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x2023c4768b1)) (.fork (leaf 0x1101a7) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x7e0dc17827)) (.fork (leaf 0x17e2ec5589b) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ea3746a855)) (.fork (leaf 0x15a2444688b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1ea2d459895) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x17e27c4d88f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x1ea3cc728e3)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 94 [90, 86, 30] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ca354648c5)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1be2fc4f897) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1ea35462855)) (.fork (leaf 0x19a2b44688b) (leaf 0x129822))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1722d452895) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x19e32c4784f)) (.fork (leaf 0xea1cc32855) (leaf 0xd159b244))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023c4688b1)) (.fork (leaf 0x1161a7) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x103e00260))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x7e0ec1b833)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1b633c668cb)) (.fork (leaf 0x1021c436831) (leaf 0x11e88c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x340380600a113826048020) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1b235c64859)) (.fork (leaf 0x1a22c448889) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1822e45b8b5) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ae35469893)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12689c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x2023846e8d1)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x134838))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x14227c4e89b)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ce33c638c3)) (.fork (leaf 0xfa1b43282d) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ee39c71867)) (.fork (leaf 0x1822844f899) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x19e27c4780f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xe615429843) (leaf 0x4e01c)) (.fork (leaf 0x17e2dc598a7) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1a233c66851)) (.fork (leaf 0x1021e434859) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x28c3183305609c12023806) (leaf 0x1e634c59873)) (.fork (leaf 0x10d1ab) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1181dd)) (.fork (leaf 0x13e2744d893) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xea19431845) (leaf 0xde1ac33863)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1da3446684d)) (.fork (leaf 0x1e61ec39853) (leaf 0x120890))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1da3945686d)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1f63746d89b)) (.fork (leaf 0x1aa2d44e895) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xba1540e815)) (.fork (leaf 0x1f22e45a839) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1aa34c4a855)) (.fork (leaf 0x15226444809) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1da39471865)) (.fork (leaf 0x1ba2744681d) (leaf 0x11462126a))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x1da394668c5)) (leaf 0x2023045c8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 39, 43, 51, 3, 99] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(bitC h 20 1 0 (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(bitC h 45 1 5 (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1131c5)) (.fork (leaf 0xda1ac3284d) (leaf 0xb5563234))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xc214426811) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xee1cc33837) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1f63dc79873)) (.fork (leaf 0x1722c454889) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1ba3546689d)) (.fork (leaf 0x1b22644b889) (leaf 0x106e06262))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xea1942a845)) (.fork (leaf 0x1762ac4d83b) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x19a32c6288d)) (.fork (leaf 0x1e61d439863) (leaf 0x11f88e))) (.fork (.fork (leaf 0x10813d) (leaf 0x1f23a473869)) (.fork (leaf 0x16629c51883) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x10e1d9)) (.fork (leaf 0x16a2644a893) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x19222424809)) (.fork (leaf 0x1f22e45b899) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1b635c69893)) (.fork (leaf 0x14622c41803) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1822c456891) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1e6394718c3)) (.fork (leaf 0x1ba2844e895) (leaf 0x11161b434))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x17e2dc4f83f) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 95 [91, 79, 31] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1a232462889)) (.fork (leaf 0xde1ac2782f) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1822844e899) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x14224447889) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x72064)) (.fork (leaf 0x16e29c4b837) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1a233c48851)) (.fork (leaf 0xfe1ec3583b) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f23d4798e5)) (.fork (leaf 0x15a2ac4682d) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1b62744d88b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x1da3345688d)) (.fork (leaf 0x17a2ec5689d) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x114a27)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x16e27c4c897) (leaf 0x1308b0))) (.fork (.fork (leaf 0x10aa13) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1f62f45d83b) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ea3646a855)) (.fork (leaf 0x15623c45883) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1762dc598a3) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1d2394628a5)) (.fork (leaf 0x14227c4d897) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xf61bc3686b) (leaf 0x1ba36c6a8d3)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 61] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0xe21b435865) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1de3a4738e3)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x19a2b44e88d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023f47d8dd)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1de33c4784f)) (.fork (leaf 0xfa1d432855) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f63d479873)) (.fork (leaf 0x1d22a453889) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ba36c6689d)) (.fork (leaf 0x115197) (leaf 0x105603262))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1762cc5583b) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1b633c658c3)) (.fork (leaf 0xee1d439853) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x14e29451883) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1c23646a8c9)) (.fork (leaf 0x13625c49883) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x18620c21803)) (.fork (leaf 0x1722dc5a839) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1b635469893)) (.fork (leaf 0x2022043c841) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1e639c728e3)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x110619430))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1fe2fc5d8b7) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 95 [93, 91, 127] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x19231c62889)) (.fork (leaf 0xe21bc3582f) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1c22844f891) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x11218f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x103153) (leaf 0x5a034)) (.fork (leaf 0x17e2dc53837) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1c234467891)) (.fork (leaf 0xfa1ec3986b) (leaf 0x12581a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1622b45588d) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x13e2744d81b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x2023f44087d)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x19a3144684d)) (.fork (leaf 0x1e61cc31833) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1131ed)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f636c6589b)) (.fork (leaf 0x111195) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x4207c0e81b)) (.fork (leaf 0x17e2f45d89b) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1ba3646a855)) (.fork (leaf 0x13623445883) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1da3a4728c5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x1a233c668cb)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(bitC h 40 0 1 (by decide)),(filled h 25 (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 93 [94, 95, 77] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ae33c648c7)) (.fork (leaf 0xfa1b43582d) (leaf 0x11b806))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1d239c53867)) (.fork (leaf 0x14227c4e891) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1be35c698c7)) (.fork (leaf 0x13e2444788b) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x5)) (.fork (leaf 0x17e2e45b837) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1a233c668c9)) (.fork (leaf 0x1021e43b869) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1f63cc71873)) (.fork (leaf 0x1762b4558a3) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x1722844c889) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xea1cc2a853)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1a23346284d)) (.fork (leaf 0xee1cc31853) (leaf 0xc758730c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1e23b4728ad)) (.fork (leaf 0x15a2a4528a3) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1ba36c698cb)) (.fork (leaf 0x1aa2d44a893) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xda1341680d)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1e636c698c3)) (.fork (leaf 0x18628c41803) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1e22c456831) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1e639c718a3)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1358ba))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x1ea3cc5a8b3)) (leaf 0x2023045f8bd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1d234464889)) (.fork (leaf 0x108a0f) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1c22844e891) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1c23646b8c9)) (.fork (leaf 0x16224446889) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x610a212422843084)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1101d1)) (.fork (leaf 0x102a03) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1da2f45682d) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1be35c6785f)) (.fork (leaf 0x17627c4d893) (leaf 0x10de14266))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x1ea3545a895)) (.fork (leaf 0x17a2d45689d) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1de3446784f)) (.fork (leaf 0xf21d439865) (leaf 0xcf597242))) (.fork (.fork (leaf 0x9611421803) (leaf 0x2023c4768d1)) (.fork (leaf 0x10d1a7) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x15a29416825)) (.fork (leaf 0x17e2ec5983b) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ba35462855)) (.fork (leaf 0x13a2444688b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1e62ec59893) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ea39462865)) (.fork (leaf 0x13e26c4b88f) (leaf 0x11862926c))) (.fork (.fork (leaf 0xf61bc3584b) (leaf 0x1d239c728e3)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 37] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ca33462845)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x17e27c4781f) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x19a2744888d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x10ea1b)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x19e31c4784f)) (.fork (leaf 0x1ea1d439855) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ee3d479873)) (.fork (leaf 0x1622a453889) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x10d197) (leaf 0x131832))) (.fork (.fork (leaf 0xd619431843) (leaf 0xf61cc1d833)) (.fork (leaf 0x1762cc5589b) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1b6334658c3)) (.fork (leaf 0xf61dc3a873) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1d239c728a9)) (.fork (leaf 0x1101a1) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1f23646b859)) (.fork (leaf 0x12e25449883) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x12620c09803)) (.fork (leaf 0x1722dc5a899) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b6354698c3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2023846c8d1)) (.fork (leaf 0x1b627c4d81b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1822fc5b89f) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 95 [96, 91, 79] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ce35c678c7)) (.fork (leaf 0xfa1b42682d) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1ce38c63867)) (.fork (leaf 0x14227c4c821) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x10d18f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0x5602c)) (.fork (leaf 0x17e2dc53897) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1e2344678c9)) (.fork (leaf 0x1021e42c839) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x107147) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1161ab) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x17627c4e89b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x2023c440871)) (.fork (leaf 0x1822f45d8b5) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ba3346288d)) (.fork (leaf 0xe618c29833) (leaf 0xca58d240))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x3d83f0780ed1d43906606c)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f636c698cb)) (.fork (leaf 0x1aa2d44a815) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1141b9) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1922a444809) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1762d4598a3) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ea39471865)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x1de39c678c7)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 20 1 4 (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(low h 118 [117, 120, 114, 126, 102, 54] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(bitC h 27 1 3 (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ae324638c3)) (.fork (leaf 0x1da1b435865) (leaf 0xb6565234))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ee3a473867)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b235c69897)) (.fork (leaf 0x11318d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xe214426811) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17e2e45b897) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1d22e454889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1722644a889) (leaf 0x132834))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xde1ac2784b)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ba344668c5)) (.fork (leaf 0xf61dc39853) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1d239c54869)) (.fork (leaf 0x1c62ac51883) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1141d9)) (.fork (leaf 0x16a2744a893) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xba1340e80d)) (.fork (leaf 0x1822e45a899) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1e635c698c3)) (.fork (leaf 0x14624c41803) (leaf 0x12781e))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1e22c456891) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1e639471863)) (.fork (leaf 0x1422744681d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1161bf) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(bitC h 43 1 3 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(bitC h 30 1 4 (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1d232462889)) (.fork (leaf 0xde19c2782f) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1422744c821) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1b235c6a899)) (.fork (leaf 0x1a224447889) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x79072)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0x1f61ec3983b) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1da2c45682d) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1762744d81b) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x17a2d44e895)) (.fork (leaf 0x1822f45a89d) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1be3446788f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xce595242))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x2023c4778d1)) (.fork (leaf 0x1ce2dc53827) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x14227c1081f)) (.fork (leaf 0x17e2ec5989b) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x15626c45883) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1e62dc59893) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x17e2844f88f) (leaf 0x11762744c))) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x1ee3cc6b8d3)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 94 [96, 90, 78] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x10e1c5)) (.fork (leaf 0xe21b43582d) (leaf 0xb4561234))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1de3a4738a7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x19a2744680d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x2023f4768dd)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xf21dc39837) (leaf 0x123896))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1722a452889) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ba36c4e85d)) (.fork (leaf 0x1422644b889) (leaf 0x105e04406))) (.fork (.fork (leaf 0xe619431823) (leaf 0xba15426845)) (.fork (leaf 0x1762cc4d83b) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1b633c6584b)) (.fork (leaf 0x1e61ec3a873) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x2782f03e04007a0e81a02c) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1c629451883) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1b23544c859)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1322240c809)) (.fork (leaf 0x1822e45b899) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1b635c698c3)) (.fork (leaf 0x20220430841) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xba1442684b) (leaf 0x1ea3945a875)) (.fork (leaf 0x1e22c4568a9) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ce394718a3)) (.fork (leaf 0x1422744d895) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1da394568a5)) (.fork (leaf 0x17e2ec4f83f) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 110 [109, 78, 46] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 22, 62, 94] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 95 [93, 79, 31] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1b232463889)) (.fork (leaf 0xde1ac3382f) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1de39c53867)) (.fork (leaf 0x1822844f821) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x11518f) (leaf 0x12c828))) (.fork (.fork (leaf 0xb215429815) (leaf 0x5d03a)) (.fork (leaf 0x17e2dc4b837) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e234467891)) (.fork (leaf 0xfa1ec3583b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1da2b4558a5) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1b62744d893) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ba3344684d)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x121812))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ca2d452825) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x16e2644b893) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x10815f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17a2ec5589b) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1b235462855)) (.fork (leaf 0x19623445883) (leaf 0x1288a0))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1e62d4598a3) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13683c))) (.fork (.fork (leaf 0x104169) (leaf 0x1be36c678cb)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(bitC h 51 0 1 (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1da1b43584d) (leaf 0xb8569236))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x1de39c718a7)) (.fork (leaf 0x1c22844f89d) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ee35c69897)) (.fork (leaf 0x19e27c4888f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x104151) (leaf 0x7)) (.fork (leaf 0x1722dc53837) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e2344678cd)) (.fork (leaf 0x1021e43a859) (leaf 0x124898))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1e638c69873)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1121dd)) (.fork (leaf 0x1b22e44c889) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xda1ac32863)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ba3446688d)) (.fork (leaf 0x1e61ec39863) (leaf 0xc8589310))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x16a2b4528a3) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f63746d8cb)) (.fork (leaf 0x1aa2744c895) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1f22e45a899) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1aa34c62895)) (.fork (leaf 0x15224444809) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x13a2544681d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xe21a432849) (leaf 0x1f63cc5d8b3)) (leaf 0x2023045f8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(bitC h 45 1 2 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40880d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1021c437851) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1822844e821) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1c23646b859)) (.fork (leaf 0x16228448889) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x640a813024043084)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021f43d875) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x116a2b)) (.fork (leaf 0x17627c4d88b) (leaf 0x10e615266))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1be35c4f897)) (.fork (leaf 0x1fa2f45a89d) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1de33c6588f)) (.fork (leaf 0xfa1d439865) (leaf 0x122894))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023c4748d1)) (.fork (leaf 0x1111a7) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1c23746d89d)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xde19c17827)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1ba3544a855)) (.fork (leaf 0x15a2744688b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x17a2e45a895) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13783e))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x1ee3cc738e3)) (leaf 0x1ca31461845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 70] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 94 [90, 78, 126] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x137c6224511963a202a287cb1d0ad1141e59085248a032c7428942a3963e0a8a0aacb1b02a9029658f80a481472c7c051409596360252023cb1b008d13ee4b78bef12e513de4c789ab12e513d656d8827146513ce46884f1935625b2277c5c316021e92276c6290c562d0a275c4690ab6232c2a744e9822a2c92273ce1b00023872272cd110cda344a271c1b9165105ce58f817102e51376046808689af2c9c36486c710e20b84286804316450186171806105d5134663e8c7f099f159459544cb9a06126c68244c79a42348c0b8cb2902e219dc59644c59a222dec68944c19a5e127c69840d38b6e034c597410599de33b46608b751985040666b810119b1002e0058ce919ae336425f800b09b2136c6748105192e329c65c800b09b61334674810519d6333c6688cc1198632d465284e3192912fe6558b731959041666c8cd7191a2da4647400b89ca041426d8ca909b2326c26b8c8b09a631ec26284c1098e132c26784bf00163f5c7ea8c0a8017002c60c44bf897e309a267c4cf1861132e2658c3e898f131c62744c18982317a262c4d118d9041626d84d9099a134c26a8cbd197e32ac6568ca7192e32646468c8f190e31d46338105099213146238c49188630dc12b8c34820b315c6288c53020a1372272c4db09b213346698cd51982330c2708cb9194e3264271cc8518fa2d9463f44e1998633046558b6f1959137e26f8c3308ce30d226fc4c5186d13762fd8b2489b7327424e8c9e89b3133426b8c88899b136426d84cd0992131462c8c5b18a6311c6248c43186e094461a44db89aa31a226cc4d318ed135e26b84d509a231aa26bc4d318f11356630800318c5134e637846918e1134626084cd18b9130626384c11899131e26584c71879132e26784cb185d133e26784d11faa3f4c60444d18016305a267c4bf1849133626084c91895130626384c11875131e26584c71859132e26584cd1fa63f4460344cd80163052265c4bf1845132626084c51871130626384c11855131e26384c91fa23f3c60244c98016304a263c4bf184113162608c29098a131c7e68fcb1801131e0058c0e898b12fc60e44c1898213147e78fcd180513160058c108983307c25fcb1f1835002e58d8c0c801300245d6800a894f00245d5800a894b00245d4800a894700245d3800a894300245ce800a800f00245c6800a800b00145a98006893f00145a88006893b00145a78006800700145a68006800300045a58002893700045a4800288d300045a3800288cf00045a2800288bb2c8458e8b3e88b72c7c58d8b3c88ab2c745908b3a88a72c6c58f8b3888a3002c58c800888932c4c0054447961a002a222cb0b0015110e57a800a88832bc4005443f94fe002a21eca7d001510e653b800a8853272400544199386002a207c9c10015103641e800687e320ec00343ef9072001a1f6c835000d0f76419800687b720c400343c9905e001a1cfc82d000d0e4e415800686ff1fc4001437d8fde000a1bdc7ed00050de63f4800286ef1f9400543758fc2002a1b5c7df00150da63ee800a86cf1f6c005434b8d2e001a19cc695000d0cde349800686631a44003432d8d1e001a18bc68d000d0c4e3458006861b1a24003430b8d0e001a184c685000d0c1e32b8002860b194400143018c9e000a17ec64b00050bce2cf800685bf167400342dd8b32001a16dc597000d0b562ca80068583164c00342b98b22001a15bc58f000d0ad62c680068567153400142b18a96000a157c54900050ab62a380028557150400342a18a7a001a14ec53b000d0a5e29c8006852714dc003427d8a6a001a13dc533000d09e6298800684ef13dc001427589ea000a139c4f30005096e278800284b313b4001425789d6000a128c4e90005093600384e70009090600384e5000908ee00384e30009088600384e10009087e00384df000907d600384dd000907b600184db0001076600184d90001075e00184d7000106ee00184d5000106de00184d30001068e00184d10001063e00484cf0015062e26280088313129c0044187894a00220c2c4a30011060e250800883031274004417f893600220bec445001105ee221800882f310fc0044175887a00220abc37b001105361bc800882870ddc004414186ea002209fc2b9000904f615b800482770ad400241398566001209ac2b10009049e1578004821f0ab4002410985560012083c27d0001040e13d800081ff09e400440fb84ee0022076c275001103ae139800881d3062c00240df8312001206bc187000903560c28004817b060c00240bb8302001205cc17f000902de0bd8004816b05e400240b382860002058c13f000102be09d8000815b04e400040ab817a0012042c0bb0009020e05c8004810302dc002407f816a001203ec0b3000901ee058800480f302bc0024077815a001203ac0ab000901c6042800080df020c000406d80fe0002035c079000101a603b800080cf01d4000406580e20012031c06f00090186036800480a301ac002404f80d20012025c067000900b60328004805700b4000402980560002013c027000100960028025000d008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x32c2269c4c90a3632da264c5271382270c26984d5136213224e1c4d1190527064ac8c92936326c45928c510a46314a4d8cc5100be314a4d6ce0d000e383a4d2ce47000a39224d1ce55109e395a4c9cf0d13623c2a35acf6d082e3dba242c6b51f3212147cb46b58d6a2cda4c7cfb9094e3eea299cfc100123f0a298c51b197614cc4ac84d9192d146e298898f09a2146a4c7c9591929134663e8b2b18fe13442b38b2292d738e44148e3a840b081459649698b061154425896c92cb2cac55e895d8cd61c224adcb290396014c3124959991a0284647495399da33bc31e863708b9253e7428e991d363a2c7468e7f173239da0dec4ff0bcd06e659481b9016e06f24a1c45d1267127422d492b8e8e1d142fa491f915e2d0a48ec88d112e147c48d845d114e2d0a48dc8a50ebd24463878b2a9157295451e43e19ea20f847a9475f915611722d2c5a509fe13e2399c17101421ccc10247578eb61d5c34547078e0e2caa3adc75b0ebe17d2484c31b0622116a483c03d06360b92470cdc31b8a1d8c595420f841e2cb2239c473166d1b0e3618b2691bf2c9430782b70c37186c22e48bf85d601841df83b7027a035422d48bb8f5a1eac3d88b23164e010407948b5904e24b22f6c5ed1645017e02f8b28911310541c383b687af0f541eb845a91030324065845283130e741cd8452830f00140c48187057521ce598890d17ca243a15bcb250c1e0adc305487192122cc2206c92d081a248a435cf5114923d4a433c975179625da20bc4171669216659a8405172e0ffa42acb2f04ca18c2429c9a713662d0a428c38b07fd20f608d845d000a164a41dcb0111ba17244b6483987161f7241bcdc3043a371241aceb311d63ad2419c63f0c822d0a418c6d50db62d0a2c1c8dd0b0520be597869b0df21e6a35acf971f321ad45608b30905b1d443a68b4290572cbc3e486f50f3d20663d9879a902b25244a1845c886b2ca43148435101f2df40df480d9496293c5a1480b9aee3632404c9b512f11fa633a87e88233046459242af8af60abc3174807966a0e4421787dc900324b45e0892a8fe316bc46e89748fdf154433b472393161c8a3f6c231165d0f9e1f38b408fd72ca40e18b7f0c491fa656e85f70fcb28dc5f38a3a8fc72c94132811a8fc3198432c47df966a0ff45cf84008fbb0ff459a47db9f02128c7c1475593161d523eccb8304611036160840c8fa32cbc12f86928f7f0e1423b4327864e1ee642189748f533d447a98a5514ae117235ec82715b61af23c9cb2504d2046a3c6c11b164916064d7862e822b2c945b38114814302842c08b248f173abc76247819e2e128478c471f9f461c7a3bdcb9b08e91cfe39f8b2c8edb0e1423742a788760a9a3aac5a9108625d4347cbf90d1d1d4e59785b516021e7a391c5b51602210c4b846ab8d563eb238fc6ab1f551ae635c8b308e0b290c5208b428e0716a42f446fd95ba19cc51946f78e8a1cfa36bcb270d860c5c36046cf8d9e2c9a369ca3517fe28e2353c6a7164d1ace56d86b28b47168c2a746cf86720cc435f46bd8d22248a35dc5b5160225ca35cc34117260d0a35bcb29086618921eccf5107b23d4a35acf97091a3e62359c82712451ab64a28b428d573e9c2528fa88d4f0c2418586be8d471bec37c84548d4317dc552469191b21a42053c79d17be1e8a00cc019014d1a5e42186668d2b26ac4954693965e0784117469191ae11520e1c1c316511a3e2d4868d936a25c2345c89d113e2d0a344c2df08b91a1e410888c8d0b0eec5c983bc881b103422e46839b8608546e241c582de10bc0e24681911e2fac446423384662cba2cfc59f166119f62fb84f4845f08bc597467791ba1bdc2d7854e8ccf23444d589768b07236c22a44a9894a12a2050c0a10b062cb211bc237165d195e1c2838b09ea2cda238c471166d1956591898b0b6a179a051cb2d0b06028a329c45d0bea206c44a45678126159c5984651876e0efc06a83d508b5193e594816f085e138a2ccc2c50b31023e046808f157e2cc21e4c923079224a2326cb2d15be1cd2325cabf154d191e33a84548c8720944914631846e2e1c119462f92562fa4494462b83ce2cb2314ca710c4b06f4594462380122bf45378ad9162d187e59b8ab515a617e230ec7550be918564488be7112917ee55f8ac3067917e659b8aad17f22aa22fbc9d913b611522fac8a1113611722f7cb2f096a07a411745eb8bd62c8a2efc49308d9176e4d289ad1685175e24a8aeb1659174657f85b68b3b24cc2ce45b7930625ec5a1459f8b1624342cec93708b9166e2f78b228b330b0c229408f811e1c222cbcb2d0926165604f82048b27047408f845a8b232b4455f84748b1f22fc46184548b1b027c56f8b2c8b172cc448483ed1219121e24387088b130c94191845289e322f42784587917a25ca2c2cfc91fb1139e2738e268adb139c712456989ce388a2b2c4e71c4115562738e1e8983130469d454d898234e22a5c4c11a6d15262608d348a8f130469944c7898e34b22a2c4c71a55150e2638d288a83131c693453f898e3492265c4cb1a1d14f62658d0c8a77132c68545398996342229bc4cb1a0d14d60058cfe8a67136c653453189b63292293c4db1945149626d8ca08a37133464244d389a631d228cc4d318e5135626a8c6689bf135463244c998ae137c2648c488a27)) (q (ReplayFast.packedGroup 6 0x3f1235ac7db1efe1ad47ba47db8fb63e224d8c9b11efa1ad47b949b18fb63e1a4acc9591ef61ad47b849598fb63e122b6c56d13263c522b6c7811e4115a62b489931e2515a63c08f1e8acb15944c98f0e8acb1e0478d454b8a9615944b58e448acb2694729454b934639822a4c5490a9625ac721454b934a39422a4c9a31cbd150e2a1854912d639022a4c9a51c9d150e4d18e5c8a8315042a1896b1c7d150e4d28e4c8a83268c72d44e789ce15044eb8e0a8a8326b470c45398ada14e44eb8e088a7326b470b45258ad214944eb8e068a4b26b470a45198aca14644eb8e048a3326b470945138a26152c25f8d190a85144e69e8d4289bf137c2a485410a72345a26fcd3d1a811346292895909a2146426f8513136119be3378b2a8a1b14340218b2295573ddc5388f78923f3c0477f891f1dfe0d7c780491f930e2cc248ec7430e8e1d243a2891d103a117428f88911236247a41ec57f164a02842bb883c892b125445a4145893605a40a248ab903a22aa3f9c0011096208c3f94aa9957a2b0c55f8523077d2a9e23480c1013e021a298cabd0a611efe59b84830f7d169623385a48fc3126c3f047d588d2168a32bc3810cad19de2348676858f0b1c279462b84c61f52236cadb166e2b9c572862b08d90ff61fe8b3489d7172437484ea82372c94031804b023517a659185e91772166a388c96f179225da387cb2b0e222eec3874115822a0462053c0a7165d02fe24e80be88eb11d459b4aa588da2cda23bc477166d1cf639e8b2c8e731ce4596470d8e1a2caa385c70b16551f9e3888b2a8e771cec59647378e6e2cb2003c0070fcd1b263648b26867b0cf45984a8580021fca251c4a3150920fe2528af68987001441f44a7894e130a07ac0f51645179e2f38b228bcb17945914a978bd22c8a3cfc79f165d1e6e3cd8b2e8b4312742d0490f921e2cc2485c90b1661188e4d986228cf305c45908678814b0284052427f800209fa486c90d16612a0e24d814486770cec598433f867e2cc21a0c34116610d161a28b3086870d0c5984699893e1a62540c469010d03be0778b2281f303e459140f181e22c8a079c0f3164503de07b8b22805f119c01741bf837e2ca215dc005057506b60d68b26834f069c5934073800601ca0d4c1a9164d06ae0d58b26880b101459a43ff87fe2cd2201c403166910062008b348cb3126c32c420984122cb2105c20b1659081e1038b2c841b08345964407880e2cd2362c6c5164d1afe35f8b268d8f1b1c59346c18d822c9a53fc4a7162129f65548b3694f72ab459b4a7980122c5a53bcaa5166d1e863d08b2e94eb1c245954a69955e2cda502caab166d1e8e5538b368227044c592411182222c92237c46f166d08d611a8b2e8c6318c459746118c222c922a7c4690a9d182e3058b248c27184c592460d8c1a2c923cec7a3165d183e3078b248a771e7459744d58f322cba25fc53b097e33dc67c8cef19da041450284bf19ee04146768cef19f218845928cd919ba331c26a8cab01a632b2502cb23024a2c9466b8cdd198e1354293ccab0b8e32b225fca050a4e336466b84bf0a4e335c53a8a0514d213546648caf0a4a2564268851909be26c42898c4116b2310a53ac52719ae28145918cc3198e29a426a44bf9982331c25f84d494d332ac0638cac94cb3b7440a8ede94b32cbc3d9882e949f2cac2b18abf0cda1c220d2c1a5164d292e4c285b509f528fe16482cb08a5289636c859c943b2ca40b484e2943725b45f68972938b2cd42028403160a271250ccb2902ca071c0e14a17964a09a402b8110942b26d44218894941b0e2422941c580ca013c0e24117822e2c924d8c9b118a9149e2938ce0890b12147ce4a07890a3e6a502c52719c513462688c8092b325646484a0396561584500cb2b0e8e1c324ffce8b061e3a324fecdc30e9637124fbcb2b0e8a199438849ef96562cb43a2871106121cf24f5cb2b168614d43a4870c93d33b7449c8ede93c30b8c09a82e493bf001422d49d79c02098c6ff49d19ba2374c6e18dc51b6e2e246d749c99d16228c74647358e6a2cb24e3cb2301e22dac07749c5909e25b24e1c2eb16ae0b9a4e0c0ad09c51f4e148833c8a470a44598405f80be148c59247cf966a0e542f9c42f07f907060e08b288bbf098c3e48b29164a10dc02e84e28b9f05ac594453595722ad45a14531957e2b0c5988291076d0ff62028b9507f9146e2db897289f324d44988b4289c3177c59b44db964603e45ab80f484df0a44133c483076d098e131826704de2ca2133c7cf1649098e597826304ce2cb43e98b2484632cbc11f823109b307ac0f48452899b15fc30544cb86a224e459844c7870a104c1db44c588ce13e2260cb2b0e222f4438641018cc61c2207ec8cb118e115206cc97117e625b2005c4c51382130426384d31a3e132c298851b0016133426c84db19fe33b46808cab09c203f46568cab19de33b463e8c7f01b2173c59140fd990a32640808cad195633bc6768c8d191e03f42f98b248203329c64a8ca51976333c0808ce48a37146c65a8535020a332a298c535020a14c46678ce7001634024e0cd3d1a8d13166ad8d59138235242628d4a9383134c68d85450a9a14f669e8d4489a714f44e0852719ce134c2988cd0938333f42938ce119ae336467d8cef16ee33b2293c4d3199a332c27084d58992) (ReplayFast.packedGroup 6 0x24a4179873a87a30f4c1e84c57925a0b044914c559b861d746e24c53848608f45a04c518b2603ca32dc65b0cb131263a18c48980f2cb43a28c06989f19ac5934c4d9656091411f89110cca2c9a099ccef19da04c4099845a86630cc44884c4b964a09940884c498e922d0a623ced51dd131160448a80988715f422a4c419c520a547154c3f965e09941174c3d903624b41f78896984330842ce89288d270984349417582ea2d0261dc5f508ba30e640d889698432f042bb8c20853b1b0414e86c6986f3ce461acf491eb130ce265845a986326c44c986ab15e214f438f854c985f30bc59743d187a22d02617c23f10a930b63a3845c985709845924c299b4236da613c6d90d7d309659a842f0fb9244e2b0891298471d1c2bb873a9843167422e881b1259307e2ab854e983b2c9430c85750c21306e5688b34983315ec2a74c179646158c3dd85e695a310cc3ee448d95a212345984c1585560a8454b4c1394ea0b6c4884573916222b45a141fb8ae62cb20fcc1f903f6138a608ca71080122be4bf898d0e091d7e3af875d0ec222ba3afc7590ec21d8c3ae875f168522be457845c981f29c4219888c981b020c03f80f68fff1ffc3f94c0b883a01041714c0984122df41054c078ce61cf2602c1c70fb52ea62418ba8835b2c9c0d38b7903591d4659389e116ea069a3a6c5f50ea21d32601c4d517aa1e7a600c7c50f9a1c125fcc2b70c1e0aac5dd4bf38d3a1a6c22a4bed8a0613125c8c2e517220ba2583cb310ab62b3458347e18d361f82583cb31100a2c1a37bcb2d0ce61bda5f5c45d0bea207444b4be792fa26243824be58cd21c2a287cb310126143a5f1c9cd139e11525f0c7fb150915ce2b9874717bf1cfc5e9873a97a327345d34bc9891a120c5024bc383ba05125ddca45148e11725dcc7fb0fe5024e0498bad899e2c8a5d5c26304be1e7a407cb29101e18925d4c48d0f452e9e3fe87f2941b0e1c5064b9f95ba2cb25cec28504fd2e6e0a881aa972f2a945c9c1e703ca114a5c6c03716e52e2e144827e97071f143d3879e96ff08fc125879e96f70a1c229814b071e07945bbc16915052dd60e381cb08b52dce148842505c52dbe12f823f04712da65968165042e08225b2cb27007a072c0d4485190a2104a5adc035005d26562dd854e86c70d8c4ca8b3096b3274c4ea845496af1b8c595474d8d161d342fa4b5393a620845424b51930e0d7c5984b09930e26044c28b23083a01041724b07966226044384af7964603e45b180f295df104c15f840295db3ccc7a34ad99e663d0a2b2cf271e061592569cee11de52b3e4aa8ed295933ae47694ac59d723b32561ce911d4d146628c8e7a9583399c73d49ad9cce3a024d1c9ad13452ade6e48dde955f37246f24aad8fde36ca539cd9d1b6529ae6ce8db88fd31fa46c645378a6e35a24ebcd4f1ad126fe29b8d62934b353c6b1498f92d62bbc771496b92aa2b64767495592aa2b4c75d49558aaa2b3c75445558a82275c74945418a32269473e451992aa14642a085551c6125564b58e688a33250c28c8ac91bed250e45c8ac51bc122e64098ac31b95204e3f78ac11b691fbe3f78ab71b3d1fbe3f48aaf1b1d1fa62a38aad1af1151e29b85471ac9137623480130b12137229bc53f0a6e3542043c469019202340ef808686db26ec1b647db863622a445983111285168e46c855708d21bc42bd85a28d6b075c0db87e88cff11a42b787ee8a5f26fc297451794e6145a2b5ca73102514b6539852c8a5329cc53544bd95da19fa25dcaed0ad510ee584895486e72c242944271960e22e20aec27102b90dc61b9837085530dcc15440a986e602a2190c43b0641056621d8158863f12f418f4177897a05da04bc4bb012d13262648af689bf132466e84df131e33d229fc4c90a7e1f6c66f44858d6a1212579c6b515e526c64d88af2969f3d3c7af4b4d9e9a3d7a5a5cf4f1eb92d267a68f5c968f3cb479f4b459e5a3cf259fcefb0ad92cf676d8eee96773b647774b399db63bb2599ced91dd92c867578ec6963f3ac47624b1d9d0e3a7258dce891d392c667448e9e962f152c73944e79bd6139a58acded09cd2c4e6e08dd4962336fc6ea4b0f9b82375a586cd951b51002e0058d849617002c6c14af799ba14fa264caf7099232ca57bccaf199114ce7d885328a9b3ebc29945459f623ed229ecfaf1f6912fe25f8d6c8a2712fc6b5400b897e002c6b744d38a26354a25fcaf70a7a15342a284bf09a6347257bc5131aad2bd62898d548a673ecc29946ab9f4a1aaa242cf9509092bce7c98484940f3e445034af19f1e281a35acf6b0d6926c67b486b493273d944d849599ec625622b6cf090ad915a678385688f033c143c089931e211e063c08f1c95df3b2c56cceb715a73a94567ce8f13af39e44d2c96b1cc9152e71b854a8a9338d42a445439c66150a4d1ce2f0a8125ae2aa89a3134a38b44b58e3c934b269472549a393463962273cdfd09cd14e66fd85388a4b37e429249ad9bea14622aacac90aaa26b46f989d71c0526b64d68e1095933774562cdc7158736c4560cd9b156f362c557cd75155b35842a3c5371a9914fe67984de8a6f263c55685470a7e34546788536955b34f469f498f99b61f6e6578cc489a3310c268458598821342299c5850a66263c7df45338a663f1a2c2c5850fb6263c7de47db8a66))) (q (q (ReplayFast.packedGroup 6 0x16d457b87e7164e000c5978051005a100c0e180a904c62c942e18c029a47349459780db066a348c5954d25964e2c2c4b283b7077e05246814d2382960edc55e89cb15b623445584d219396347e56d8ab098cf272c68a49ef8f3e098c0e142558b6a170c6338b228283210c27940f39652014c59280ed965e170c4da8a1a815329c45958b29038610bc131826913de2cb44558c2c81470614025817d01da2d04127814104aa045408c80a90145037659187ab0f622c9c01c80f281b71bac59540b786660cd404984b5165e2c14227845f08ca036c1fd80b7096a2cbc58285b5058d02de59180dd151a2a8459580b71a32116c01d82e100ca347453a8d211a3d037606d8333066a024c24d8b2f16462cac05b8d2300760b84032804f01ba14c405681be81bb2cbc59586eb058e345c5588adf01b9348e375845b027e0b1c55485cb1a2934864b288ba9a3f2c9c0a981a89a3b1eac3d881a69a3304fc4e583be917719b426340dd901e2cb205bcb2b0dd6037405b87ab0f6222ec59340b796562af44b28a75164e054c0208a83016e06a245dc0411a1503760a484c681b70ccc19a8093165e22fc175806105c604ec22d8d191646010406e80db164e2cac45d8d1b8dd6259268ccb2f1a321bac5954d19965e346459387b312c934660a38a8302be2ca20b1c1631505238e47185670681345e2e58582818f031c2e38b249a2b2b6c3488ab09a2739dc74a8e971392398c5604d1187de1172687c5bd1831078e37281e31659186e56e8a768c33186430d45fb8bf60a42686c29108260b8a685c1a50176069a5decb250c1e2ef43094d099086262c4b84d0785160baa682c12102462d02681c13f08b5298e53182bf08011db659b84830ed9340601b81a48d432cdc56e86a099ff041429f8ca919ad33f62df869d0a422fb267dc2e1172a0ba2650c9b50b8625b2075c0ed01d6189263fc49f08b926663d08bcb0f3926464c88999168530c65988abf19412cfe14a8cb115092aae5558c7e89a713946af8b29164e352c63784d31ace35ea48fcaab1861161648f8b3e8acb161448f856492b32aac4ac4781923e1e0257ac4e515e9268e62089a28a8731042a145499882152258bcc41162d144e272851299f31394269453789a2139429b44bf89ca12fa4aac4d1188213944aa8ecc8a83139462084d10a81146626884e518821462556c4e509a22ab2409c4e509a2204a4b5c4d1188213944b5455589a2139462085551d4d26fe26884e5137d250e27284d1128522e626884e51172377a3f4c4e509a21fa22a3c4e509a2151a29fc4e509a214fa082c4e509a204123f7c4e509a21fbc6dc4b0d80162c32567c4e51882134456749b1955626c2242caab09092bce5558af293272aac4c94b478b0a2d1a5a2c585168915a648f85688adb247c77e856c99ef16147944cf58b0a3caa2d6c5ad0b6211520b6c16d150533ce0d28051035533c60b7820c99d727446cb8da08ec31d843ae845c99d32cac36e87470981339e22e8bbb103a28e2672ca710fb903d607b8b5501e91fe641187f899c710bc0b584e2979f2c9c3648bcf0d85338674587db1d19337e59a84330fb9327e4c28c9e8acf159c5954cdd966e1bd456f8a7699b733bc3108cec99ab2eec4e587e48f332cbc37a8b2f10561f245ea879899a72cbc12f823499a32c9c27f8ccf8f761b02666c4d109ca357c3f44ccb96a225d2664cb2f047e08da4bcc9ab12f1331e424898112dd331659a841d080532fe0b781c0997b097c11b4cbb95563d2c63e8b4f15e6264c659c6ab15e21c7c6594cb98e6e2f5c39a4cb78fca209c3828a6f146532c6420884508a91b963728b2a96171eac595400b89ca2c2c65b8d5d196a32c40054cb78a26002a65acc6f1a91161659a8f2307163c92272cd111a2616142728b2a8b0b054c59344d1996a13442868584996b2c9c2c2804509a132ce7db85329963134c25f4caf965e03141328c5c856b2cac596874709920ad439d4b9b838e2e6a617cb2f018a30ba654ccef024a33b2653c057136a2c92652cb25194716f42e08454873f0fbc1cf89249847308c59643ed80b200ca1c9c3ed072624b2575cadf15d611da019c033005d2ede5db8a9699432cc414a8c9f8ac621c2267c4cf0ac61ae264ecc9b176e2f9246fcb2508ba147c46f47d58af21f525f2cb2b0e8a2f9264dcb2b0e8a19a448849978f8208ca196ca75065a1c3214fc29f04fd0d7e1af89971661326601b802e992f04fc64ac35508b5179615582a10bc9324e597823f0465324659a8c8f882a0ffa646c2651649322e2bf874088f3124c23c4087813e021a644c40b1681321e597825f045d32164918c3d125a0b0422e4c8395be32062bf892298ff3d2c5a78c3118fb3d647ad83d91e823d1263dc31b05c131e66b881db1ae531de0b8873c98eb357c4d244218842137a244c48909512f3659587b50e861c3a26fc48b094d1326595870b179a1c32082c4c9020a137a627c23f189e2caa639ce6b1cfd31c66b886d11ae5169629085a498df35c40e78d72835b2c9c22d8b75007206b21e9c3d3165931b659386650da21b1a635cf351e8931a66cc8da098cf047c5924c6585e60b6c4864c638e760c3439a47f98ff22a12630c1dd03be114a05fc09d017d317e28f889098bb2cbc11f823298b70c341a586d298b31d846e243d38aee) (ReplayFast.packedGroup 6 0x29d22e7c735154200b425a8b2f160a113c2318a4f093612d45978b050b9e068c2e58d1a949f2cbc19985cb0b9217da199c9d9175a2cc414883329243052c5958139164d173e39a84b5165e2c1422f84650bee2a0c0b88b2f0b92173c1638413080629c441386d291f326ac491473588c600b425a8b2f09361cd468b85cb0b9211542278b05029a0de232acadf15610de64258821150905362e5849b0b9211542da8b23052a0de45b187fd0caa053447c86668e6b2484591849b0e6a160c01684b5165e2c1422784631a3a248401684b508be11942318d231a4e0eb45978b231a52053c59586eb149e29d45988b8f099d349e593814a9a472a0c2e781711a461f9268ec4fb14962d441a243ad87520eb45548b2a924324844d58d1c9a33212c650492189361cd42c1802d096a2cbc582844f08be11942318b631a4e34b468c8735005a12d45978b05089e118c1998b2b124219b459787ab0dd6126c2c18d2b12d934b6593814a9a4f349c5954b6396620d145b1833e92432cbc375866d0f56126c2c18cc714ea156c22a884b12de23e44908a849a5729d42ad884b08a9349e6938a829a3b12d45978b0509361cd468e86fb12d1347625a8b2f160a126c39a858312da0a44598884b175a12d45978b0508be11945418d27165534662278463005a22ec55f8b2a929b2c9c20a814b0d0a2a0c05c845b007206a45ba8b2891772cc4199829090332cbc5f988188e6b12d45978b050936036a199cb3106ba0d1209cc1bb0346347459740dd8f921cd206dc1a31a3500b624d84b5165e2c14199802d0df6346a016c02d1662232425a8b2f160a34b409c84b5165e2c14199846508be113c01688bb1a56036c6018b31119234bc14a8a8301ba116c0018b2b157e1eac594879b028a2fcc596855b09d615bc4858717129a34643894d2f896a2cbc582846508be113c0168d2b166223242638a831396349c5954d2d94962c8a68cc66508b904e625a8b2f160a113c0168d2b1662232409c84c71576272c56d8ab081b72c9c020841d03522cac06d8b2916ea04e468c4d2b91760ccc0168b31096a2cbc5828bac9a531eb45954bad965e05340a58b2b0ab6347459345678ace2eb206dcb31150623245978cc701b62ca24eecb27083a2772693cb2f198e348e06d8b289a3b1eac5f9879a998f1bac55f8ab08147028c5944c678dea2b745584b3f8dd62caa2e7c5cf1505277602081a491770ccc25a8b2f160a076424d8d1a8cff23241bc865512de23e40a64333805a2cc425a8b2f160a172c2e485f706662caa32ac295098d0cce24d8b2f0dd62afc68a414d829e052c5938b2b0f561bac05bcabf14e9013e598890d157e2caa01fc00308b900b624d84b5165e12ac258844f08be118c01f841311760fec0168d170b6a172c2e48b2308aa013c59785cb093617242e18b251a2e0532027c35d06661fe44258b52805b22ec1fd8413007e12d45978b05089e117c23180b711760fec209803f093612d45978b05089e117c23284630006013c01e803b00a200b45938b230caa1bec68d4655965e1ecc4688a710f3e1e6c5948263085e2b6c0e18171015a19fc4138a33146a2774137404f91a2013c1ae88d11a1a26ac50d404f9646195459484f7009e2c9c5b2814a816f347405b8b2f11a213dc525833d052102de591835d1656234424d85fb167e02dc6914b3f88b604e409d813f067a0efc6838cc718cd1fe614888be830b2094542414d893611544238b290856208c2fb89d30ff22cfc1df833d076e04fc0c2814d015a03545a0845b03aa2ca4029825d0385349655e8ab09a4705241374d1d89361bec68d404f91a2000c24d8b2f165210bc2798d1b1496210c37d833d05ca1e7c3cd829500ca013c131867f0385195632a8b2e9a3713cc4d58cf3909a25a233fcb2902e202b40b480db04de2cb466a89cb0cfe1fcc5f948bb882600fc25a8b2f160a113c22f846511752d9e3d58b2a8b9b16d42e68255028122ee2018b2b109e13cc59786eb1176126c2da85cd0b86172c5918b2519e6116c2c9814093a7274c16c4209965a08345b3820899e704e409f8d19077e2af468a4b9f965206fc5ae81c09177037454181488cab1eb4595433586ba302a199c295117e0a543fe833c85b3211c5f04141964600ec1ae80f681e70d7468640ed935622d2071cb2f1546160c34e879a81bb057c59440db815a05145cf40b7957a2cbc37588d115b6272c558403f807e104a054cd1b1655028e029809384d2138a031c5c3164900fe19a8093096a2cbc582844f08be036c69184b5165e2c1405b8333095612c4227845f007e12d45978b05016e036c22783fb05b2213c19a849b165e018c05181cb1651028e5938b0b1652076c33389ab058e2344436886910de20ec2e586bf08aa2d4c45d8b2a80c7018c0498b2f16162cbc5958965098e02b43368a75151e32845928b2900a606fa031cb270352052a01fc03f16162c9c59587ad164600e468e806301ba031c46889ab143500fe59780db066a024c051814b076e259467980a9007e038c32a40a98352072c59440a3965e036c19a8093164e25941db814f015a29d45478a8d150e03cc051806304aa27ba051c335164e03cc0498965076e053c05683bf165e05042e68d2501260cd45938965076e053c3f380ad077e000c00980ed164a028c05481be9a4b)) (q (ReplayFast.packedGroup 6 0x31bc6ae89a48fb32cbc3ec82328cdb03f43364ae395c629e2349c693165d34a6501832d08b9343e5968add0dc6301c616873c997b1e0449ec9e91dc91416593850519791ab649e86ac99eb167422e881f125932f613e8bce971323444d7896c96e301a40a64235965e1fb45b8823496272b1c41f4b0f96262c3c6e18dc51b7636bc5c48dac994b2cac55e8c12980b029c29d84b7166d300665e8b2e97f32c9466b852702092d1e15582930c2519be3358b270cde19a460281a88b0b2c946008bf88adb16145a345438ada2d1a292c5250a85144e2898d7e897f12fc6c04b4799ea2d1a2a5ccf51e7515262a48c410a9639d23e0c5491ce11ef62a48e6e8ad33be42b445ab818e16ac59245c7818e171c592424b8f7a2cac3e0824b16451ef659387bd1655171606385c5164903366938b2f019a08cc1328ca4817f008c05f46e59646047c06d80f68c372cdc372861a993b22f42ad8d0e989f23246ac4bb99a522cd24ccc999165d057e246815e82c7051c0b14b9b97362c9a122c23f048a313c36343ed81860fb25c1cc9d1655265e3d6899696a72e0c59748d791ae2d4a4cac6e90ab626525adc9cd17712bbe5778b3489bb0b145ad4397801a1372019c05700650a7e1cb829e98ff234c68749d3915224244598c7e91b7236c4e9403f87d600fa490c921165d15be37085530ade153a210c35b0841300e6018b2e9aeb1b9c32f869b0cb12f464638bd08a230a5428840958ace02524ebcaf513ad19de2ac857d0ced35be4c285a912e535b65028d6b89722cd208bcb25013a045a5aec6e116b935a61318261197332e45964d6584c22cb2534cadb14d1358e55f8a049ac32b7c5024d5b8dd61e8a45ac20b15ce22d26accb01198d355e0c4827e9aab197c53a4d5395b617e22dcc97510ce08cc2dc80cd1645354659a85991a9f104c1ff4d4d9dee15a2213c427094d351e591803501ed3516285850d05c5350e33186589a832cb412f8169041d34fe522881f146d0e361c6838f08a51c1e595870714e91f8e3f18b2496bb156c15e47e380ae1f8a2c3c9850b0d034e06780d108a5031e06380d316450466592811716ba04625a2c585168900ce06180329a7b34b418c8b409a77151c3f4880b18de357269bcd3713d22cc25afcb25022e2d7c3c64cf79dca1e0667b8ef50f0120c63d98d2e8c4335c44188d72825304a43108b24981330245964baf964617ac5d785ec944b35c46b98c71144934e65a8898516620a4419d4d379dba0d5476f4d35804600846778ced026604a45918cdb164934ce46a89af12d934c646a89ab143534be29d8bdd0f350c6674583191d1934b674683151d152e667458b991d192b4e56985649a573cdc65d4d1f91aa25b268ec05d165125364a68b28987326ac61c44b7896e2c145974637964a26d43054125824a18dc591448d891a2caa68bc6e10afa307a67fccff0b7232b40828cd919ae336c0628cc10a7d33fe5918cc3018e32b467f4bd78b5e155c37082bc81eb03d4591470797ae1c1a68ac13b08b533ce5968dad13fa333e6db8dcc993f2c9c2858cce99132c8c6618cfe986f264c5e2ccf5186d2eb64da8b24974f13cc5e28666971f25dc5e2896c96d72afc64f4b67906e1a0c5a040bf8b2602fa4fbcb2b0f7627da5b2c8cf11a6115215ec8d30afa153a14fc323050a0af414f47d3801a0b1401a87d2953f00d41714a8f8b8622ea509c411191127466e989d11b5a36da490c23516da08ba45dc8d1135e286a3ffc0d1005d1f4e2298881005d1cd627f84c48cdb26144b745cf96a2262c67d43e79ea23d4c1f083e6875b370c3b08dc486f32c9c11f81a6866733cc4b642e585ce2e3c17241538bee347a0a6cb51130a1f4c59840e382a619b459340db8182030c229402d88c6119422f844f096a2cbc01685cf075a036c58280e3066605342e4849b0b9611542fb8378807f0fa422d8a55007d19fe1ac8b4086672cbc19986eb16550cce07184130e6a2cbc595833302be053c558856714261ffc5978bad0cfe212c54247ff96620d741a04735898e0ef4137828d07d62cc422d8a4d14a62ca4597814516ca2cb460187c30f9616dc27d415f957e22ea071c49b165e345c07140db88c6113c25a8b2f160a00b42e783ad02be2fec49087ff09362cbc06d849b0b9617240a68a8e81b7036c68a87350d462e9c5b14a8f8fe61152490c49b165e2a8c2c18d17124129fe5a889728f6333d479c415f88c6113c01683ad0b9e12d45978b0508ca117c59487ff028a2a0c596815f0dea2fec63388c916622d8c1ae828b11c6116c0018b2b177628043d587b113b9253621984e281c7126c59788c916622dac4a68b6701c529763d78a5d14fd1ffe55d88ba875b118c22f84b5165e00b4591844f160a0eb42da849b0df6346a39ac7ff01b61a8a267cb8f06810eb65978b230b6a1cd42678a8f075a347239ac735165e2a7c5914d2988662bba54fc4c705222cc446489851a511cd639a8abd16551cd639a8a9e9a5316d427d4a9f91a22b6c5584735951a2a8454f84ce8b9f00b425a844f08c61cd45468aa10b9e2a7c267cb23165e2cac0a785670ac6133c5988b8f067d2a7e5918a9f151a272c263829505222cc464f8b2a9a4f172c2e4845496d72cc41478b62822704445b581129a4702844914a4f965e172c09c414f9656052c0a78b270f56) (q (ReplayFast.packedGroup 6 0x34a60f181e10f351a4e2da85a90d262c921a5cbd31cb90a5e59585630696179c14b8d289ccb26d44ba45eb852e17aa080cacd0201243e125890e9cc3338474a4e5f9c62116a5d9c8c1176526f64de8a789cbb08841208e5891bf088446f4e5b8ffa208c54243db87b636aa72ccbbb147a1f9440e8e578ce6117272ac49d08b917a655f8b2a869717a402282e386960b8c2f5404d8062013228cc5191585394e56b8b429c6b29345298b429c67038c0d545798af21bda6d5c893176a225a3eac6e10fa93656454845c9b0f22f44d589749adf209c6b74d838e8e1d1462488a708b935be4dc857f15ca2fc256ccf411e8a2b62578caf10e3d34ee4c288bd163d34ae59b847b091e11d2620c47b08fe2d0258fc5a9135e25d2555c8bd135e35ba4c7ce331c6a2c7a2b2ce351555031e6c380c71a75139671a8d2a89a338cc0638d871b06159462084d109ca263c7794cbb9c6a32ea666cd87018e333248fce35123d2b0e7198ac2964338cc590478b9c661e2a29bc0c70a6d255671980c71b0e360c4aa4519818e361c28c4aad818e361c5564813818e361c409496b9c66361c0638d8312d526fe06389be9287031c6c389429173031c6c388b88fd3031c6c387e88a8f031c2a34105818e0412405cd8710151fbe6c380c70fdd2c366c38b0c8017361c0058d951b552b3e7198d87018e360c56746ab9c6a1aaa38fce350e3d39467198eaa9b27361c6c94d919b0e3642727ce331d5937064dc8b858a422232487c4c11b8117962f2859d08ba0f744874757904e28f230ec7570c3a1a2a026c04d005d11de59b8477170a11ba726cae717e130b63a28c2c85c70d7c1714e4b82962a0a6e0c70d0e1e12346e04e49876e15560718a7482c305845414175877605d40c0c3b703020eea0bfcb3708f611dc0bf83be8a83361c71980c70a822b0c71b8554996738d45798cb29c8f373c6cc8a729c8b2af45954e439b0e031c4df880b196a1fa2720ca73155f2abc2924e3d964e010471e4e3f80be138a71ecb27029638ee21281a49c7310941704d63966e23246b14e37973239da71acf9f15ce3e82719cea111aa3a8a5d8cdbd13a12ea62418b37091a2ea45ff8a04869717ac5d8859a86630d2c1984e318e96086c5964e2f82962dda6c4cb31117a26144864d879b0e078c6c44e2d966a10741ff4ceb965a36bc6dd8cea9bf73b946fd4e2b8f623d22714c84b109a115270cc24104422eec52a84131c312a7e1ae8a9e9c370d7470d4e278522131a712cac11c472adc4d14e1f8522387a022c50d008a2c9a710cb2f04c2034c1174e1f89060efa70ec29105d5386e01d82ec9c33120c1488385077d385e6e182171b893856591809106ba03d2703c261047e031425a82389b97031c5928cd91952151a493c92717ea2492656c41f080132ae2da8e06991311545b28a848a7f031c5928cd719b6151a293c0c70a7e3222063ccab195a149c0638b248b7f368c6db8dca83c7078c2df8b2e9c271ef47414e1189060e143b68b8508ed383e46a876c986f353461b4e0d9bb61e446ec4e0b8dce1ba422a4e09966a12d45f4453f8a7e041466d8cd89c0f1ecc29d4e058afe24ba5f4c41d080128ee51c8be914752dae14a829116d5380e74589091d19380674c894f1d163a346e98e6b11520eb46ffc5251b9a378a6fece8b13a63a3206bc0d708b537ee3c08f3496d72dac5984df982960eda02cc05f00b2224a6fbc33d01020d12292cd830a49268e6c189a28a73360c29c4b159b062c52273cd8309cd15066c185408a33360c28c45559b0615526fac48307060efa653cadf0dc629da628cb231a163142448c4131669016e02f805b194e2242555cf410a963d245558b4f1e6a247c798886b1eb135de59585631aed1206597825f045d11f623e84811af137ce24084a69be32cbc25a8b6c9bdf2cd41c884028cab234432a4ded91a22ac26f5cb350702080620a840283fb08040fe84e2879f05bc1e74755936a1d526f2cb37157e230453e4de188661f7a58fce6b1d0a253c58c8ead163e3b045998ed5168a3ba45a48d4d178a247a325cb371192192a6efcb2500ba312a6eecb371602234453b4dd78b4e1eb43d24c699ba227444fe8c6887170e2c59a45d78bae124c51a4dd58ec22caa669cb35083a0ffa5b6cb2f19a62db464346d99ae21b646b94dd39d1622cc7464dcb9b9e365c5394dc994662fec51a4dc79302210c4334ad99eaa3d5c4358f3115b136067a88f5314ae36025d9cabb1a4121266518455109225d2363c6c917661b1a6e0c3b701c7038c5954dbf9656156c3788a749b7326046ce4db596a226046054db3960206dc0d185cb1a3536c62ce8cf50aee18ba6d4c4c70826367e06a83be9b1f2c043518d20857b2b7c4d584fb1a3615f46c782bc98cf2c046334a8f96022a3a6cec9ab0f71366e04e8b5e9b1f23a44944d8d8dde1bc422a4c2b985608ba6c5c5c117113616246848314f518e631986390f51360e6f8824b1bdd12fe25f8d5f1acd36067a8803f1ea518b659586eb157e158c07187ad14e9157e5238b311776157c2cf46278c4e18b422e429b853609fa6bfc413050e0b8a376cb2306ba01044e3439781b60e5a2dfc6ed165516ee2dd85bf08a935e60e681c916812fc64918bf1124935de5958abf0f761bbc6aa4d5d89b20e345414d599a96275c5938d7b1afa) (ReplayFast.packedGroup 6 0x379c3e08e6b158226b4741894f1d2e2c645908d911d7a3b5c59e8b2718de21ac7a08d4b13d23ba46a6856d16922ecc7a48f030a962b2465e4321966a12d459784b714962c8a18ecb35085e2ca209ec9cb18cd046659a84b5165e04644d58dc682332cd425a8b2707ee0fcc79f84b7165e3c1c5948b2307f636d421984fb0b862c940c584ab08563b6c2e38ec314e2302c4e1804106b211ec1dc8da9027a2b944d588271d262fc461087db0142000c18e811906420dbc1b64f439356371a79fcec3166a12d45978a7107f612dc5938f07164636d45e884fb1a4e19d479ecae5104e372278ec69908b93c1e5258b2e9d872cd42178b289d833b5c7744de983ce37a2727cd2716b937a659682690b2d18b6227862d076d2c5633486988fa7034c4408b2515562c8a1cbc013002a0e5a336c1a30cd90046008800f0fa5152658a854889cf139c2a44b17962a2c5a355c4e7162d151635585448a7b1aac29e4b219c9e2c826c9ce4f1d8536467278ec08a27144c6c944bf897e364a29ccde90a7135f66be8d9088f711fc23d45e58bca2cc26c7c8d11b1d3a5678e8b369cb73c1c59b4e33899238ca708ce95165d35963758d649c0f273472d46938b8e1a4a67ec1e11c0d2e867088b3696f30e2c25c8404817f008405f41ef83c607ba127c24b049d1d6e5bc8b2e871f0e3c3ad4845939e2e823eac5570fa90e564228cfc82c70e540b14ce399c62ca2379c6f3139e19d43f042a390520a8a0aac0e302a900e601c811f0396014c0394f0b968a36c24d1cf0b13450f961f183e50b253b2e0b88a349b633af476b8ee915923b2a27ccb2d0dba2cb457288011b6213e43e18c069e7737047404edb8242048c6828edb18820f8c1dc41338cea0372002ccef19da00140994e359c6a3d4a06ecb2d0afe0372645cae50cea322a79cca470ce228ea799c29904fd3cbe2c984e89e5b092c11f879a9cc30cb42ce410182022caa728ce611ca131ee01e8c7a9e433c843c048b99172268a795c3e507c6116a4b5c96b09c93a967528f50996729347a942fd85fa19a433c4bb390d62ecc7ac8f8d19653ca66ec85249e4f1b743d24f25840a01e41064d959b2a207a791cdcd155d3be677c85be9e433b9478fcec91da1207e2ce8bbb103e11725d9c6a317653c76241858908ed3c6e624870e9e332eec51e46df965a19d436f87389d4f3ba47534f178ce6167278ac27308a93c4e2bb892e9cdf370c6e288e11cdd0ce619c8a34986b2d2461a4f11966e120c23b8f09076d3c3e4058a6a9e1b3b447748eca9cf708ec73d4f0b9b2e22e2784c14b0b113c1e6c68de48e3f264c38f481f903e200c2614f0586d22d0a5aaca29144632e20d5c1ab16aa06a2269c4d31b2135666ac8d909d2f3a5c7284b798b4e1f2474a43d187a22de2781cd9716562b0c2a08e8b1d1a374c45483ac9e032c9c11f8e3c9df33be46e64eff9652357c637854096f331041dc4a0799de04ac676471f890a25643558a070a8a1c7c299466d83ae19b21dcc3bf16f20ee24d3c97b134e25da77ec26504713b6e09081231db6164a097c11f039601ca096cced025a04ba77dc1fb180e117277cc9fd1b5d24ce7a88f530f520fac1f48932800b001431340cb965e248431880cb09b1357606780d101a6052c6ae4ef7965e215411a81e901a50f6e40e83db14793bd66e1875f1b89397e6e18dc5042f085c72f4a45948a207451e4ab793462d9c55b4ef39376312a754c24d04420904673421b9b8637141d6821b042e277a5a7cf4919762d3c79a8f3110d63aa2750c1c91d413bbe2a58f489ddb01142f3450780be141a74fc23504961c1a5d0c6df1d3d0ed61dd8ba107693b8e7458e8d1ba63652770c51f177917ae2f585e69db705440ba403f94ae00fa769cb291abe31bc4094bf997f2149c6178cc09c77352c5938b291abe31bc7694d13964e08fc71d4b999ca22e646894ed99cfe13b209bccef026e33b271dcb27008238ea1edc3f107b5379e6f385389d2b1b743d6879e9af735ec6c844ed9d2a394217bc4ed17750bc617882f713853b4e4d2880a8cdb16bc336498f9d66263a752cea51ea53b2e6a68ee51d953b3e3398a470cd21d1434c4ea79a9a3a9a766c80b1b453b2e3c085649d8f202c5394ec58ce6295c3f24ebb940e1c7a712ce2515853ae655b89a31d6f2b046fe8ac29d6339b473f4eaf94e6388a756ce951ca23af2723cda31c8d3aae3d88f8d1d5534066808b269c8f36b46798db71c8d378e79a8ed119ed14966f185249d573d24754cf591967264c659412f825e2d024a1c94313453a9e5a487b1186b30d448f4ea587d20fac22d4ea3915230e223dcb2708f631046bc8ea1848e069a74fc6751a853a7602b80c309b916ee2dd84550a421312719c70d0e16092c719475b83ca38ba30ec75b0c3914561b985149d2719cc52b8a349d2334143c94e8f8cca1c3a744cad514793a1e3d58b2a9d0311544cac57b132939f65608ac29cf707d42ce85750b0139e659189c309b604f42c9411382262c926adcb37157e356a4aecb2b159a257273acdc31c62371252ac81f14a9359659781e30dc63594117496b92d627a456945739d1615cc746431f84be2cb2024c049063e0c722aac3bf077612342aa4a5594aa28d2739c81d1152223a738c263041939be3ac8b429cd32b545a14e6794ae28ea72ec2631241))))) (q (q (q (ReplayFast.packedGroup 6 0x2d7448741199646261433b8118921f37042fb48559c4627f459545e796562ab42f346939392398a2f3c9fd1c45151625a88c9166d14ce1c28d5088f703146494231914a360a0d7cb350b32334a0d4cda119e5060e59b86e31bc904662fb85b31b0d031e59b86f515ba17a4502409b9b5a046459640598a8a14ca01bc0c7164e0e1420a83ff109e060c0d780c7164e2ca442a8037085e0e140c1838f1aa231bc6a5841507fe213c2198beb13ae35ec16182c51cc63d847a08d97165629c4020823118a2209c4d58897181e219c02f829316a20b847518311063624241d68933013606a476489e91a9633e425f800b1b4a2c3c6d08dbd13a22c5c5f58ef11e622c9c6b78ca11c7636bc5808a730b7e3e347888aaf0a7201620d4cb2504d206a20d7c693164506a606d85930f19060e5938b29018e10541c283ff109e0b0c1628b2b03062cb401b8b29085e21540638b27082a0e141ff82c3058a213c2198431085629c4020823118a2209c4d58ae5112e219c5a882e10fb60c54749847b0771060e5918563130a082c5928183164626142da8d8683072cbc77b84d9049630fc2d581831aba179c0a581af008a06a242ac0c7164e10541c283ff109e34045918693164e0e1420a8b2b1a022c8c2b180c716520ffc427843314e22cb47a188271b7234ec4d585c7164a225c61f88551256078c4874d01818e2c9c20a838516520ffc6808f431bad381e02f8c0e9a032ca42198827018e2c9c20a838507fe213c5958a71165a2b947a18caf1a022c9413189b90afe36ac65c892f11423c5a6f9c4d916b5375e597825f1a01363e2fb8c669a032cbc49081eb03d21662349c9850d26361a628cb2702a20eec06f81a89843079c0f28d5097d704142938cd919862f964c2820a84632cbc59382311e0222024c7cb0102a617244b9491383c61bac552483383d6244a096c12d19dd091e29c854880b31f044c74037848e00dc59a80c710662c9c4c088431e8601625e0c9b50f9207ec5d648098b8620225d6c5f517d6147c30a4833966a29c401b8b29086610bc595883316592e8e4f18a3c96b703146104833959a210c4c088051356209c4198f3d112e19cc2fa4247806e3d0c01b80c713022c8c5ad82471b392b8e3e08e82954f079c5534059965e08fc67e80590fb126de1248df2922707a42cc4833926e244a39fc46903111c1e57f89b715c519be5e0873e89f32f8c16c845486f333bc4198cec848f2cac2b18acd0e0d01662e38058841716a473241838b8e034c02ccbad12e900de59a8a71018e375c01b805916560de41fc8b29085e10ac2188183164e010420e82e1130e26ac4334183857e381c5938acd1356209c433888d112e260c4c282930ffa060c24d829709e22bfc458882709f207947174183857e26ac4138897062a0c44593841d008219bc44682931d460b3c161859908d22e8c59380db18a2092c123824916821fb45968269013e079c247820b030611d25d1cb251356209c44b888d0526381c2908e7b1e762f8c79c8d948ffb36cc6c747ed8dba30b4387475794d63be232ecc9b17ca092c2b389c686f32c9c59a8059006e375c6da89ab10cd0d2e685845a852f172c2e48d2717c61ff40c241b18dba30b438940cb8cba196202ccb23006e16d44c28dd71b0d00de59a8b27083a031c597803700820de40d880ca806f2cac5918563159a2c9c59a8b2f1bae107453880c7130a1d5c1c5839b17460e741fc8e070e0e1fb40f181e109b22cb401b834b17060b9c14b824b1a02342c07187db0e1630b475787ff104e0162757cb25136a186477047ed964626143f68b25136a25d23abcb2719a62c8c4c28b2f05860b1426c87571b0d06c67578b2881972cbc11f8cd30586032c0d88b288fdb2cbc0698c3f16511c1e2e385a90b661a4c2d78b25165a115433187070496215459447578ac62b342e385b30d2616bc3f68b2d04961c1c3318bd108a9153656d87568a7b14f42a64dd7966a375c1c2434b86963aa2757cb2f073a0e6c593841d00822204118837903660042727c6751c5132f64058cbc9baf031c593884f1c59374e4258e4f1c5132f65398e24997733cc292462799de189c6764c21847e3bf25d9c1051349270e74c8d9087ef3b24562431d8066114a178c6dd1bad062e2768e971ba62b041d68e2282f315a42a141199656365c4fe8eae818f2cd425a80c71e862cba063cb27166a2cac25a8b2f07f612dc1fb8db5018e3e342f486eb09f6172c2e48152818f398c59a84b51bb204646d78d4b19f212fc59383f3063a365c6d28dbb031612ac1fd83f7138605e45968c0b06b22d9c6e88de70f7a0cd47598db500162c3c3558b2b1e622cbc7b08ef1096e031c59a83f305e20fda063ce77149613ec7418cc30b862c642938dcb164a33643c589d71afa32a40638da10b7e29cc53585251c4638047358ac1135a364474b8ebd1dae2cf45a28bb31d923b425d9ceeb1a9a1ec465d8f35127a1e021fbcb35096a2cbc25b8a4b16450c7659a84b5063a2cbc4d58dc686432b4c272431d863a04646d78b2d166a12d46ec8b2f1ec23bc425583f307f6062c25b8d4b19f212fc0058b271cc60c846da8c0b13860cd41ac81791d662d9c58886ab14960bc45e884fb198639dc2e185cb0a4e2c9466c8dcb1652357c71d89d7195235f463785bf155a369c67585251c46) (ReplayFast.packedGroup 6 0x116423284b5165e2e9425b854f0d122a44543800111a204b45938463089e116423284b5165e16d42e48d2716462fcc32c817106ba0cf42b38b0b13321f9c1318715040a02844d588271245153e60184fb16a20cf46fb856716161e6c5f9854f0142159c1318a91150e39143f3871705722cb473387330fca00fc44885548d13234425a8b2f096e1a2456d8ab08d131bac595412d825a2caa2f5c5eb0d113ec65948b7508b6059c5cf4fad8b9617243f9c5f708aa160c3f94f999192292a291c07f1f3104b609684b5165e12dc6d98b291f5a17242914faf812203d2291cb2f0dd623440a98abf0a453eb67d68b251b6626ac46886eb12da213c5b5829116462cc40198abf02a611a45ae8b7b16593eb66d988d10dd60a445988abf193a054a7d5c09d04093ea67978c4e9edf28fc7b74c45838e31127d3c433057e3312622c1650381263e04c8c4492cb10546fc46b58296131a2c6c6eb0f56259218ec58d072d09562c68a80825b12dc25a8b2f025a23245258b2304aa36d427d85cb157e1bac4d5898e84ab12dc25a8b2f025a232455f86eb109e26ac6d9883b02a504b625b812d109e2e9c591844f08c604b4598835d067a37dc046802d0b3104b65988b29096a2cbc375812d08c6113c5d284b711a2086420a83b7029609544d588d10b6a1c8c27b821284ab2c8c19a835d1e2e0cf4592808d0639084e6fb88be825b0b0c25b8ba5096a113c231812d1656084c597827f10521bac59888d113562b6c10c892318ae0ee405083c3024e09546fb8b5106ba1aec59142558772222406a8415007e116c12a84fb14362d4445f42558002171c2e18d2704aa2c9435a8b2900a61e4c5964d218866080210ccabd1a41084e0968285166102fe05f821304322d02690c8d11a413d1659787a70f861e7a79bc1bf02e2203c3fecb2d0f9232e22f4c6fb0df2346a02acb2908660152096c287058612d459780010bd21ff420e8adb119212d459784b7025a2cac5918cc71b6a276c69384fa95b310bc662471f9e823cdc7a28ad91eb61c7a7d2cc13066211727b2cf65166d3e8e4b988eb12593e865808b37096e2c0423b4f9f965210cc02e8f668ddb092c3d587ad0dda2c9a7cece31017d108e1b084229f37010c28180f2899f2cd425a8cd2867f2cc4267833e9f332cc405584cf1f293bf657a8b291abe359c77e4f979b4233ac6de8c689f2b02ac03f833e83a7074c5944b9b882a2e6a1a3c291068d3be62938af51ace35ec6d187ef1df22caa750cea1164d3e4e374854e9f231d5c29c48b99b5e22e271ace351ea13e3e4dc8575125d06ae0d58b269f130e2c1c28a7c9f0f015c2294e579cae1d027c2cb2519b232a44df474f8e9e1d327c1cb35070210bc2024f818ae2153a583cb3111962c1a5f0c82317c131e66b88d73165231e47a640e98142181408840b981d202e41034f7f816a02ec5cf4f7d966e2b6c6ee4f7b83c612045ab8b2c9ef326ec50d4055839601544074e4d904e393271fc8271372223226fce3f1119108e21184de8a6714cc59a4f77965e0984630822e9ee713ec4bb82db9096349a16ac2d505b6001a5d7c5c3175d3d9624984709ab73d947b98b3716563ddc1c588c11ab53dde2198aee9eeb2fcc6804f73870a10cc57749138dba2cb4258849112250f7e1ef83e31a09367e6cf83b69e8729342514f27917a3d0a0d8c665036118b63d9862c9e23098c78840c3818600ba76dc1651db52ebe3e48f268ab315645d74f71917a292a4decae113793dbe1f684529edb22f478b4f6596022cdc7b283849ed7156c4ae4f1398e21b6422e481f95ca1674789881e9ed315843894f6784d228727b2c2bf160a10cc3ee4f559d663d52203c41f080d3d8e2bf8b2c9ebf038c0a24f5d8cea35d27abccd108a9192e59b86eb1602192a7aac5411b613d3e59b86eb178f2afc64942f78c1e0adc17b460d8c262f1c3064d61966e1bd46b04f4d83a6116a2cac2690b2933d663886d919e907460e88b409e8f0f647aa4f3f936a38a406c4f3b84d2193a797c5c30b1e0df406c4b5d8b922d72795ce2909e13c5e4d785c31435242e2ce8567121535563738d549d0305c406e458f8b1e3a02788c17109c53c1e3d589989e072cb41348e669dfb31d477bccb51af53b867b089929db7074c0e147378e6e1ce45ee8b2c9d8715ec491473f8e7e38a217bca4114860bda757c05f00ba182a733cb2d092605bc10243cf89260f3a678cb2d092633c2732c7ab1c161e6a6ebcda11b97333c2924c7593ae31d46be44cd8f9213326dccb2503723cba6cdcb25023a366a32dc6710cb5357621987dc996732cc7a84d018dd61eac64847579b2e36843ab8b2a992728145ff87a2822f2c9408e811699231e6c5e387a098a31eb4316c5b50f35117e6e68538825b117c316412b99de33b4095812c97d704142938cd90eb6330a096cd351e5604b25e9ca3d17a628e2063c0c7166904ce5968ae50265145628a850697bf19cc7334bc197be2cb2063c0c7117a00da066c843165a1b745e040c7966e23045968b3714e2033458080c6955f2cdc5808d62921f2c8c6618dca8cef246c62441ad803a06b2066cb35019a22f401b41ad8036007c0d641199d322c82066cb29166a10cc59b88c9165a2b745938b2f16561b8c55f8a7d1ada0e2c648884f0232209c4ed89d9165e08fc65780cd164a)) (q (ReplayFast.packedGroup 6 0x11945978b2b09921eac5278e3114ea197c3f98fad09d6300c05083a8816f131c0718b2b0f5602da047c295096e12d45978031166204b45938f9916463a74199808108c600b42298469011e3e64591815f1655023e59587ab149e29d432f87f2810312dc25a8b2f00622cc40968b271f322c8c74e844f04aa159c040802d011e09542b384b7096a00c4598812d164e113c156408f8666114c2348b2b0b1a1eac0478a4f01c6197c26382950fe50ab60008b2f16560df437587ab1a4e197c05b4255896e12d45978031166204b45938f9916462344231844f08ca0ab412a837d096a12dc1568b2f00622cc47cc8b231d3a0ccc468845908ca114c24d802d015601ec15e8c088757000459786eb0f56293c55f882f08aa156c38480e30cd60d1a1d4c71718110df60008b2f16561bac3d58a4f157e20bc22a855b1b7e25740718347850e131a12ac0c104a90cce25a8b2f0dd62caa156c4b5165e0ab43758b2a855b00c459882ad157e2caa156c8d1096a2cbc2e485cb096e054a12aca8104aa028449c8332806312d459782ad0062172c2e485f680630ab45508a8d025a2c9c22784b5165e0df41a3802d00620d7474e82ad152a2344231844f174a12dc1d4846908a61664142827f067a20a44d58fa287530ab42fb82ad154204b459384b5096e293c595437d8ace2c2c07580e30152389a1a3c03106ba118c22783a90062024474e82ad152a2344231845908ca2e9425b84fb11d60d1c055807b18120e5c39482c71356114c496837c875337dc148437d90522e2a1a3c35d08c6113c1a34031896e234427d8b2316a20a4401884b7096a113c231812d164e23441568ba50bd20df46fb802d0b32104c4e587f886fb2cbc550862d0d3a1ecc546846916b22064713837d01c625bc0a6856714e90e9e4d586b2806312d459783a70062210c4d58db3107617da1d3c9ab01c6234422784b71436389c25a8b2f025a2c9c3308d271042236a1bdcd230f190d464d58686863b3b9c3c042ad825a2c9c018844f01c6389c3358b2a842b38a46504209930213ea018cadb006103ae2b38b0b14e9035659182850516036c22d8593028100c622780311c4e234425a8b2f096e2cac05ac6eb1a4900c625b84b5165e00c459185b5055a2e9420982c7080500c618e802d055a12dc5d284b5089e118c0968b2711a2153c10a80d5041202d45978b2b0f561bac06d835108b600c42da87531652098c0298db91376104c4e24031863a02d42278463025a2c9c4688215165612d459786eb01aa0ab41a8845b0b26153c01680db02aa056412987ab095605040478b2908a6015c0188af701d6093a1a8c28b16c60d4456d80ec866726ac494431d889e118c2a7821501aa02d418e80ab00fe0cfa18ec4b5165e2344231844f096e0c7425b84b508ca11640968b2716562ca459786eb11a2118c227809106ba0d0403d839718120e9c56f837a863b2c8c2da82911bee2d4427d42ad896a1194231854f042a035405a8b2f055a16d42e38b23063a263c1d3431d935612d459782ad0b6a2c8c2e383f307f6035405a84b7165608542a788d108c6113c2328ba5005a0ccc22d804d08a60e5c18e80a1104e248a1d3cb230122008c231844f08b211941ae834100f602ac5948c090e521a8a199c6eb05162d8c09f8219077d0ab64d588d1096e12d45978b2b0dd604b459387ab165213ec5a8842f180620bc53880d5042a153c231844f08b211941998469055a05c427a42ad855a2c8c74e8453005a37dc14842ad84c62cac60f855701421f9c38b820484132cbc59587ab0dd6293c2e1882f1806182430286bc81ab04b459384b5165e2cac3d584b70dd6293c22c8465164a170c417882b165227bc0968215165612d45978b27164a1eac25b85c30dd6300c4178a4f11a22e9406a84b5165e170c4688463089e2e9425b820907f60fcc4da84fb07520eac50d8b511f2a22fa104c209074d035654283f301aa180c19982ad155229d2542c4b5165e2c944688ba50412104a4f7cc09014226d435e42098b8626bc4e240d5936a1af205ac12d164e12d45978b2b0f561bac22c8465096e02d405e8a8508b22e9405a80d5096a04b45938b2b08ca12dc05e8b2f0dd62ca4010802d01761eac527854f11a2113c1048c671eba2af44f783f31efd27be1df82950fe63eb423489ee950b2c942e18c03105639c24f7cf8713dd1da61488da88e532b7c25a8b2f1b6626ac468849b005a0d5440089291042310a351cb230b260d7406d8d4708a50dee1aa89ab165e16d45c78929125a0dec2be88188c8726bc3214215842a12d459787291b661a8a10ac729042902de05b8b2a8e53208446884b710962a1447d86668d13104c3fc45e99f322cba10ac12d164e12d425b82151806234459785e90f361eac59545e98ed213ec47f88fd14e908562a7812d164e116423284b5165e12ac2da85c30b92349c5918b2517e6126c32c817116561eac55f8c4f13320c743948453165a082405e8709122205542b3821502b2094c1278b2306ba00d44e3454f825a2c9c25a8b2f096e00042a785e9096a2cbc3758b2a8bd3300c2e48bf30f421eac595454f896e12d459788d10a9e1a242f484b7096a2cbc468854f0d121ddc56d8ab08bd317a456d8ab0950f16345954689957e2caa2a7c28916521a24548800111a204b45938463089e) (ReplayFast.packedGroup 6 0xc7c5b4882d16592e363c083f787ee3b9a5c5cb25165a19cc4164b8394e21f7a559cb250afe182c13187c712422d0c0f1846b156617e2416c82d0afe182c39c826303c624825b4cb2f18c22db218fcb2902e219cc18f84e290732da459243318ce61bf43698a8906610f2e0b887dd10720f2c27a4b81904e22342198b2896d33e3c2ba82df0c252c2e446843316512bb653887de90770e2c2fb86bd10752ba62e3878f046d2b662cc8462957718e471a49b38b6a2bfc4d98d0895432c9c5f986c0952b2cd41658cde95232cd4217839108092a3659a8d5a950f2c8c2c98faf08b52a16594842f197d29f6022859a94cf0b145c6499b964e05440e381aa8c4f090411d8ca90c4e2c92462c50b0f6617c23f4c5f50c290b0616f82c10c190bce1798bba874f02841d345138a2635c425f8cf91a9635245c08d728a1b2cc4591835d1335125e5968ae9092d0ca659888c50651105e20b8a66808f2c9c28680468a032c8c02185008cbb2e0c32e4297917a0a5a171c2e3164518163028b2e81031fa404047ed9aba2cd23a7c7ed165502a658580a888a311443a74a7b95b22cd2534cf3b165128066908b3493df311459449b7939a2f820c2c9cd030926562178dea8403080459a498f9ece2ca24aecedb165113362668b2492b33144597439997d22cd21b0c361136d0bc63e482f082db0e640f2816c8ef72cdc3bd8aa48f472cdc53d8bf70f45135626a8b2e87e70c941f944238492108a4aacb9b164d251e7d38b348cdf2cb4337873c81d3098c074460d8c1a2c9249fcd2f165d24e66488b2e87db0b2c1f648c3918626520e9c1d31db924a65348b36803f007c00d8c7891e300940108c7891d7098c3e4820491bb237460f48db965e3184643406384d2018c5d540899646047404480f491231a2c42986148aa315447c0482b88260182414c5691dca3b9c4f48eb51589206e6498b368f333994597472995ca320238fc49f14c9035e0e0804b01ad1c1e6498b368df72b6c49646f9909e094a37ac3871aa11af6427889107fd1abe4278e2c8d532cbc351cbf31cc91a261828f148d0f209c60740ab80fe01d4103407b815601ec10341d39dbe34dc619400599862c8c66b8b25101633346b88d7318e2074c00242eb90361a0444788a905d51986592861908ba15d430946518dd62af453d46098c122caa078c19b032e03c2316c283053518262ae8a008c0b0984630822e8c071074172443b887625422f4cb2f0f5a382c648458d815601ec108404b8382012c271454f8b8626d406c44d58a762f6426a451b82e2138a26dcb37160223446b08bfd19b9134655e8a7c898f2cbc26c80d3187d119659a839d07f9118e59a8413070a0ffa22ccb2b0dd62cac33587ab1949113e6ab845287e7023455343bd87160ff21d5cb011f310ea64d58adb104e234462b40a98ace02a21bec7c914de1c1a1b8c4131c390d1e5828b2e867f213c1054333965a312436e8bc0857b3b5c59e8b45169226c402c8af113260ab67ac8f490f623534140cf1f1dd509567b58b2a84a72cd420f83fe849f123455e8476842b1e3427480a113762b7c4688922823706e4312811b08b5082649f8947168506163fd8184825b078c0f085f882132cdc3718add0bf100c60848d06805b093c0968b27096a12dc5978031164a170c3cc88d1089e11642328ba516561bac3d58a4f180620bc5948263005a33c410681710dd6170c5c489af151e0864427897316a2104c20187f914e22cc479784f4805b04b459384b5096e2cbc0188b250b862cac375824f005a2344227845908ca2e945c489af151e213c4b98b51041208643448b3084132cbc2e18b2b0dd6300c3e68b290f5620bc5a98d010f32082455f85e9164632844da821509f60eac427846909d6156c6df8b5108a60284054870d01c61aa4357803516d21d8c5c884130a3624241de8a6d1e85093e0968b27096a12dc5978031164a170c3cc8463089e11642328b2b0dd61eac527882f1652093c055807f135e2b6c7d4833e849f302405089af0d7900b60968b27096a12dc5978031164a170c3cc845908ca00b45958b2d165e1bac6018b2904c605a4792418f92aa2b4c26889e91d6900c60188b28816f0a0414d408f88b60a3432840819df21492018c4b7096a2cbc0188b31025a2c9c7cc8b2308c6113c74e808f0ace020405b8b2d04aa2a9c1be845282b326ac40040b780622cc446884b7025a2c9c25a8b2f010236cc278884b165e1bd415e869b1cca2caa040c4b50102023c0188b3111a22cbc41385c90b962b7c4d5892d11e2363a040c4b5165e17242e5808f0ace020425b803116622e940968f9916463a744688463089e12ac2588b2d154e09542298001016e0ab45978f990b92172c693849b02b22aec5ac8adb156105665918b2d154e166474e845301c62cbc2e185c71ab6104c14383bf04fe36a4093859309b6092c59581550e1e056c0ac8f9d06e2094c22d824f00a6063c1b68114855b0d1c55d8b5915b62ac212acb2d04d21164232802d02d23eaa047c4b7096a00c4598812d164e113c156808e82bf3aec38f8aed1e8e256205bc6fb0df2349c68d408f825a2c9c25a8b2f150e12d45978031166204b45938333089e02dc25b84b5165e00c45988f9916460204231808f02be2caa047c4b7096a00c4598812d164e023c14a833308b2))) (q (q (ReplayFast.packedGroup 6 0x4445948d5f1c861d5c53985251cd6253c7428b191642234425a8b2b05fe0bec7988f8b104e26ac56d8e77111a225473f818b1b26094c75e88351259094e5108a0b1e823d4c15e421588ce213400485c70b66172c0db81bb1946096c1448b5112c62cd45928b23104e26ac18f82150586094c594421583c62cd4597882713562b6c63084d9165a2cac10a8d631132223459882bf061e0dc218fc5c70b9606dc0dd8ca3164a30fc594411182222bba17fcadb12522f6c53b42fb93962af4494418b89da062c4548e8a85eb092c36042c99b2220b215dca7111190a661328b28851326ac59a85b31646172c426882708ce199c5818289165a0a641618b6916510a664268253165104461818110851306dc0dd8ca3164a172c2d98b2304b6171c42688271356085444682bf1652094e12d8c0f0802104a10acadb14e22ca47bd8c3f07fa2cac1c5846b01662bb46f281090b322cc4074c08d00e20d742fd4009909a26ac46881bb036e36cc597831f05fe2c8c0628253165a2cd40048b2904ca08540748ca304b62d5c30a805d129a0a245978b2904ca01742288a6f14da209c4d58adb11a2258c4c4897d05322cbc53882f515da12d453b838b0806104a14ccddf014224bc39c864d08863c12144c66716062484058829915d903a61448215063e36cc59780091652099446889ab166a29bc5368253165a0bfc59180c5109a2b6c13b827309e6367430a8af9160625f402e8f7b08a22cac6248aed0e721cf417a80e885130c7c6d98b2f00122ca413288d114de29b45388253165a0bfc59180c5109a2b6c2798d9d15f22c0c4be847b04663dec593824b1656140c5f68c4900be147431484e3037205c439c883d04b3199436886c8842b094c59688d105fe00246d9831f165e2ca41328a6f14da2c8c062884d113a085413b825909e63674581885d08f608cc7bd8b2b12561b341d485f4842b002443c884d11a20a241298b2d11a20bfc0048db3063e2ca44d58a6f14da2c8c426825716ae0aec2bb82c9165a17d4339889d165e09940628af916061d3421a847b04662c9c1258c4d1656199410a8534859321844bb42bb904e26ac56d88d112450a266ce885f098908561b586c8801323444d58b3504a62cb418f8db3165e0bfc59180c5109a209c56d81a3036e0a24004828911a226ac59a825305fe2c8c18f8db3109a2bf457c8b0316522cb459780c5104e2b6c1328f7b187e31741198b271656092c28182150592107c42e8f831b3a096c4468c0f00ba0cc442c85f50cae3c4461142159132225c02f8521086625343ef80b1053100266c58d1b12ee096c12b898912fa260444c888d16622284451885d16520994607805d042a048409183670012188c0dc859316ae248c59780c515b6234441e80e905ea0bec07684cb095e18c453b838b08060a3c50983e305750d9e597826500ba114421a8b23165a209c59780c504ca017456d88d11e2218941ef874d0966227c2fa874d0da2186c1b386cb0cca2caa30dcb4314a21a643328b2a89672c9c6648c2f03c6186c39c838b01d20bd410044af849608fc36b445182e2253221ac89b1142343c59543df913e2cb44d5857705de0dac22883670e721b0c0f1823f15d10bbe2bb86ad125d0b2644f8b2d0d861b5c2fa8577184624bc1b586ac85330bd451f806d1bbd0a2646889ab166a094c18f8db3165e0bfc59180c5109a09dc13984f316060a240f188271132226c450888d165a2cbc56d8b2904ca303c02e87df129a2cac17a81711a1e24ac074873885132cbc0628c3f1651094e59a8db3063e234417f8b2304a60a245978261018a213441389ab034606dc6648b270a060a6425c82371a3625dc125825b04ee226442e86d7075217d214cc8d105fe2c8c6d9831f165e03141298c8716510a26129831f1b662cbc13088d105fe2c8c062884d1356068c0db8b29166a30042408cc9097212cc5938d8b1a3625dc281825b04ee26045988243049629c446883a7104e26ac56d8289165209840628b5f1b3601746ef811b05f60bbc076828f07bd0a2644a885d0dae0ea42fa4253863e36cc597826111a20e9c17f8b23018a21344d58adb08ce068c0db81e303be077463081e116562cd45068253097212bc2598d6d1b16346c4bb8d6304b609dc12b897d16620a245388a6d14de2ca429a88610c2a28fc02e8a01080610d4593841f0daa1ed2144c289104e26ac56d88d1113222344518b5f075203b42fa849f0b260a641ef42539b662cbc18f80c50fb21f1c6d9831f165e098459a847b018a119c0ef8a0d11a20e9c42688271356092c129824b164e140c6d98b2f166a119c63088d1109a209c4d582c9112e2234139825b1b3a217436b83a90be9094e3ef825310922c9c2818b350dae09cc5c0484990920ea42fa48499132225c02f852102211ed63da86c2905b3af415e43df89960f7c15d42ff931616cc6ce411185fe04423e3cdb3165e2cd40ef81dd0b322bb2366c24b164e199462686bf0d9a14d218fcdb3109a209c4d58adb11a2119c0dd81a3036e2c946c58ca30eaa21242908afd15f22c0c591897d166a20e418f8a7114da2ca45c1882d164a0be41648b69165a15fc497860b04c61f1c78889211686078c2218738905b218444a431f966a2c94290882715b6119c6e08899113e17d458587df16522c9459782f90592) (ReplayFast.packedGroup 6 0x26d415b455593fa0eb459680031c2e116a29ac7fd1cba32e227ecb35147e306a262c057165112ce59b8ae715ca11d40f08b2c895f15dc49b892e894f2cb406687c9180d122e59a8a3f0fb911ee5728443904e28d21efc58907bd10d659481c116c2070a1f2c57f15ca190a1efcd6f16610f2e36e8f0687772cbc0f18e8712710e8e592857f135e1f242e18610870731c472a8c7886cf234417f433187ca341218fc1e103532cac6cb81a8861f090c25342fb88aa208464442f59646047470a42c994ca000c0e9416781ae059c22d427184e22cda15dcc230be90a3e2fb8f7c85132cb46d689fd1c8109de59b84d90ed909c65ac8abd0f45094e6118c3a8133022c04c8a80846f2b9c5fb87be846710547c14181885610c45a0417596561574674412b91421852088ca91080a29c451940e1909e210c20e804113c1037e4508c5e81630a3c265833a81372cdc24183831ec901b627e851d0989002646889ab109a04444ba8b29046e2cd412989cb08262a64544838b16022cbc581884d104e26ac56d88d107fa2ee45388c0f086210ac6e0805f164a09940048cef19522c8c4c285d30bb22cc414885550256122c72440098012330c66080c5046603841bd4009846e2c046ed80091cc6094c1c589cb166a2cbc5dc882716060ff45388d5f0a26002c4268dc119b2041477e8da7161e1aac59282651356225c20c8c0f0a3a017c73b842b0862104c1ff82c31f062a6c7c58f3115322a247788f6115f22bf456d88d108ce390c6d18dbd13a2379c3de8e83163201b473b8ddb14e2357c289884d1b8233640828efd1b4e390c6d18dbd13a2379c3de8e83165e2c9413289ab112e303c28e825104e6017c20988d108ce026c597826502e202b40b480b10da62cb411a892107e2092c591898516621a1474982768137070c1388c611b5a391c5958d97013614946db8a731cda26b4700818b1b26376c5388d5f0a26002c4268dc119b2041477e8da7161e1aac7218da31b7a27446f387bd1cee3a0c58c8b21165e2c9413289ab112e1064607851d04a209cc02f842b0862104c79888d108ce070c1388c61015e2cb46d6809b1656365c4fe8d83158205d479888d1130a2dac75a83bb1d7a3a4c06f8ed719c2299459e8ac31e1505d65918caf1e0203146a4823306f608f46268243024634145328175094a2ce41488621168a3d52036c59901a6236c61f823306f62cb46d68e4700da01c40358b2b1b2e026c12580fb1b6e149462589fd1b0629cc73689ad066224447008143031629940718b211b262ce45a282891bb62cbc7318caf1a26314c6a484a5030218841488f5485132c8c4c28b6b029a2cc4245817484ef182422e4271846a392c541824b164e038c3648c130da230f422e4253846e2c045978b3516062d44426882713562b6c233825304e609c413b884d046e2c04581825304e62cd45978271051226ac15f887b166a209c5948c0f04ca01741e584e284ef223453883fd1652099413b429991e23382144cb35104e26ac44c861514e20afc3ef427184e2335c08289ab104e04441298273046e2cd458180091cc621342338b291abe3bf4607840508020afc1618e77111a225453684191602376c66b810515ea12fc0058da7161e1aac5928ef11ec22cd45818af915fa26ac56d88d11f060e145068f411f160aec59a8a0d0832234456d89ab104e20e45928b0316020e9414c8b2d0afe0a245a38cd485773cc415d882710722c942bf8bbd125e182c5a383ef06ea11745a1867314a21f9215dcb2d1b5e33ac5b482991bce2c8c66083a10f7a261466d8e431ea23a0c75a8da30b7e2cac6cb8b191b6e14947008a730f1639ac6c88e7f03160ab675e8ed7167a2d145a482ad123d0a665b488db164601bc5b84289964a2c0c5808af915fa2b6c468857f177a2acc339892f16460fbc30c4271966a104a129cb29046e2c045978b3516062be457e8b5102220024426882713562b6c468846704a60afc5ca82c31f0609c4132827707fa29c4607854d09ea1474189840c84e32cd45a8884d104e26ac2338b250a4237042628c0f112a20e45368045080a283413882a108322c942bf8bbd125e17541f78b2308ba2da45c54271965a2da446d8b2300de01a44c286b9029a2cc41d18cfb04e2274a13bcb2f070a2834067822f03c601c40358b2b0bf237942fd8b3084e30d540764261964a098c12f8f630c15095e61f81e308d613445954253846e2c0c42689ab11a22cd44138adb08261f7c1ff8c111f06303c32b854d0a3a0c4c2064237822206dc0d18d1a80ef01dc604421584e222da088c0091cc621344688467037606dc2e385b30b96328c12d827704ae2c8c6618b2f1bb62c9466c8ca90a4e2bd425f800b1dfa369c58786ab0512258c7788b351ec2085425a8111165e2cd425a8f8b1ec23bc44b18ddb1cc6330c2938af5097e002c5918ca91dfa369c58786ab0b8e209c4d58adb11a20a645ab8d6d14ee111c1c589cb1e62104c12982bf058639dc446889514da288450584191652357c7a08f531c862cac6b185311d6a143407189a104c214a46308417046e332417a42619b5a36ec6348de70f7a3a0c58c8e470a4a39ac4a78e7f1642026c5608e970591094e59a84130716209c129838b17722ca2129c2bb080504465968daf19d60e9c1308de71656365c3de82ff0716)) (q (ReplayFast.packedGroup 6 0x134c6d081f3167e20dc341826902e6070c0e581cd16ea029428f867e9713134c144467f94e202cc5938b35086238fc35780e1095619fa5c1c52713492e065958b8101662c9c59a81f1085e2ca25c0cb81165a07940f3859916692e065c185271986041466c8b27163e2ca45fc87ad0f922e045c3cb35083a2a425c1cd591c760a225c0c1e3096e2e1c3cf44cf966a107426783ff096e38420dcc2c3058a06e25bbc00f002e06e25b8c5b51c212dae59a841d08052d7e2da89ab1a1107c659a841d0805024e594816f012502ce05981f109a60a2471d810519ae149c5af8cc096c304cc5b24b5f964e2ca4019800d0b322cd22bccb2d0af2033259fcb2d1b5e07846cb8dd91bad0c7e5b289d083e32cd41cd84d3037107be5978ddb063e14920dcc4d91e522e4c0d441779ace35ea0b9c4e31bb214940f981b909c607e40b981ef02ee07c20f9cb2d1b5e07cc59f4b59998633325abcde70a720c7c6ec4b3f9b86333a2acc1eb03ce33cc79442899656365c3ab8525051207846ec4447964626142d785588883111c207844116852c7e082852719b216a4661427f858609fa585ca710fb92c0e4e58f7c953f0b1454f4aed8f963122524c5c90b960b6c17d48b388ba17d4459837089532d0452484a895632b6c4608ab08e072c8c30c87028eab04142938cd90eaa330a3c1c7830f0a25b2410cd2709e5205e4d5882112451fde40b87f719112ba64c28d86958736ec6e84ab39cee272476c4aab966e078428d43838db20e0a46fc1f511bd2a061428c0a800b269400245f18ac617c246fc21f11bd0e6659a8433057e0e621e3c38b14e20f1c51e4a7797762f4a17bc2f71649298e0b281c70869069607181a4919b1dec5528b31119a371a528c7b31656382c335855714e904ae28f812a84432c94110851f056e223a0b3cb01171101e6596816f009633c4733807902cd282e01e81cb034d27ce02f864f16690bfe17f8b3693a3262c6ce450b8a162c9a228cd1d08a126b6149889692ef272c52243c98afe26bc1e4496f935e1ca20bac7ad02e9258e22e8c2d0aee1d0241ecb2d0f9215fc63147d394e210cc3aec9cf1356209c2dc8be31c523702391c9ab0e4516e64698ec28a372cdc249877a89af0a0c79940cb8ce2032a225c1cf0da22c9a1e9c8af18290cae5ba8b26861f0b74493430980be29c4271422b92e22fd44b742278866298a112c189019f0e2c7be407b965210d403d8b74804f146c6a140198032009c59b8385166903261048ede804f00641c585c5004e03240378069019e2c8c5928b0111a226bc55589731662053459f88b6804f006411288d1160200642e289af17123c5c4b9884f16a2009c59a4225964a03445068b34804f0e1c1c48a0d0fa6009c6868b30814b385c4ef83ac803308b411582270b8a089441e884f00322c9406280cf1646029458087910f2a1dcc59a82bf172a0cac1fe8a711aa22cd459b82910ef6120c3b68ae711aa26ac2dc8c3d061235443e78b288613209c446889718ae248c02f8293014211741e98dc917760c34184830f14790f4e1378e1f0d6a038c0568e93164e070c10786d11baa0ca2195cb31130a361a194c6c90bba1f9a187c9e7122102962e2883d109e006459280c5061e0294598430f9646261445e896e814b20f442785c5045608b427980a481ff109429840a5966e120c23789ab1a3d006600c883d109e17145808b88803320f4015884f045a08ac11385c5044a0f4c59180c50192006441e82bf166900664da8b3507fa354449482c3172a29c471e87910f2a1dcc59480ff1aa22ca459b848316620c3c22583291ade0cac596801902d20814106807901490c3e59b8483166212344da8b3512521e445528ae71b0e22f4594896311d203b207fc46f08ea235457388271c7e332c61e8c5712461ca428f830f08ba02845968d41165603fc3ae866505221c3c59843d387a60afc59a43d3909e26d459a83fd12522e543c887950f0a1dcc4bb8a71136a2cdc3b6877b0522108446a858915ce2c7c61e8b5101fe2cb41e9857f18c6135a4bbcd3b1661135e22e86190a3e185a07fcae714e230f469588271c7e2ca46d58c5712461ca402f851f16ee38bc0b480a1038611740718b271a821b4407f84d7062a06024b1c14f15062ddc740494f94e21012496cb2717e629843358c9e90bb217c42e86c09253347c06c876d1661247e4c58f271356367459887231c1d0ba669d898b1662383c58f41d583aa2d02028c05105d122de24684830f4504c6098809101dd21ee1ae804116e51026209843308110b8e53e82e2909317dc17f483d845a058241cc55718fd1a36421868c8a17142c360482d9aaa2caa0b0cd4f166905260a481608ffb0afc59484330fb91f1e59587ab04a91ed60d181b70e9b38a44d5888c8da70c2436946d795ce2b6c5cb8b36862f0c5c19b871284cf0a5407189f304cd1b4e1868910856f0adc30782ab08b91b363358aa08d9709940628243848608e2361c02d15211ae673f818b89da062c7464685857e3782333cd97165636dc5358daf0c9b2fac71d45559cea1552055c0ab16e9190e7ba8b2e8c63213c650462397aa1afa30dc1050a4e335c74e8cc08873223421c88948c232d447b946099652015c53445f9896a12dc59785c3180517662e2896c86a3212c1a845d5858a32622e9cb250b86) (q (ReplayFast.packedGroup 6 0x374731884309e5186e6ed84e71bce365c7cb40f39bb2357c2898b2d1b5a1a5c5f584e71dfa03ca002ccc30a4e0012073cd5f0a26134c4098dd909ce379c073864d0fa9169646c8d1685e32c3c1784085810a0cea277cde709cd0bc647c84e681e71fb46f340e79b4e33aa06ec0e7162e03746a58cf9097e365c6d284d31f2d039e06e8d4b19f212fc0058b0f1b2e369206ec0dd1abe144a06ec00b1b2e369458786ab162e3e5c6ec8ddb165611440798b3703c223946ed8dd9165603cc1788b35160a1e542288b3703c22ca46af8efd04be186c0828cff0472336466b8b6f01ce352467c8d6701ba35ec0528dd11b7636bc277884d0b492396661852718ea2ca46a4825f047e006411c84b5166913be4da8ddb166a376457d8aff160a1e143c88b3709de23544b38aa703120ff45388b65123a322a277c82712dd0bc62288b371abe3bf40828cd919ae0bc434d869d166a33f46a48cf91ace35ec0528dd11b7636bc5b2882712dd0bc60828cd708a20bc46d78dbb1ba202946bd8d6719f2352467e8b3481e723946ed8b2b1602114466c8d5f1dfa149c2778755198636bc1d58dbb166237440528d7b1ace33e46a48b3501e6376c2e1816691cb041477e40f38082213c07948b98b3235fa42ac10515e90bc6082852719b20bc466147d59b4e368c5d844ef8dba1eac0828527163e336466187c909de26d434d869d0b061f544b44451965a36b44fe8ac281bb041466c8b2904ca2cd415f84b51ab6306c598818907e62cb436e845115ca0372052ce75003e1b6405248138016369c58747ed9b4e36ec63446c7964a336465485368d2f36b4596800b16222c3c4fe8d991b490d3e1a78b268caf209c37d45db960a2a5474a456b82d2070a274c4ed06ca338447889a2866f204c19b44cb9cee39fc560432f931616d411542db8d8e2c9a0a0c3810282195a027cb31120223b447b804e84bb242471c4153801a16d459141418626153205aca6d149a1532054c68b168629b444b400d966a00b456d85c5070a13a40068db31602170c2e485b511a226ac07681ef05b63eb47b980a107262d444728b31090602a42e285b511a22b6c07685c309d23eb458089ab1ee62d444728b31081e0e4c1d485c91b662cd459586eb016a054c55a8141065e25444ab856b10d21442054c8e51662103c14a882716c60cf46fb84cb069a0d4c59580a90dd6054c55c85db04ba2ca22edc5110a1a15ac4d0425d964a215c2ed885900ba10cc12e45db964a225c30a8a71129e017c12ec25d023505064728b3109060a541c280b106760d543b48b2508b6164c0a0400d91a22c9c59a841509d20e14413802d001a2b6c58085c30b92172c4d580ed1a4e0b6c7d68b250bee000414a894f0bb61bac59545db8bb6054c4fd88ed12ca2cc42298f6f06ba299c44b88570d2d13a659a800d15b62ca424d88d113560e1401686bd0b320e14413802d09d21fb41c2802d19c91fb63f685fb935a321227acd5b166113a64ed8385005a19c4585880709e90dee27489bb06f5176e2468d8515622cc219bc8551171004e5958b270f56199438783370d9100360068b310b962b6c23485f711822c046638b2a801b11a42e585f711a2170c59283f3011a0034009858916562cb4633835d0bf516de2db85db10cd277e69a8a0713be254a0afcf311e6a31f44c9848502be0162509c99b0b2509b661687e684bb09741368a12977b208c088493d959224f25dbc5b710cd2eae0168b051e9d0ae615c8bba9737098c12f8c029733213c4ba4821960220825cbcd5f0a26002c2698da7161e330c2938e3b1b462ec46f38549163a2c8474c8e830f821d5c2924b91935e219a1a5cb27051610741a5487190e22cda3d0c7a117961e721fbceb515920fda5c5c1711e7926b64d6888c97130e2c1fe41fb965a1b743e481fa95a331bc5944ac1973213b2213c5c70b6a08ba1b2c4ed1d2e38dc560424986ca092421344379652017421b80928d8b2b4459a462395ca38121a7c6230d890d261a783491af11ee64da87b883832ca40e18e0703812e0615f84088d6f017435b4b77804a008400e842f1f6120c659785b510612abe59b864b17fe2aba59fc48d090604242fb8b368bdb2edc2f64b1b87e6062258cc4331ab611942c48b308a072c9c0dd81a314c2140c5504a6395ce2b6c3bd4a0b8a7a12e402c412599de33b469a81251bf926f61268dd4929b2ca402e894c90e30e4428d47cd94de1f3457f89bc8d1f2cc401b829510e1082e347820a91f33e5c6f34473896e25ca238c473174a11c241bcb3507322e944a3430380be0c0c340471f81421a52270cb9309c11a0e5318b288cff282c5934559995a2cd2267c71f03a50a2659384ff179d03260648edc83e309443da41ef904e23e205ac9cb016905ce58c8b1b1c6e3a0a059c0b319ae04146ac8e3b051102ce0598cd9020a356471d8288816702cc66185271ab238ec14440b382e6134c0f787c90b4e2ddc0598b271656365c6d0855903e107ce4da88231c5222320f8cb350b32133a0b9cb89165a2cac2698b3f1c2e39d45968b8109a638ec2938cc103e207840f381e51652365c6d0826900ba05cc2198b3483e32c9c5968b2909a62cfc41b8683016607cc02f805308b607c40dc8b3483e32cd40f8842b0cfd07ce5938b81165a07840f381e516562ca46ec85251b2e) (ReplayFast.packedGroup 6 0x2e0c76341f197e620c2036cb29139e288c0f78841117a38a4598806d04c609a45aa8b2a812712dc06c406d966a28844e78a23144e07c4036881313562ca4514838b03de2d94203805f0a3a024c39b8b2b185a0e7c4a38c38880f2ca44a387b483e32cb4534843703de017c3da8b6480db2c9c0f889cd139e204c59a89cb144e288c510838b080e2c9c59489cd139e349c4098a271452288c510838b17ba07bc4208b6517e601b42ef816f0e722cac4d58b35185a0e7c61c82bf0826100a2efc4e30bbe017c3da44079652349c0f7884113562d945f98407079a138c02f8eaf0f69101e59b877b096a0f2c59541f1965628a40f18a2303e21ce451389ab139e101c7148be3165a2ca44e68d27166a272c59b8a210716193425a84b702722c9c53d89471012225c1cf8c2c8c9b204c1c583fc846308c46164407944621020f8cb2903c6204c59a89cb166e288c0f381e103ca18245958b930b3221041c58a7b164e2cd44e58b37144e28844e68be3149e12dc203864d03e20a7c6ad8b309083234c0f748179356234c4b64813966a10bc594480b8afa07ba404c84f057e26ac4d648059c3e367c68144259b6e117a066ce6313861f546708e7f11e2385c7358ecd1b95003659a8b37070a10942418291174237e41928532800b03340028b35057e003459b8b0508c504160828d7d1abe2eca3fbc6cb1d9a2b446a442f1961a0bc2277c6f70eae2c3c22884ee8fdb1bdc3ab8b0f19d613ba013c9cf004d095e1c582568a6f215429b47d59d3636423e0ce9b1b251ef674d8b208f733a646c941738f8205ca3cbc7c11d091dce3de81728a73373c29c45259b9e1492289c5131b4d002e289800a897f12fc6d24757897e369a37bc4bf00151b566668a6a8da3333453946cb999a368a293c52713ad1b0e2938af4820b04144eb46b78fee115203cc07916511a5e4288b3482830e2c0a044e189c22cda342c849166d07ce0f681f28443087c110465183462942147c28f166d102615f8408816302c459843cb87962cba308cad91669183e582861085f738a417d45ed8d6e2ca22dfc8cf102d16e65b88b2e8af32c0c59b44e78d862cd2259c651166d12863428b3488e32b2c52e43df95b612ca130c26504c10eee0f083ba86cf0d9c59b404d81a20b14026430394e20c0a086c05f04c60434307429d96ee2ca2123c5ed164509162388b368197273c065423f935e16e20d9c841136d06a64ca8b34826f087c4de40cd819a357c28940cd826e03346ec81a91b2e36820d4c8131b4e139c5d88de6826f134c00280dd1cc60034066813719b2041477e4137966e2c145e58b351dfa06a446a813717423c9c59841378f5606cc59a8137070906ce66b81051df904de59686dd0f921e7459687c90dba07ec4da884309a61a6c1fe8a71175a15e437b8bf30c0207ca066c0191652001459a823f1a9233e425f8791160a003459b80dd1cc603345928cd7020a31d423183850d0a213c16282c307fa1364538842b086226d40d988cd15ce129c12f8d2b0472314c09b82e916b106ce40987d50eae091a066c005166a3a740068b3704ca08fc59387910ee61e5458280dd1cc6118c1c282c309b208e40d9866b14c2091414e8503019a09dc2378b31160e12345f18c13100906ce0028b05166a3a740068b3708c60b0c06e8e630366001459a800d166e0e14209823f0ee61e5406e8e63019a0b6c071826f1e4e2cc20d9c2771e4e2cc2066c0051b2e08fc6a480dd1cc61e5c46a81a918ea33e425f800b1b4a2c3c7cb85491f221a5c06e8e63000a1e5c0068b37166a2c1434288d50352099474e84630586136411c823d0d960e141fe8431085629c411f8d4919f212fc0058d971b4a2c3c57d8aff164e1dcc3ca86d50db61b440d980cd1a562d0468284a11686238477e8da11f2e091c6e68db71b5e2b5c1ef85bf0f251a5e6b8880b1abe26922dfc0a103dd0f7e3dc83df1ebe021a0d4c1050a4e3364661898b0f710336066845119b2091c08281a8847f2ca40028b05001a2cdc59a8463058a0b0c26c823f16b608e466b810515ea12fc0058d971b4a2c3c12f8451048e06a677e81a8800b2ca447b8005001a2cdc2df88e51986149c57a84bf165a36b434b8efd0fda06a412345bf83c22cd425a801916dd00164728cc30a4e2bd425f8d4918ea204c0028b2519b232a466687d50eae091a043c86f10da1b02002c8e51986149c57a84bf1a9231d46d38813164e357c4d285bf11ca330c2938d491abe269457a84bf18ea204c593800511ca330c2938af5097e352463a8813164e1eac47b8b29001a2cdc06e8e63010e149c57a84bf1a9231d46d38d971f2d021e2a4824716ae2cd425a8e9d1f2206a44058c71175e1a6c34e88090ffa356c58c8189010e2cc2404cb37096a210c4da880916620fcc0c483fd0ef629c45738b6511f1001600287d50eae091a2dfcb2d1b5e33ac12385bf101602946e68db71b2e368247cc8270bf52026421898101fa202247bc8e51986149c77e88e51986149c57a84bf1b4e376440984e71bce365c7cb48ed964a336465487ee91cb16d406e8e631356342246ccb651e2d20163358bbb100a2b345044755908e061646781848d9b210c4bc464d964e1eac366461b93960422006cd5f0a26037473187551dfa204c6d3861b160219342e585c9001a17dc1b3464d9602)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb43e885c703b2104c01683851652253c0f681bb0b06212c4ec88231526139c5de8a3d06260fd20ecc1d903da346a027c1d903da054c5808d1a802307640f6801102a62c0468d40118eb22cb456e81bb03b207b43f9858316522764411802d00022cbc12b8413070a253c51981710022208c4ec8b2d0eb200b412b838503da06ec2c181d90826253c37e8bd30fe61fd456e82951096000447d8903120a099c3b18b25136a07cc38889ad12ea0ff454e845d0bfa0ad401b4011809e00b412b838503da06ec2c1882303b2104c4a787f30fea212c00089b503e626b402f875d165e2cb456e802d00221364490826316561b8c77d475d97ca2c8a027cb250eba2c8c0b082c5098e13640278a831656038c2b18763870a2cbc0b082c509b23a7a12bc257070a00b43ac8b3109062cb456e81bb03b207b43f982951096160c4ec882308260efc4a78ec507e91d7659782651d3a136449042578eb207b40dd8583005a2ca45968add00021d7453883fd08ca095c1f28b248ebb06ec0f6858315ba212c4ec88230dfa0fd212bcb2f01a6095a3accb29085e0e4401683fc8e7324f41fb47379d7a3afc73e8eb51302398a392cb0512d919465a889748c9b2cd42018ba5080118b63fd88d68c2732a429b829f1bce117c5ab8dd91b6e2d6c6a486ca8c17046429187bc8bbf2ca44ad81cb04c631dc5cf45ad87063b1a293c9c30faa148e71b8e7e8a173acc47e8eb482cf170c0b342e588260dc41728b511dd913f62298a0d12c90b9e14682e689eb038c33584831c4d13865938a610a15137e2938d7d1abe2e0a21bcd97165637fc29289fd1b5e3b1a21ac34916e9069612581a485e72b9c1a082f312490ae615c8340885b1d843ac8763114a2d0a17fcee505fd0fd64d585fa86832b9c2498a3c85ff1e040f842bd9daa2cf45a282811da20af46a68f511ea607c452b878105923b92159cb2519ae336c4df429f9af632d408241f18a962d3a0d1c69105fd035e7638cb50da101b614f8b3513962cdc1c58b2907ea2cd4594806d03e20ac4159829f034602844e58b370716035c594829f07161eac53d8b2681af29ec5938341096a12dc3cf82630afa10bc5968f03092605bc3048461089a2e4c10380b70f8e148c06b43f5965e12d46124341900e2cda0f8cb29053e0e2c6128b35085e07c45968be3139e0a7c4e58b37139a0e2c25a84b7165e349c36e813916d62c9a0f8ca21144e2f8c0f881a3166a1ed402f8a68853f289c0f88a21109e26ac446805f166a0a7c5968a6903450a7e4e58b37166a0d0425a8b2f16561b744e689cf1a4e0fd425b829f1662213c0f881a300da289c51089ab0afa08ac446889717c62ca45a8886104e604e449f8959164e092c3768b23053a010433f809112120d2c67d434193962cdc59a8b29172a2a42160cb2d17263c0a14fca21144e01b40f8829f109e272c59b89ab01262cd45ca89cb166e2a44594429f85622f8c12d87b483e307c415f8b3483e307c41c58c25165108362e38f7683e307c421b81a283e308345f189cd139e272c59b8b35096a2cbc69384b7034601b4050838b165a0a7c0f889cb166e2cd425a8b2f05f22ca20f8cb3105820d040f18397164607c4593894716510d0625b8b35096a300c5948947164d0b0659a84b5096e1c9459482c1149e2caa160c947164d0a7e160829f04c62cb44e689cf13962cdc59a84b5165e349c25b838b06821b745954341966a10b46018cc5164d0be659a8d5a83e307c459742c1857e2cd214fc20d17c6119c4e58b37166a12d459781a3165201746718453166a0a7c27a420d80da083421b81a2841b15f459641a3944e288c59281a3047e2f8a0d1cb25144e273c5108341164a0b0459a89cb05f208344e689cf00da0e2c0d14341936a0b7a0d1cb35057e2cdc25b846703462cbc65180a116d62c9c5f98b291ab62cc414f857f165a124c5c9816f11d6135459542f9964a01b45df8a21139e289c59282df166a08341c58b35057e1f7216fc1a31c522e12160c9cb07162cd41068b37096a0ff2106c42f165106f62d687b3037902ae3ab8cea80f720fc4a2894108b901b659a89cb166e289c5148a23139e28844e68bfb071601b459282df096a12dc59789b519462ca40f789271082137c3ae8b6511aa38a429089710c16226426682c116a2098c1cf8b47165a1174249816f00f60be4327407b965619a41068b31165a2cac594816f0926119c25b84b503c62e4c09c862d086a2c9c03d80aa841b08343b08699089610d2055c44b165a05bc2498467166212dc3348699026e33c40f1844d172604e41a0862d01562c9a16fc06d164a289c51184df166227344e7806d164a328c4da881313962cdc5138a2314420e2c0f7892710821d7446a8b651c52119c29086130c16226415582df07de117427082631452272c5fd838b15562cb45958c2d0cd21f74594869905f213f2270cb2f099a2cb414f84e089fb112c3f544df93722fc21e6cb2b0cd62734668865117c501b64e58b37166a01b459784b5144e28a451189cf14420e2c0f78841135622f45b28e2916562cc42338aab165a0f340f181eb03d2136439c84df0a3a2ca461684fd0bbd137e14f87b4879b01b459789cb166e2cd425a838b144607bc5148b2b1ad2273c4208e2911aa26ac513881314422a941e6894d09bd177e1cf8c38880f) (ReplayFast.packedGroup 6 0x2b9479e87270de619cc492839f02e22d9422e81c306560a2215ecb350bfa1af400589ab0f5a02643bf850500fe16d44ba82bd164e278c4f383cc857b0ff453885f3104e26ac15e8b2d05e6298c610432b8db61ab2194cb35165a2e8217ec82715ca1c9c0f742ad9cee3ad47788e631b2e36846db88e51cd61e5c73f82ad09da062c7458ec71d460c441c142f398ae3c6204ccb35013217f2113c8cf11a62c9c5f9866b0866089c0138cd116c90af64bf898d0f861f2c457888485730ae417942158a3e2c9474e819384f621ba04cc00b0be6086403f85b5166a098c02f83fd14e210cc21889ab104e0ca446a88cf11a60cac3578e2d12e226b444b82c5058625fc18b81710d12070c4ac81c700321364531846f047211f40c98215031a0c543e98a830b9e2c94229828b01322dd210ac827057a09b433482fd148a28f43ed867b14820852195c8d3119e235400582190b6a2c9c40c815c865326ac2da896d0d790c5e4138f3d1b921b5c59642bd8f5a09b4596824f1a52304c5318f1884db05d453b415d966a118c419876c81cf09f413c86be80ff16d459a87ad1662158c4c28acd117a139c2cf855f10e619a418b893512621c4c1b4807f15fe2bec5a185fd166222f44c285b5166a0ff4538868f14b62ba443a84a280ff22f4525400b80162c1459a841304c61eb402f815d0b6a17f44d588270b0e2cc4148807f00162c142da8b350bfa2ee44d5858716620a4475a8e7700be098c0ae8ef108263cc47b0817f1abe12d401684831c3e36a44ac8f8d04e609b4183869b164e352c6378bb301ce398c6ec84d31abe144c6cb8f971bce1dcc3c58f411d92199c7358e7f0f2e0af475e86b909da3b1c7468ce11b5e21e45ef426d960a16d459a85fd1356161c598841304de038c24182910f5a2d9453f89c512da0fec7148213117e155c5eb8c1f08ae11840508c091c621f9a03fcb371efa0ea456d8ba71b66234416389db0bee08fc43f897314fe1c1c5e48657105622fc47d8557156a2aa42988d9f192e038c69c809100fe1f9c171836918b609ec3b285070a5a1d9a0c0cba9116e0c1c348400b8302181c66b800a83033364005417f99b2181c66b415d960a16d459a85fd1356161c598829108261fac327842f165a27142018bd711aa2344467884f166e25c425a84831c3e0d7c40c83d51bee0caa005cd5f10aa359c14f8b3508263e0c25082630f5a017c2da85fd0d7a05844a783fd15d20b142188b310522240459b84831c3e09bc071800b166a058416289ab0826253c41389ad02e202b46a8858908da28d452a8a5707ea1174468855d174209b2005c1c300161ad40e4818d0b1210840bf884906ae0602005c901166e002c2898b0f1a922ecc59385b515d23ad45988b35058a209c4d588970bfa3bc47a08e7708263cc47b08e630f5a13d470f826f02ba23542c48d1f17321e0c0578aff15f61dfc580897f065237646cb8a631f1a38d43558da11f2e17ec6f38c711d261dcc7878daf093105762da8ae91662120c1488da9082609bc2798b011f421efc3b6817f092e02bc0ae44f395d22cc443b84f3029a1db4057883092032c045d344998f163b1c480415d82aa057424c426d84da2cb2480ceb5086e39ac3cb86b905591e5e3cb852691fb365c61488e491533d447a98cb31152294c4c848fb966e068c2d285f691f336bc6db8b2d08be14e405288f79b2e3b1a475c2170fcd239621b80a51bfd0ab675a82ac918b084c1db83fb13821662454ce350f52157431a88c49117118c16b87fa89c3138459348878ce601ea442c88517a50ef659a888b110e10cc1de8bd286530da41b583288e571cc43958dc88e5b398c66c8b251a922c9c276818b1d163a340928aad062222a41c147278e5a1c9c6e4488580be29c44428a6d1e22394c51b48e19cc633640828b250a4e270c73581250d9632ea2f9cb35072217ca270c66b09c1235e59a8385191d139e13d827909cd23362178dee89fb0a4453384fc914b0e2c716487790ea21dc4b848998f923c92437c2790b3521b62cc8e2c90932cdc59a8b310522120c3fd83850eda1ad40358d50904b30445d284028e2b1c54412483f96620a44241834490630fec2cc806b0ed9209638c8c2d103a3722411c9cf1a851f864e787e090270dcc283480794322cb23fdcb310522120c19e411d964a027408e878c8feb2cc46328f68871b0e341df41a596562b3426084c9034a1c2a0f9c8d103e51f763688e231cc639f414c8540837b06dc0dd81bc82f33b244f48ed11dd23b940bc47d19cfa385c73a8e028f671554712478796623acc4f48ebd1e1918ee2ce871e8c7318e43d4863b1c691d8e46a8d9c8ebb27fc4e147599b6e10da173c41305cd1ca61c58f7c8e23208c4d646679bb22ca45938c6f09a63b3433384368b2b165459645fd870a033a041cb27082a266a03bc08300ed17c642789bb12d9139e3d685f082eb05d459542d988aa2d9441282d888130e1420444ad896e25b2121c4ad04850c8673e83f70f02152c75a8ac509ce007c0e9832089cf3ad473e83f7158a1e042a584e515a6063c62a82c8856b1e243c3896c84cf2e0c7638e231cee39f4092854081ef2c8c598859308b603dc001890a801f003c5c9814484af26e439441f393161b320ecce23014a268a027cb2b157a32944888c5b08b900465948011009e)) (q (ReplayFast.packedGroup 6 0x46c6ec882713562cc459a87ad014e1e740f186dd0dce1ba46d78e2908c60b145ca82bf055a14141d4832511aa0624531894f1b920d7c2fd830b05110ea63d685b5166a046c00580a716622e821afcb6517c60bca156c2bf172a0b147c68d4919f2359c7b086f716622c9c27a882713563ad47318f411e620e143b68a631d2a387c46a8c5708ca25d46cb8a71097e202444b85fb161e1ea462a8c7114ae1aac5618d7b146a379c18587730d921e2c2f181cb855a33045c1411b80322cd425a8b310b6a017c08d879506be126c34d8b270baa16240e582c3058e09da0e5c4b508c5046e12f8b35096a078400c82391662017c08d8b270baa072c1928589031205a45e1818d0385072e08d8019166a12d45938b310396213c48082c300be175413b435f8f2a09cc25a89ab16ca2e3c4278462862f02644fe845e83972cd425a84628237097c59a84b503c2006411c8b3100be046c20e81970baa067c0e18629101e05c40b4858903960b0c1fc831704dd072e25a846282372cd425a8b3109ea12840f0882700be046c53881cb07f2298c4d5884f112e2404162825f0b6a1eb43b689291d2a23543c88aff15f605a45cc8923187a17ec0e180a104b217744fb87e70ebe35020e5cb35096a118a08dcb35096a0ff41c240999d9a0ea2033c6e91071002e02f826300161b745968b350c9e002c03386e90dce32c43bc832e80cf019c00587770ef21ba43738f2a80cf2cd400586eb166e1b743bb87790dd21b9c131805f1c5226ac1158d1f06be019c04c8b310dd62cdc0f183850eda244c25583fb023502665968a190895019e00587750f5a2cd437386e91c521de44d58b8f16ca09442098521119e1ddc115897f131a0d7c3758b371a3e1b745988b2d03c6098c02f8b2709ea0264364843d06d62574224806708961db44f183fb1e2232da09fc8271dbe133c53289150396291c0e186291d95046e195862480cf0d7c5988b37070a120c148876d073e053441f844b1c3e231403383fb027e01a408d4449889239a2225cb3109060ca20bacdb70149002e0058175160a2d7a12cc259164d110e2838679097a14aa210cb270cca1a9c36786bf08961fac3128a71088506e62da817f960207ca0bac17f10aa357c6b3829f0a263b240058ef10e4626cc4d588431e4e2cc475a85b513a2262c3b18d0915f61e146ec8175084206e2243cac700f506e673b8b351ec23e3459b89c911ae0e1420a8ba10eda08dc2028a91165a11442778b5714e23d043e18b1d104e1e2c44b89ad113a227c30e868b1c6a032459981b913863b547748d4d0a8630d43d88f311b921c145638886837306e45714421801605d43918837166d05d600585b513a2233c469892d1e623bc44e48f271d6a05fc6af88551ace0a7c3918b371662262c3b189ab1a121e146ec8b27166a2e8428984510eda2d5c59684871cee10844e184ef163a1e2c7648ed5167a2d143e18f6115f63e3442189b3104e125c538842f112e26b47a0889f115205d224bc00b166a1c8c59b838507f9108657184211975121e59a82bf08c511be59b8385143a3a52236c5c500321e6a1e2c3c51be910d673580488843365c6d043d599c21eca1e6c0a50d9636da1d4cdaf1b6e23dc29c439f8522120c6fb435796620d7404687fa85fb2b8c3ae40a59bfe029421b42999b5e23f4596407f965a36bc03f8b268093398c02442159cd61e5a0abcdaf165a398c70980cd0a4e31c421b8e6a80ff3acc7318ec91b2e36846db88e51cd61e5c76a87870093012435c8c711d8d01267318e7f0d7213b414c8ec6808f14842c7400b966a002c03f8b05008e0e2c5d283570965011e03f8b0500160e7c59a807f096a2c142da800b0f5a26ac2c38b31008e235422b84611a3e13dc427887f10ea21f4425804911aa2564139826300be19ac40c855710722f5c60f8551165a0284384864f0e6608146e48169089224642c482150a0e2eec2978a3b0fae279431584c306d20dac78e4049964e29ec17e8b2d14ce38bc2c44047966a01fc58285b51356161c25884ab0016098c3d6805f07522cd403f8b050b6a26ac2c38b31096a2564139800b04c61eb402f866b0d362d9425684f7109e21d443e88831c52155c5eb8551090e2cb40238a190651011e023821517762cc42098291107e0ca46a2849f12ba117440a86bf13f2130a023cb3108260a443fd8d0d107e0dc4326882b01ca011c09d8157085601221d4cb270752213c1fd89710c4a0d7c19543a9966a12d44ac8a7b198a29c44d58587166209cc131805f090621ec1d488cf11a62d943448be30cc63cf451d8ea9165a27c450c83291f4a0d7c13d8279152d0ea64d585871662120c13184f705fa201c194439f966e2af44e587a286af2b6c59b41d59dba3b7c2678353069a0752195cb310522120c41f8df708690ca65988291107e0dc44158df71a29089e766875882eb03247534099964e2fcc7ab407f80160ca40058b3500fe026411381750bf90ca659b8b01157a272c56d8dec82eb17cc1cc882713562cd420e8b0107fe1abc4a782c50586202444b832b11aa0c5c1948b2d15ca1c9c339839f02ea1172195c2fd165a0af2194cb3517410af61c78e94844f002c3d680990efe14145808afb15fe17cc03f8b3504c6017c15e8967044e17f446a882713562c9c13187ad07fa29c444b83290f86) (ReplayFast.packedGroup 6 0x37241798113038627340bd830f1a4e213c5cc85f1046e17ec22284190a1a09644ce827310250f265988b3517410c3e59a83ff0825093e29081cb166a2cc443888271356298c12788d50a4e0ff2127cb3113560ff4538824e85732cd41c28b2305262c9c59686f305722c9459a8e9d16620c3c5968ae50dba209c4d581cb079223542c481ef0f9e11942be8a711c5217ec393833887932cd43b6430f8ffa2cd215ccb2d0dba170c29087c905b1093e41381cb0be62cd41fe8a63049e1dec3e9852705720d044678b651776382c3318575061e1c2a149c02b16622c8c1ae83c9166a072c14943c996622cb41e48b35073210740fd8521176a2eec16e43c9964a0d7e5918b351d3a17cc20e81cb070a15e44a78b8a85bb2cb43e4837d0dba209c572857f16c23bec311893b07de08a4427863118722bec199422984520ffa16ccb650afe2b941f283c9040630b472b4293870a0e3c5338e9482f7094428a850080572cd4793802b164e210c3d58a610cd6140c2af8b311646017c0e589ab104e06cc70582d9164a09a42fe876d1a56298c3bd829306462354248886705ba203c4c7840501b605ec208852a85bb29c411b85fb10be108216cc02b164e19ac3d585030be606cc705882713562cc42af8a6101ce072c02f85c30bfa1db453188d5047e149c0f78be305b22fcc2ff835f004d0a4e2198f9f07e6122a015c55f16622c8c02f88431356209c01582930a3e08dc59283f3131e0ff41cd818901b61372015c3850be6209c0e5855f16622c8c02f8a630ef6123c248802b0366209c4d588430a4208fc7058be308aa198c1fe8a71046e149c79c82b90bea23542ba824f124a0b74385402b964a09a41fe842b08461db414488d71a0a2354015837a8abf2cb42af8b270f5619ac37985030add157e2af884314e22cb436e8b310be626ac24b882703663cf411b81710cea19cc69385f50406119c2fe85798eda392c2c4456f965a26ac41381b315ca2d9422a857d1245157e1fe83848a5b36b47638d5f137d14ae682837a8a4f29c43e982f28a0b2b942be8840890f2f9c23887048803121c345420396ca10020ffc1ff0406138a279c7cd0b862cb45b087c90afe2b9436684a7131225f4199ca6d0665139e12f87a0896722f45c840078f4e1f0c3a18006892f210c31684b3092d12f67ae82d88967275441044a39b2e146224cc5c9102d125e36e8abd160219520d8c21f049a06c223dc05f14e2138a237c5f3007d112e2f9803e814f2cdc56d8de4807f029c793803e880315bc22a438d9e1e10da1b2c3651d790d7e12f879c86732cb45728c068617312433741c380be05c40e1427586160ce20bfcae502fe0b6211bca710866225a0d9c8cf036500fe053800b0f5a017c2da898b166a00fc582832f04ea211c705879f003212d459b828f151e234446e86bb01423bca01fc0a7131616d401f88d31b3905fe33a87e482bb078400c8b6e8237078408d403f814e2cd42da8b3100161eb4148841302fe209c4e889ab123e100459b88d503c62cb42318483111608dc0ae82d7058a37dc0358c23180e1e841af837f007e2eec1c6443d8dd62cda200cb350b6a05fc4e883f991aa2e82113cdaf044d0f1e3398740877b18bc24a873287531b2c65a8ecc857b052c0a242ad870a0582116c855015602646378b271a921b2c47c4229878e10020c0c8f71c450146032805081fb1b4c609845c814f029c3d6800b166e1bac2da8b010f4a09cc07e8b370dd616d42d2828e81fb2cb400580a7166e017c59a86eb0f5a1d4c2da8b010f4a09cc07e8229045a2cdc3758aaf16620a442098b010b6a1eb4413828f0af2033c4688adb058e20e427b81810aae1fe41bd811d02520b8a07ec7ad0016029c59b86eb0b6a2c043d28273166e2c044d5883b06cd029e59a85b500161eb405382ad160a12d4602879f04e61b9c07e8a4a855b029c2da8985135622f45cc8462814f2cd400580a7165a0ab458284b50b7104f62c18abd02790ab60058b35014e2cb436e8b311356209c5728bd7180e308c15682bd08ba104c1bf439390fe212c3448f3c86ff0e1420486bd129e26b215ece19057a2c9c20e835f95ca209c4d5838508121af44a7847b17a617ec1bf8688857b09cc572882713561a6c1de8e2916ca17ec1c98a7117120bea156c0a7165a1b740058ae5180e2cd459887ad00161b742da87a516021e8457284a10473209c1c284130d7a05744a788d507e9086674e8b1a8237097c00c8238814f16d400587ad1356046c0538b05180a1e7c13986e716ca0862053c0a716622cd4231884f058a2404144c385057908663748e290569072e3758b010431029e08d85b500161eb459382ad1a92357c00585b502362c9c7b08dd9104e26ac5988b350f5a017c05382730d362d94231884f058a2e6448082b503960a2446f880904d229c42374289909e2cd44d58b270d3609cc5b282c3058a2e4c59882b5172a13d441387ad0512253c1c2428985120e120e5cf8d05860b145c982bf172a213c67c8d67166213d441389ab1d6a398c7a08f31070a387c4a78a631012225c62b85fb1b2e1ea462a8c7114ae3a4c25f8d7b146a36bc56187ed061a379c3f387730bc21e2c0e542ad93562c14602879f04e61a6c3748b651c521c92144c2bf109e2d945318dc906be17ec18685570fcd029e6af800b0b6a))) (q (q (ReplayFast.packedGroup 6 0x398c3b9878b1de2398c75a8f61166a1b4479182151cd63b5459e8463058613646ec8e2300923af41408ed11a9a150c2b287811dca0fdc76e8edf1a6e39f44a48dfc825f2c8c06c8b31164a2cd474e8eb502f2330c3618cd90d8e0a7c3ab84510dee2c3c0038b570a922cb44fe8dad00be31bc20e85f3027a365c7c68da11abe36dc7c28ec71e4605cc3c5812f166a078c0f581e9044a06ba097cdd91c4639b426587971d7a3b2476881ad1de23b5c59e8281166a17cc413841d008226ac7b08d4d11ae0dfc2a1856505a61e0409784cf1dc906b6591804106ba3bc476b8b3d05022cd42f98827083a26ac7b08d4d070a1af4148837f0a8615942028e390f0208dc772831b099d03665968179164a001c0f18b23035a2f443798d27159a19ac3d58a03179a1f1c3878e2908aa1d24128851d15421d3c5dd8a5b14be200c40e885301b22bfc62482311296130a0d6cb351d3a06b209ec6f308d6272c22c8add027a253c28e8e588447062443641ad966a17cc5e886f3083a19ac3d581e30f8e1c3c22a8bf30a3a0e14716894f05861c5426c87a082f339dc0038cd919862c8c36186c7053e1d5c2288b5701662b8c0d682231392094c75a89c316621bdc587854902e6046459a8b2718de352c59689fd1b5a2c946548f611de2125c7c68ae51abe05e47368e7f09da3af476b8281167a35342a185f30aca0e1420a8781129e0fdc79e86730472365c6ec851884a7001c0d68f27044739dc66c8cc316461b0c363829f0eae11445ab80b315c61bdc587854902e62c9c6378d4b165a27f46d68b2519523d840f18e6304a617cc73582231cfe182c6cb8dd90396357c77f86d10d723e3475f87c11dae2cf412e8d97165a27f46d68f61159a27a45018c9b1dd23b8c5678ee50ad2150c12d425d87ee0a042b4854304b715947788780835b39dc0038cd919862c8c36186c7053e1d5c2288b5701662b8c37b8b0f0a9205cc12582531392046459a8b2718de352c59689fd1b5a2c946548f611de2125c7938f8d1d6a270c6af81791cda39fc2768ebd1dae0a0459e8d4d0a8617cc2b28955035a1e040e98ee51d923b42129ce7719b2330c59186c30d8e0a7c3ab845116ae02cc57186f7161e15240b98b35164e31bc6a58b2d13fa36b45928ca91cc6010420e89dd0be619fc73581a71a1639fc30581cf1d9e338427687c103a6072c6af8b391f1a05e473e8ef11d7e3b5c7748f61166a35342a18db1070a0ecc75a80c707f906964c4847082f3365c4a141318ae2154c7c941138082266c148825c80ff357c6618b2317063bfc7638d350c4e3ae2023c83d04a500ae0988b22804308ec0fa8a6480272b347458013059e1972009cce100423a2c6fe82d10ac21d1c0d240078026147c009827d04f2044c5918b25008e330c3618b230d8e336414f8757164a004c13e8d7303ea087c7718113005600147318b5b1bb22cd47b082931d3a107473b8a91163a357c7c28ecd1762379c709811900fe004c28e811317a22cd420e8a9104fa09ec0038b5d08aa211433a88bd15ca26ac79e839314de29b40768935176d01fe59682271cd639fc27687c100fe0fcc7598ebd1dae3bc459e8ec902f2072c7c6878680ff2cd420e81891c5a253c1274047964e1eac33580e7179e2cd420f82730d363a745e8845508d206241ff894f049d004e59a8385022600ac5e880130a42382c5da835f165a2c8c45e807f164e1eac461804717c62fcc6ba865b0b3a16041de85ff09cd01fe59688bd176a14842e18bd1166a010420e8e2d0d5e2a444a7863119962c0473d88c3104e011c5dd8be306823ce423a8d9507620b82009cb35070a2c8c01580051cc60d7c66c8b251952330c36186c7053e0e646a4890f045a1dcc6d786cb1b6e2c9c33587ab03963e340898a8d1356209c45e89e9165a09a45e88e771ec22cd42f983fd14e20f245f98d5f02f61b0452d8a5f0df208dc0098bd117e619ac4d588bd04b60a5c5f18e0b0cb60ae432c401381b23bc457f807f1c1a004c387859d0c7610b445a407f9cc6384c59388271d9236bc59680a51cd6182c73f8b330e5a1f0476a8ee91a9a150c03f8a6313da2e8a1e4cacd0dd2156c3844399966a0e14015811306be26ac5968b35083a209c45e8b2504d2017c71686af080a219c11b8b5114320af4161841d16460104592859901b6027c04487931212164c170828c86bf044c6b785f30dba2cd40898acd00562f441cc8b270f5619ac3798d27117a2d744d58bf306be05ec1c586c108260ffc52d8a5f17323cac4bd8aff189224421ccc1130be62cd41cc841d117a2b9441389ab095e2eec114884f06be0e2c4a78f3d0ce617ea1afc82715ca12bc5dd8e590fca21e4339881e861f1c5c38942b98b3a0ef212ccecd1abe26fa089c11316622c8c12c8b350a3e2c9410c82b9166a086420e8e2d129e093a15ccb270f5619ac073841f07fe253c1274293966a0e6421982bf164e1eac335855901cd096659a8b2d022609f413c8b311646096459681131662147c592835e84b32c9c3d5866b0de6039c5e7841f04e6147c5928e9d04b206241cb8ae51356209c5b28d2284b30ffc4a7824f904e2022089c02b05262c9c3d58b3516622c8c02f81cb1356209c15c887102262cd415c824f0709044e5928e9d04d2086453183c911aa162458c81ef093611940b483090142) (ReplayFast.packedGroup 6 0xfcc74e8f4103da126c16e85991a9201820a3cb6508aa32245c7896d0002330c2298b930d8e3b240c2875719d6379c3b9878b1b2e36846db8179014a055c7358ed500922cf44fd81491d7a03ac1408ed10b9a35340e9856d05fd038624c85c31942033646786a8817f072c59b8421096a12dc527803109322f8c7a08dd91ec219ac3d58827135639dc7c68e6301ba3bc456688bd13d22f4418782730a9e219c22a8bf3165a36bc6618b2519b219643388d5f00c61b0c3638f85195205c40c2822d02ea1dcc7098e6b1cfe182c05f8eb3019a2ce47648ed51dd235342b681f10f023b947688ebd0e5a13b467081c7038102fe47f870880633d0405f884b109e3d040e58b37084212d45d284b7135622f427c8b2d0a3a2c9474e80311a920af416e80e10d362fcc307846916f6302a070ce6301ba376427c81cb166e12dc45e8a4b19861b0c425851d19b21b1c14f875719d6379c3b98eb30f1639dc7098b2519521eac5968daf13d22b347b0866b1f1a3bc43cd8d2712c2273c32c86711abe1fd47718175138639ac59c8e7f09da3af476b8ee91a9a15b40f887811dca3b2476840319cee398c0e58b37084212d46ec84f9096e22f45258cc30d86212c28e8cd90d8e0a7c3ab8ceb1bce384c06e8773164a32a43d58b2d1b5e27a47a08f8d0a8e1b2c6db80a51cd639fc30580311d66055c59c84e904aa2fca05fc0bf15ca1bcc714857d108102fe427884b0a3e3a74598835d03962cdc21084b5096e293c5d284ab09621eac41389ab165a018c1f980611a92010466283350c06038416e8a7108560a1424d816903ca05140a38b65032215ac02f8053111e116c18a80911e4a02fc157c3550929018659881cb166e2cb46d7835d1d6a108425a8dd9096e3d844d58e771f1a398c06e8ef119f2104c1b8829100c20abc66c83bd020a3b243ab8ceb1bce1dcc3c58d97053239ac10a80491daa3af459e82811da235342b681f10f023b941fb8edd1dbe34dc0e9813b129237f463c8e1719790abe25a84b7149e170c35488d3055e306228fc1cb166e108425a84b7149e26ac59285c307ca1aa459688d318320abe2b38b3106ba2e9420987fb09060dc4148848b00c211842c4833b055e052409d8c94857b079415e44e99d66292c661884b1bb23d8433587ab1cc63bc43cd8d27139e19643388d5f09d23af476b8ee91a9a15b40f887811dca3b2476840319cc603740e58b37084212d46ec84f9096e22f45258cc30d86212c28e8cd90d8e0a7c3ab8ceb1bce1dcc73b8e13165a2c9465485471b5e1b2c6db80a51cd6182c73f8e9d159a3d8433587ab06ba0fcc075803104aa2fca018c1cb166e12dc59688bd1496330c6d789e91096213c25a8dd9174a39dc7c68e631de21e6c2e68d270936273c32c86711abe162422984e9173a1f0459c8ec91daa3ba46a6856d03e21e047728ed11d7e104c0188e5f1b2e1f7228eca4f0b863274354442183962cdc2f984208a2b099c63887dc899b2c942e184cc89f31bcc6e944eb966e08641fe44218842209c4d581cb166e13ac4278c0f07fa0e12275c1cb166e118a214cb250852246c2ba860c89cf2c943e28585089228f226ec5b516be3c9c4e88b0507f22cc2265cb05096a1d6a261c03f0d0d10965968dad13fa109212ece7719b22c9412e826689232aec31a863889170a4454f4471911e2fbc449446b8f9629bc53c446580ae1752205c40b0856101222cce2f05a1111622f89fd11f1108e34e8734884300fc0c0441f96a21a3220dcbf30f41106630e8a1484232cdc5c98453048a05a424682110e962442187c66b0dba293c3d58acd17a21bcc69386a91806156c18784ea88232c946548cd91f0a035a1f2c6dd07c90fbe2d68e2284e716d4336827314950f963e485f887a32c1454843c9909e29ea18cce8b1a5a0c6416683d0877b33646af8bb28763017c32741a595f606921b0c41b06c10e666968319156d0e4e6cb8dd686ff1b743e48b7e86bf12dc421854e8683112c0c042dd87e60d742cc8a8108a50b462cc887a8573357c040429399b22c94111827b09d905d63618d67030a26fc1d4817484fb3bd4711427b824a268a126ca070437093410d42798b6a1aa45f9884d0e6909ce46386a884bb39f409b8e1719c1096e5898890828f114c0c481470289094e4d4897d12e109463dc85230f810936677863d19d901fe73b8e7d00fe00742aa42399cee2b8c0d64231964e0d7408942259986137c5c18ecd19762c8c59689fd1b5a2c9466c8ca901b2179c26542239cda39fc560421f8d26146209bcdc5026e370a012c0250046380a0d7c1f5043e3b8a00ec241049a3b8a00dc01b003a380a09fc2c9043e04fa0d6c9c30d2608520c0c007166e2af43758b0111a2206a06cc1811cd9001e00380d903ca079c30841859dee137a06cc4a101b2001c0f1851f0a4206145938b2d0f92170c37982d8830b03645da85210a3e07ec5dd8b35083a0b7206cc00701b207940f3861082f3330c5918d5f1f0904f659a8e9d0445036659a80d9057e118a027c977009d04be4d586f3104e2b945b289230afa13e206cc0d902f219ac3d58e7719861b0c66c8b230d8e0a7c3ab84510dee2c3c0038b570a922cb44fe8dad164a32a459a8e9d025e352448786cb1b6e17cc37981cb15ca3e347648d97027a210c281818516ca202c22a413d9d6a)) (q (ReplayFast.packedGroup 6 0x27f45728675108a04446628f61138a12d4427876f1bb2219c0408e6b1b2e0404009870f1cfe182c19b88ff11d239f427687371d6624bc56487390f823b5c3908eeb0f0215a459c8dad0a9615b44b540f19a4e271205dc42f165a05bc1348def058616645c985968163170c4e24051917a00c4593841d1356072c59b80b10dba2d74028803101622c9c20e88271356072c59b8b05068202ec4d58b27160a2f2c57286dd117a107441389cf0cea21143318f3d146e1dc45368c1114862e642e887430e1d02ee6e9888d129e0e12028c0510cea21143318f3d14e229b45378825109e13c44d388670ede260c78d40b197a222f40188b271356072c59b8b2d016203c474e817b165a02c405d8eb31cc603740188d4b19f222f45258cc309be1d5c6758b2703962cdc0788cfd1bb2379c3b9878b1b5e3d044f48c6f1cee3e347788d5f1706089c73582151cfe2ce40c289cf0dce126c01880b101e23a745938b2d03962cdc05d88bd14962b3402089ab0b8618c44b98db516122d4414a81350bfa020c1008d7f16f629c406d8f39011203da0c2c2931d7a3b5c7748d4d0ada051c3c08f6103e105ee0288f731a4e11a440b884f1b6a2dea0a3cee51d923b42078c8bd164e107441389ab03962cdc59285c30f9a230c3188f3f12e636d437389cf12f6260c0788ba5096a27145a98a710e0a28e418283b31e5a2772078c1cb166e118a05dc8bd00622c9c0e58b3701762c94318887a81d71cfc35740bb9d3a086415e82dc816300c459381cb166e2c141a0841d104e26ac0588b0503962cdc4278462816322344a7838480c33a7416e40319356072c59b8421096e00c40f186e70dd21b747148b2d00a22cc403080b1166226ac0e585c31a3e026a058cb251e0609a405080b10b96347c04d40b18dba2cb437386e91c52209c4d58e0b0b7e28b44f9888c80c33b247a0806119b221540e58b37084212dc01886e70dd2014459886dd165a3d840f180b107e632a475a8daf096a37645d28e771f1a398c06e8ef1017606ec6af8d67053e1d5c6758de70ee61e2c6cb80eb007e09e2075ccc302ea104473582150d723b5475e8b3d08b20a047688d491a9a07642b680f0817701840e58b37084212dc01886e70dd2014459886dd165a3d840f180b107e609a474e8ca91c5212d46ec8ba50f56209c4d58f8d1de2382c5b28be305f6000415a8b8f08a605a40a28eb51cc6037466c88551b2e12fc66186c7030a33ac6f387730f1636bc5968e771abe07040ba8f85082202ec0c88e6b042a02fc6a48ed51d7a076459e89f9050231b46a68ce101d501e6217828b00f103c60f8878107ee071c00d8e7c81d715b4190406180621b740e5842103c61b9c3748b37096e01440588e29096a209c4d585c31942038468f88cf0d3a14842dd889500862cc459683f306ba2e940308b310521018667d831b06220182058ce29166e12d425b882713562c942e18ca101c2347c467869d0a4216ec44a804316620d745968ba506ae0a4467d831b062201867cd839f0b32052422d40519c520a5c795403183962cdc21084b51bb212dc7b0866b104e26ac73b8f8d1cc603747788a4f006201b4217806116623ad41ae805113fa2b9437983e51abe2d947b98b2519b232a474e88551ace0a7c3ab8147093232245c785d908aa1adc14a8cc300023e141d48bb11bce1dcc3c5817b1b5a32ec7358215017e3af476b8281167a35342b68ec91002248c62b80b11da2028413181c3180e114c1fa8ee308ba05ac6cb8a6d14de28bc00186d9173e104439e8e230e86071c220878101d6152c07881ed09c902c677880611d6a072c59b8421096a376402883e519b2215425b8d5f1ace0a7c3ab89ab149e1bcc5b2866b006210bc598835d028e2e3c6618b2519523e141d48bb11bce398c0bd8cbb042a03743b9878b1b5a39ac05f8ebd1dae2cf41408d4d0ada126422a800100da209c64482950d6e176474e8ae513fa3d843d58e771f1a3b24400892318ae3b4405081c308a605ac5cf804b1b2e104471181c70f02152c2728b3f13f603ac64d80f101623b8c6a48383031d07b66a4818e838f0fdc7728e7d035e133a0e1cb31011a0e5c192844d067905ee0e58b37084212d402884b71356293c3798b650cd600c40a3849900da209c6448ae50f56248c390891113f5051e5728e290afa07ba028c06116620d74018806d03962cdc21084b5096e293c5d2866b0f56209c4d58b2d00c6014401881cb166e213c466841280a312640708b251d3a0fcc0a388cf16ca23543548bf3093619642e285b505ba114c2cc8a2f050a0a6c44689ad00be070c0bd811d00a23d345e74147965a3a74031816f085e209c4d581470d3619643388a2f14620fd20a3c45500020b0405085bf145a223402f84e280c300c403681cb166e108425a84b7149e19ac41388bd17a201843d5825480c311545f986590ce201840e58b3708422e94018842f109e104c2014061945e28c41fa403183962cdc21084b5096e293c33587ab104e00c424c8be300c22b943798b65191227d44fd8a3703de1c7448840bf9cee365c024406183962cdc21084b7096a293c01880e119b221545928e9d017e2cc475a849917c63d046ec8ba51ec219ac41389ab1cee3e3473180dd1de22cb46d783f3028e02fc59881cb166e2cb421084b7096a293c01880e1164a) (q (ReplayFast.packedGroup 6 0x3c0098b270f5619ac28186f30eaa2d9469389ab143500ae02e82cb0185005e0078013164e1eac33585031086126406a800f0026210c24c8b5f166a2c9c3d5866b0a0629843aa8be31c162fcc55084bd165a00ac25a8939164e1eac3358013001e210c24c875517e60b6c2818e0b166a29845af8be31542115441184bd165a00ac25a899906d626ac4138017019606940738a6f10ca225a073c827108626ac31587d70a5e141c44a8439111a194c448861d141e28ac3568b1281ab2cdc37582708057209c0e58f271662210c4d58181112a217c43383f8802f22840738894801f2c0406a8b3500562cb459b8385160a2c0459b80f7002e003c42c83ae81ef2c0459a8d5b1662176a015c101164e2cd406a843316022cdc5e580130f5619ac2818a610dba00ac3e4857f00ba2b943798f3701ee0b62080cb3501aa356c598843316022cdc5828b2502022cb47cf83f3147e1f7a080cb270f56004c3358503025d03de5938509184d03c66a48b27035e1b6405d8e7c81ab2c0459b8b0515fe2f2c59a8013164e1eac3358a61034a26ac42180f101aa03c4009884313562c0459b8b0515fe2f2c59387ab0cd6140c0d286dd0f9215fc57286f30366209c0958341040610641e3865281ab2cb40d9882701aa2fcc3bf88d30af60d046ce86150c2e217c35f83770d162b5449140f180263c9c598884313562c0459b8b05166a2c940788013108626ac5828bcb164e1eac33585030dba2b9437981b3104e0c7c5b2820308aa06046ce857d112a24ac42e85f50efe0f1a078cb2d104e0d0460784ea81ab2c9c3d5866b104e3c9c598884313562c0459b8b05179613840c0889510ba0c9c5d040bb964a32a466c8d97128502362f382228027004c59a4079965a05bc6f4406d96620d74161841d0082166406d806d011a1b92036c04116620d7417a8589011a2a1c06a82e102760d0a028ce771cc61452018c7170e32248a015cb25135e13341f2800788de001a009c0130866072c59b802b174a2bba015c4a10027072c59b882700622c9c0098b3100560e440288081017603dc03c80eb01ba00c459381cb166e00ac05d8e9d00262cc416e816d01c607940b18041083a005c1f98269092605bc1e88391010203dc03c86dd085e01b41ae8827135629a40518b9f00be073c0c688951d9e1f6c67d829506962924048809d1a3e1bb410840dd9d6a2cdc25a8dd91a9633e466c81050eae2c9c20e83d1077a31bc7668bb11bce398c65d82151b5a0a746af80dd0ee61e2c4fe8ca9166239dc7c68ef11ec203c42e285b505ea330c1128d971c06179c28c8ebd07ee3b5c1408569167a15b4764832081e32c9c217841d166e37bc1e88391010212ac2588b3106ba26ac68f80f102d62e7c19540f19356347c2cc80f080f33a741c8808106ba010441389ab165a0b740f28163165a124c0b782691e4a29a403c805f19f6242444a40f781763a740e58b3700622c9c015841d085e004c598849b0b1237bc2cc835681e32cdc1ab40bb83962cdc0188b2700560e44040841d07a210bc0098b3113562c942e18ca11a3e02ec59285c300622c9c20e81cb166e00ac1e88391010226ac68f842f0026126c59b841d1bde16641ab40bb96ca119c2908def099a0b0c5968b93013502064278a7a80a3072c5c38b368057004c5988031104e072c7c68b371e8201440408ae5005602ec07889ab109a38a45b2857d124503c607580f1164e3a7416e838e81e33d8475a84b51bb2352c67c84d30eae2c9c63784b7077a3b345d88de71cc632ec10a8dad01ba1dcc3c58cd91abe27f477880f10b6a330c1128d9704ce3af41fb8ed705021e042b48b3d0ada07c2078cb27096e12ac2588b3106ba107402089ab1a3e2dcc195835707f616645cf80ad035502ee0e58b370062004c5988051010200ac74e8b27083a02ec1c240eb896e0d74593841d008226ac2e184cb06fe328433f81a7138e2d94048852106962dd444a831119f500ae1ae8b27083a01044d58b25099a0e8c2e18521007e001c5b284b70c620dfc01587508103004c5988031164e072c59b8b2d01023a7416e838e810301440098b3106ba00c4593841d104e26ac0e58b37164a170c04080eb109e21ea075cca11a3e2d942908895073e044a05dc8271356072c59b834101d602c64a7888c810300c4028801316622c9c02088271356072c59b8b0515f60d040408c0f07fa0e12040cb250b86107441389ab109e38a43018c11114a15ec4478637116222b4273405180262cc40188b27083a072c59b849b00a23a742c482dd165a19d479e8a71104a16641ab405180622c942e180510026072c59b849b166226ac040884f0b32347c1ab4081964e21ea030cd3d094a15ca028c031139e1b9c0098b31164e107441389ab03962cdc5e58aff160a2bec1a0805115ca19d442284cd1e7a28dc088877f14e229b44128a470432308c427873d0cee2252028c49b16622cdc5968061165a2cc40208b3700a20b141444051939e10744138603182239cc79c888f085222c427382b6802700c4593841d1356072c59b88bd17a20144217839101e226ac0188b27083a22f4028842f03962cdc1c880b1164a3a746548cd91a9633e41e88a4b1986137c3ab806d13d2010463788271cee3e3473180dd1de2126c37386631abe2e0c7668bb111da0c5c3b98e130176) (ReplayFast.packedGroup 6 0xce1318898805701dc60680f500ea3022014c78b1671009e30a8309112d004e5968ae506720aea007cb2d0dba0c2a003c00f000e004c0138b25151e20dc59b4007966a009c59285c30056004c42182531e2e234c4678a8f166e26bc021800f034a209c3e6807b000e29c42178dc11c162f8c5a980a9090e3a22003c0130056009c592800f1e2e233c46985c300862a3c59b807b1086094c346802904c61354019804300522df4009802b004e2c9478b800704c62c943e688271086170c4d781a500be043421c8e3f08320bdc31b80a3145a245c1bb825a800f06fc009802b004e2c947b6800f1e2e170c0218a8f166e00a413188d504d6107c0e780a3000e12ac195403380aa1a2401940a390862c944d7812b0f9a209c2e181a51c7e106417b85d3145e2c543294029802600ac0138b25001e3c5c46788d30b86010c5478b3700f6210c129868d01462c9478b85c31eda2cc446a8a8f166e05bc1c8864f009606a404d802903ce02ca051c055006605c402f84e280f712d40ae4055964a1f3441388430b8626bc0d280330a42382c5f18b53196e2b540544033964a210c4d788610c29009e59a801301ce003c02182690056004c0e58b3707e6009c02a868308660fb47cf85ed147e3dbc0c4858909ae116c2c9809116be210c2018199032a03bc07c836301b1009e007804303962cdc1f980130eaa09a44d58f271086209c06585c30b8a349c24d8027181e0c0c11b80071432047445183fb007200cc22d858908a60a0c227810f09062d8a013c00f0086072c59b8cfd1bb201ec6378d5f002600ac5af8cc30d86359c6bd80cb0b863e1411387551a4e126c42184990b962f8c7058cd90b8a0fcc0518f411e4e3ad44d58f8d04d232a477889ef12b6074c07b8d4b17e6196c3f0802702e2017c2628b9f0c2a005c0c48453039a06740cd819711461274201840515ee2dd40818107096212ac6828349091e0f8c0c3848881ef39dc4e486c318de357c6b38d7b0fda2c743c580ab1bce08e459c8daf1ec2268c7368ab31d7a3b5c1408d4d0ada07c40a3878081cf3c9c59840d98b8e08aa065c013001e00ac02181cb166e0fcc03d80a31e823c9c75a8e77139233f46ec8b5f19861b0c6378d5f1ace35ec3f68b1d0f1602ac6f38daf0eaa210c24c8f61104e26ac7c682691de2286c0738227047204045388303046e26b450c813f11360eb406580d901ed0406007804303962cdc67e8dd9002600ac5af8cc30d8631bc6af8d671af601ec0558de71e4e3ad43aa88430932039c1138239045625f41f980a31e8239dc4e487ed163a1e2c6d78f61104e26ac7c68269034a3bc44f7895b0202074c02f80cb0d0210e475e8a6f1cde036455941018086003c0098843005608ac5a881cb166e34c479389ab101e040400384b109560caa080c8610c2903de5598ebc81cf2e0c7c28d4b17e60e543cc40cb9672032a06aca4f0d45032e76b82811a9a15b479081f08147209c3aa88431e4e26ac0e58b3704d206940b78609085e2a1453483910146073c02f86150d0210e444e8a6f142228bc30e80b30b96349c705866310461a643b7877d002e24443f38ac705aa2d0a059c843045634c45a8838f0352120c229810702060f3c6fb83d680f7209c0158013108612644d581cb166e1d54007804304d2069436e8ae5016601ec2e185c50b96349c5f188450cea05fc5198d3f0efa291c538896303ea005c02f800708f6047431481ff03fa12c425581f716ea07340e487930692048c23e84a880f7004c0d2800f008626ac42180b303962cdc67e802b09321d544138d310196004c421802b04562d444be800f0086072c59b8cfd0dba3d1469889ab14362b9441381a500be18543408439114224ac537848716862b1c589807b04123b3c0e784150906238c71940cb819629c4607872b1e7a1a2426a40cb83962cdc0ff81f9048a120a059cae50dba209c1348a8514d2073c02f8ecf0c2a1a04450889b125629bc5088a2f12c61f0c2004043801e2cb426d8837165a1b7401580131356032c009802b16be330c361800f18de357c6b38d7b0eae11447938eb5165a125c4218499139239dc36e84db13fa36b40d28ef100862cd43aa8ae5096a37640798de7163a1e2c0598d4b17063b3465d823901b22acc75e8ed705022cf46a6856d018633642e182530afe1f241be8333094d032e59284cd0a4213ca061ccc30d8631bc6af8d671af61d5c2288de71d6a352c5c18ecd197608e459689fd1b5a03645598ebd1dae0a046a68f6119523e344e4806307ee1e042a581f109ca3d0404181a91d6a0b4c7648039158a074c56940b38dba1bcc5278bf31a4e1e62031ccc31cee128a021c01300562d7c59684db0302010a015cb01166e2c140158043966a004c4d58843104e303c021405d997602cc5ad8dd880872cd41fe838480572c0459b8b05000d005e4d588430fd1003e06a8b27166a005c6ad8b31001e004c3d5866b0a06072c3aa80c3165a039c0078b270f56004c33585030eaa00ac34d8b651a4e26ac50d402b964e2cd400b8d5b1662030c59683f31f3e28fc02e800f0f56004c33585030eaa382c0318a6105b61b04236895d008600ac0c4858908a6135c2c980cb11b22d946938f790229039e59285c31e2e236446a88d30d361aa41dd84b50ed903560e58b368197017421980268187))))) (q (q (q (ReplayFast.packedGroup 6 0x10cc15f864c8007001c5988b35000600ec209848b00ca2cdc1c284830ed20a4427a835d0b861eac0478b05096a00cc46a88d3119e0ca41ab810d107e2fcc16183fb08a6201429d8169010d00ce5828b31070a120c3b48413135e170c31884ad1a320ca43fc884d1c16118422b85890bf205a4019408f966e2cc41c284131c3e26bc2e18ba105123a5435e88d51a3e07944338afb07a210143bd8a7109862b9c24a882701ea26b41fa840f18ae08fc13a8a570a1a175c4cf89a1061a12ec28b850f0a021f9c3c486c8810f098c0254065935e2cdc1c287ab165a1b743e483e517720ff40b08a71109e0b0c4138dab135a07ec19c80871a22188a01dcb3500760192043c8d511a6233c13b841a80cb2cdc1c2843315dd00ee0018b31166e120c59a8385072a210c01d808711aa170c4d78327095a209c0324087966e11dc7d084b501c100ee59b8b3109062cb401d88d5008f209c12b403b965a2cdc1f287c90dba210c4d7838515d6011c53883fc80072cdc59a8385000610cc57740279eb20454056400f828e31f44c9805b02f60162001cb25166a2cc459b84831356000c134800f11aa0c8c1ae82911d3a16245c98169004e02440ca82af0675009e66c8b35000e2cc459b84831356003c1ae8b2500060fcc191808709fa352408288551d3a365c25f8f971b4216240b4838508261da414880051cc63b24134808f1e82209c73b8ca91de23ad479887f91c06213c58e80270f16242467d803b1d4a20140e9833b166603945a28cc3121e2d2406584451c26270c6238d4d1c563d6408980ad00b2016c7b08992815b2c147b08188810f2cd459b8b251662000c00789ab11aa209c421886704d23a74430858902d2009a039cdd905710196430823707f9003e592800304d22cdc59883f31356209c0038b35070a120c007835d08260a443b4883f021a084c402884f0b3200ec0b48cfb1212009a029c36d022d003e4218003000e2cc459b8483166a0e14592826907e626ac41387ab06ba13d42098291107e0434402811f00a600ec1488413070a01940b4838f004e228c4318865001d01962cc84031c36228c11b400f80e6076c35f4003811e3d044d588271cee336442a8b2519522cdc0038b35070a3bc459884831d6a3cc45968dad15ca27f403288d5064a0c8c1ae89231d9215f400189ab16622cdc03288d5166a2c944218867131225f44218b2d15ca26ac41388d5124615f400383850f56104c043886110d21a6c34e8237112e0bec4e28a6f14da287c3be800e8007398c27e80050826389c74e8e1f1a921624082849b015a1d5c7148d9708a23684212816d1c261e2c0578a71129e27145cf8f611abe2c1425a84b1095616d40be8dd91986000c02a805111c22ccc6238ebd158a2b245a28d4d063a2b4c7158b4d02bd02be74985fa80cb2c9459b8007166a0e145988483015e019459b8b3101e602440c740f39d6a336442a8b25195202bc5828b5f1986010c3ab8451165a2cd459b84b51abe3e143fb8425032208e473b80f313922c743c586dd1ec2293c6ec89fd1b5a023c7a089ab104e001c7788f311b2e104471182231d7a0562032c35d08260a44713883f06ae0434109880507f61664029803b015a33ec03281be815f2cdc0038b35166202bc3b6417f996a05da0accb2d15ca3b240c68d810aee1d1c62b86df16c902be59884831c4e02bc0ac416b9a9a05fa0acc3570c21023e5928b37000e2cd41c28b31090605641f9826902de124c0b588d506460d7404786091725023e28d8b05011e05bc13489ab104e210c50d802710ce215c4d588270c1229a4229805f0936065c340408f88260a443b481950336023a0b5cb35000e10bc0b5419b8076071467d4195966202442c6833a82b3209c59b8b3109062cb40ca88d506ba05640cd809106aa0a4419d419b800e2cc459b8b35070a0d742178b250906066c4d58b31166e065446a8b35164a210c433819d095a210c4d588270f56001c043886110d21a6c0cb8896833b17cc59b419b88260a443b4808f078a00ec67d8065173d066602d8058832f28845244195966a10bc003816b966e0e1459884830826389c1ab8e1f08060f042cc80af0489000e0ea800302d5021e24184f51c4e3a747848086832336b46db8b2d13fa2c946548cd91e46365c06b418d82763b445a2813f0319063e598835d0ff5010e0828cb50085061e5a489c3030d06365a48d4d1d55062629e899300b5061e08a8c47030e01620bfcdfb02fd061e61b805a830b35340c0cebd1bc605fe798814718fa264c02d853d02f712145a6815d07b23d020b8ccf713263cd463e416d9cee2c74349877282d73b7476f81d306a60d340e841638a962d2a0aec7b11695051e3d88f4a827f3b5c775413b9daa2cea09ac6f7161d04be7c589b082573e2c579411d9f162bc208acf8d1361044e7c68af280b73e34578402f9822016c017411194e22092087c1a3166d04361cf8b30820f1eac0d8410385322caa080c8cd166903e61c2872881ef32ac59740f5836e0b7a077c0a90fdd039e2d8842281bf12ac1b040d9837a2c8a065c0a90da902ce17e82388153137c36540a399b235240828b271986243c1e64077965a0b240e987450bbd01d6592811f00a60dea02accd910aa1b1c14f8da1197639ac73f8dad0316357c208404781be011a021c5371af5) (ReplayFast.packedGroup 6 0x1c1c2800305f239dc7938e6319b2215400b8d4b020a1d5c2288d971b421094709800502da3bc45928e9d164e31bc01d8b2d017a27f44d58f61195227a479886bd08c60ff402e82c3018e130c7358df305220b34661860b1cfe37642968eb31d161f542768e231d7a3b0473e8b39010d005e00b8c6f19b221545928ca9000622f400380511496330c021875708a23c9c7318ef1166a104c0028d5b1cee00ec7a08b2d017a209c4d58ae5095e2d7436e8dad070a3d844f48f311d9202ec25584b50962376406182591bce32ec6af816d1c2639ac4df808d0c1639fc59c8c47168a35347158b4d022a016402d89931eb23d447a983e11b021ea419883eb1c2a06bc0068eb31d59030e2e385d91096035200bccd910aa2c946548003117a001c0288a4b1986010c3ab84511a9202a42128005166a243c0c881731ab639dc5718f271cc639ac3058ef1082600ec7a08b2d017a209c4d58ae5095e27f46d683851ec227a47988ec919ea2ccc5a280bb096a005c6af8251188e35347158b4d022a016402d89931eb23d447a987a907d603c475f800c817722f441389ab1002356c57286bd10ce23a44738107129e0fd2028cb350826000c59688bd13560e1458286bd10ce2c146ad8ae5104e26ac45e880111d2239c083894f07e900ee0018b2d017a22f441389ab15ca12bc4fe8dad166a001c1c28f6119b221545928ca913d23cc41ec842f01763bc47938a4b1cc6330c00282f90826010c73b803b0eae1144061800700062cd405d8ef11e6227a41c28f2705f2001466c8855164a32a445e8a4b1986010c3ab84510be612d46ec8de702da39dc7318e13165a357c4df87f7032239ac3058dad011a2ce45a28e7f07b2209c4d58f611d9220046238d4d02ba045402c805b13263d640a38f3519ee3b440288081053a219c41a88e911ce3af40838e5081872c9c6a58c6f035208cc0208081121e02a46cb84ab096a12c475088670322109406b8dd915c639ac0b986b91c46182c1288b39168a030c75e87371d660bd46fe40c39d8235340ae811500b2016c4c98f59028e3cd467b83191abe2b3a05fcec91002311c41a8d4d1d7a0574768811519ee016479a805b028e31f44c940bd96ba22f455f80091b1d014673b8cc3165a27f46d68b25195233646a4872d1d7e365c02840bb960a17ca05cc72f0e62248a01dc9ab000622f401d408d9cc639ac73b8e13017e094203bc269093e05941fa863b15ce081410380b9172602f414383b480db01e45c982c108a61c7c0a288e711d2053a032c8e90659018e24187f8802f35246ec80731abe0232001c003166a03e41c2843c80273af4006c13b168a3b4409f8d4d1c562d340c681151ea6016452b805b059205c2001c003166a10cc57740038006004c0068b31164e023c0b3400d8026170c5988003164e023c59a89ab166e005c1c7800d1a3e018c5988003164e023c0098b35166e005c00684831356170c68f8477096208ac5a880df104e01942e18b3100062c9c04788610455019630a823700be0cac407406386ae0b42006c003164e2cdc00b8b31000e2c14006401780261f345988003164e023c59a8415104e26ac59681fb0dba1f242bf8ae502660ce439d803919422d842908dc1099a005c075894e80732bec582894f1239004e5988003164e023c4d580131602234400480648027000c6a58cf919b204143ab8b25000e2cc4593808f166a105441389ab1cee31bc75a8f31166e004c1c7807b07e63bc46ec82d11d92272426e8d97121e36847cb838d05e2379c11c8ae302e6046409d8b45001a2c1407088970b320442009c039166e3bc459689fd0006352c67c8cd9020a1d5c2288dad000e2cc42418135164a32a45938b35010610547b08827135639dc6378eb515f62bfc58283d10d7a0ffc20284c3046e330c48780a90c2606442a4816d0472357c3c580bb1cda39fc5608ebd00da2c1459689fd0dba36b479889c90026227c3c287c31bb203240318b391d82021a01ccb371de22cb457286dd0006352c67c8cd9020a1d5c2288b35164e2cc40038483164a32a404184151ec2209c4d58e7718de3ad479880391de22cb457286dd0006352c67c8cd9020a1d5c2288b35164e2cdc5928007010631bc75a8f31046610bc25a80771bb20ef42778de71d9a05b465d878b04722ce45a280c3166a000c5938233165a2c9419780dc8187030c06e40399e82039459b8003164e10544d58b31007216d4197822b1a3e08c45a8810c8073001c5988b3709062c940018b27010610540778eb50006352c67c8cd9020a1d5c2288135164a32a466180a9084a15240b6878b121e064411c8ef1165a27f46d68b2718de001c79888a3114200e46af8933017639b45598ebd1d920632077c06d10f503967468615112e08dc01f8d5f0222253c03b8cc3121e03bc25a80a903220c5c6ec8239172e2ce45a280c300d903867b08b351146228401c8933099e311c6a6815d022a016402d89931eb238ac7a085990351023e427884310f501b6245806d0296389a043cac9168a05aa01dc5c71389000e0018007010e23445988b010dd62ea4148835d13562cd400480f9082600ec1df8d9f058e20ac3fc80910676325c32b403b91a22c042e4803a810f000c4688b011356210c0048065893225b401dc1530d0900ce2098aa880072cdc59a84130006)) (q (ReplayFast.packedGroup 6 0x3c79a8cf71da23af4769818a802f2c9c1c78415070a2c9435e894f080a14cc44680370182027c02f828d14261e4a006cb3716023d3a000cb35004600ec25a8b05164a3a74009800300920004427884b109a25846da8e0b01aa11a45bd4001800e2cd40098b251d3a000c7938023071e0104024898700a23bc47988d5b000a00ec25a8dd9002e336442a8ca9117a2c145258cc3008602ac6f3816d05ba3acc3c589e91d922ccc5a28daf1b2e36846db8e771cc6384c5d589ab1ec2024c2ec85cb0056382c000845300f202247a0805303ea090449b83ad092a37fc2ca8e6b0472059473f8e0309da0032015cb251356000c45e803b160a17640038b3500263a747938023071e0104024898700a2260c7788f311ab6001425a8dd9002e336442a8ca91496330c02180ab1bce05b416e8eb30f1627a47648b33168a36bc6cb8da11b6e39dc7318e131756104c3d58385104e3d84015882715ce125449a88e911ce0cb42648a750bf61ac45378a6d13320da42db402b8056261c1c78385104e27a445e8f3105861664036809f01123d042ca8c0902ca380c4e18c471a9a003c7158f35169a33dc08a8ed100b23af402d84ed132639fc7ac8e6b1b0231646ff402b8056080408889e1046e26b403b890708b5003675e818d001a3d42029cdfd1b02061a028c1e711722e4a024cec9002e36bc5928ca919b2000c45e800700762c145258cc30086365c6d08db7166a356c00284b51bb221540558de702da3c9c0098e9d00460e3c16e8eb30f16010473b8e631c2612c42558bab1de2104c3d58385104e26ac7b08f311ee613ec43386e70cbe171c42780810e1e08040888f41085601245928e9d071e0b7402084b1082609a41c281e7172611342308b7b04fe22246bf83b91b52049c151819f06b20a941538e79012e0dbc02980948093012459a842b164a004c13488271356000c45e8ae71c9a123c03a80a11a0a1e3402f81b508e2083c10b831105cd0126024809d013e1c7c5bd8937181637f46c08359138606345b38ebd1bfe05e421a4049964a09a46048205043a06d47484023800e3bc4798800313d22cd46ad8005007612d46ec801719b221545928ca9117a2c145258cc3008602ac6f3816d1cee3c9c7318e13002636bc0518e6b0c1635244878d970092094459c8b4517563a7420987ab04d20e1441389ab1ec23b246238d4d001e3cd467b8ed11d7a3acc241835d05220fcc70f826f09ea1da40118eb3106a23cc47a882d1ee5008e24a871f0046142c47f8a7503c6091410281690b11008e1c28f7310ce126c427858902aa018c227815b00460f0c15482a2801f3cc4007403b966a2c9474e84130006356c0098385104e26ac45e86bd08c60b0c5c980730bb225b40a98d2b007635241c7894f07fa102c032813c8077001c7788f31166a2c940098017070a1af400188bd135601cc4b681531d9227a44338e9d08c60b0c5c980551ab600146548cd9130a330c021890f045a05b43c58b33168a01747938e771ec2365c028878f0075014659a8b2500260e1435e8003117a26ac039896d02a6219c74e846305862e4c6ad8d2b0bb2104c3d5882700622b9c23a859108fe014202ec8bd144a017457080ec80e7004c59a8b251d3a118c1618b93070a1af420980031ab6209c4d58b011a5601cc6a4838f129e0ff4205813d01b60192039c0071de23cc459a8b250026005c5808ec9000627a46ad8005195233644d588bd070a1af443389851986010c487822d02da3a7423182c3172601543c58b33168a2bfc02e8f271cee3d846cb80730f2200ea039cd97166a000c6ad8005164a32a466c89ab000e22f41c286bd10ce26146618043002e243c116816d00263a7423182c317262c046958aff130625ec7938ef1082639dc3d588271ec227a47988ec900622b9c56a8a6308ea16443108eb308fe1e2c5998b45007600640284065911a10c404f805f0f2604840918d0518820922013cd4d169238ac013405d930625ec45e8a250c422b5407640559d6620d424a877a80a3253c1fe840b111a26b42188d0500be1e4c38f80650c7500ee6d780a91b6e398c7988dd900e6055c7358c4700920612018c9ab117a219c6ad87ab104e03b447488e7065a253c2fd4017966a000c00b88bd160a1b7400989ab104e00c47b98ae50f5620040f788e911ce1c843864031896a1a6c05c83ca802f000c59a8413070a02ea009ccd910aa005c6a581050eae11445938c6f00763d040018b2d017a22f44d58ae513fa36b459a80071ec22c9465489e91e62001417c8e771de23c9c6cb8e631b4210946db816d1c26014458284b514960ef46ec8cc301ae10dc02a8e231cd609443058b39168a004c3d387af006225ec02e8ec11a9a38ac5a6811500b2016c4c98f5908d638d2018cb27165a1b7459a83851356000c45e8f7309f6219c33a876b109e023c33782010e021bfc3474013800e3bc4798800313d22cd417c800519b2215400b8d4b020a1d5c2288d971b4210940b68e771e4e398c7098b2718de36b46db8051096a376459686dd160a0ef421b8e6b0c1622f45258cc300aa0944041803b1e8202f441389ab15ca3d840188b39168a3b2440080bf106a004c7a84031896a2c145938415165a3dcc4338675109e0444519830706022664018870e80bb39dc6d687371d7e009403f4051966a) (ReplayFast.packedGroup 6 0x4667778b4d020e046402c41479d5a0e6402940559bce0152017c2ed114600ba046cc610119051659a84fb17522d4427e408d9c5e02320a0cb2f07120e1c06988da825f3184710411d9dde2d34083853d0233047408a8119025e31aa05dc0bb023904fe426884b1b19044e768813f1a9a150c67b81631dde044a06ccb01164616d427d80d90b0504e659588ab1d8a04e209ecb35073a0e6c59784b501aa131a09dcb2302662a74551884d171d04e6616845d0aba1f9a05dce2b0229015611c80bb00a904ce59a80111b1904be4358f308257005c28940f39d9203cc0418ed1105104962da855711a63e4a023c193111e0a8402340dd8b66036a054ce7719821b0c26f875702da2c746f381250151007e19b801f01b9049e75680531d1a007413e40b99b5e2cb466080171646089c05c817482473304029827b1d5904865918b31130a158c465890d0b162c8c3dd85630dc2047c33287450e25047e59189850b5e17ac22340539cee014a01dce770075044e08a81130331046e5a68003822a044c00141059d92041200bc6c3002e2ca208ccf5b1dc1045e7ac812a82273d6408941159eb23b82087cf610229041e7b0812e820b1ef409d40f98f1604ea054c0a9176103ce2768ebe812716d40494007800e2caa06bc0d71651032e0218d5f137e1fdc0658b2881e315240b640ef9bce0bc40b640cb9e1e32d406540eb96ca26ac714896c81b7036c59140cf819e0b1c0b040e596520322020ce7713461f4402040e1966e1b8c2684031966e2afc371803081bf38a45d340dd8436388a06dc4ff182d010e0218b2881ab034423240c9966a10bc1c083fc818730440a083fe818315743a385770d5a27ac31a85a0817f2c145af40bd801219f204ecb291abe027205dce171bfd02e64788c7113bd02b659b80630211028e59b89cb1aa5025659785a70129027e6608b23164a335c66d86d080ff357c5948b23164a336c03f409d98de101a04bcb370b4617dc0534095966e168c52c86430272276408740519982137c6d08db71646117c29c824d0da1007e66c8b25003e0142049cb2f0b5616a461540918b523234213408f966e2af430d408d965e034c132822e8113020c6a6408795922e32041cf1f027d020659289af183901fe6608cd700c2035a03dc14d041501de1c3816080eb1284039cd6b068d01b625a83851701003e59b84b71e623d840078ef11bf5019625f8134807333bc67689530c7e00e2031c5b30b5e17da030ccc105662c8a02fc5b515d101765828f7080ab39dc6f38e13035a270c6ff813719c1014e1118ebc80a3281c19b404993960bca023c2ab0b35010673b821f0a8100ee67b831d1a6e3adc56240398c82203201bcb3711a2329a018cb3715be2304502402b823a282a013c55507dd006e59781dd0901003645e8ae50019005e0bf84de800b00140008b2f166a12d400d8b2d0afe011c572801700022cd459784b503d207ac3084017924214d400b867516c9006e59781e11be100662d489d0802f26e42e0852104c1004e64b80910675003641389ab095d001e3a28e8e800b00045928b35165e031425a8c3f04ca17bc0f585328007016c5054001800622f400b8003000226bc2e18b3513d222f40038f31070a004c5938d4b082a33e40068b0506be12b423984ab096a12c401685871cc6213c425884d011e02044bd89831bb23bc46618005008228047b08e0b1d663d0426f8d971d4239dc5a98d5f0f9a1d5c7cb8e351706379c333816d1cd608e43c58e7f16722d145a4811500b2016c4c98f591c5635347608ebd00c213b2006c007166a0e1435e80131a9633e4593841518de00044d7800313d222f479880050812365c25f8827129e357c2698e3f135a3e5c6d0844b19862e0c787831702da003403d8dd9071a3d841198c211de232840b384b31e8201543c582391d9239ec5998c470f522d14013400d881222f40064017966e2c047a74013800226bc2e18b35000622f40098b05095a12d4425884d1c161472009c007166a0e1435e80030002004c6ad8e77135e170c4f488bd1e62001420988271abe3bc465081671e4e2ba42598f6108c6398c66182c3058a1b0c5c980551d9239ec6b7805d002e36bc0bb8d49015608cc03d894f1e8237644d68de70f5205b4709878b16662d145a48115015a3d647158d4d188e08e44e180250036397c1c940179de2001c7988ec9000627a445e8001135e2cd41c280130d7a059c2598463058a0b0c5c980551ab600142e18ae91986137c3618d6f0156357c5c1805d013205b43c58b33168a36bc7668db71cee3c9c7318e131cf634ac7b08ca1104e104c6cb8ec7002e376470680190f0a097c08d8243005612cc45e88271ab61eac4d7803115ce16441fe894f181e26b4300869511d23982015c5f307fa253c11e8f410862088469e87a913862d2462381151a9a2f140564023885a229c3b040179cc63cc40ab8103188e39ac6a686b90301004e45e8d5b165a0f94006c3850d7a2cb42bf87c90dba26bc2098ca115fe00e45e04001800622f4006882713563d8466c8855164a32a459a8003117a001c0098001164e352c637807b071e04146ec8ef11e4e1d5c731800505f23a7416e8d971d663e5c6d08de702da1e2c00b8b051756292c661890f071a39ac11c8e771cfe33644f48f311d922ccc5a28c471a9a))) (q (q (ReplayFast.packedGroup 6 0x223444b80e3004600c454c8a89122100e659a8b29003233640248b2d00062cdc46883a7002a3d046d780070522104c4138e7715b6003475a8cc10d86365c25f8b2b16460ffc11486970fbe030c1c3838906ce10c40698b0115fa2be461f87d90c0a376c01c8ef1025a035402687e3142e010c24689f1164e35240a180fb1f2e30a41788f3100a21b44054852504722b8c6af81d900220f9c752835b00fa0212018ca330a9a0c4c2214025968a3ab4044802a8033000c59b8009135623440248015165a001c1488b350826209c56d8b2b1646168c2d486850bee2c045948025109e0b141618651003205043028c61129e034c0538a330a9a093c1ed889702920c4c22e86190fb6157453e8cfa804b000c59b8b2b11a2002459185a30d0a2c046ed8cc10d86365c25f80151abe005c7cb8de701de36bc6148b3516522be457e85a9135601247a08b2d0826209c73b8adb001a3ad41ff82291822050401880d5009a015c7988b271a921ffc5c18045020608e45718ef10032398c6398025020a020c5a28d4d00561244499824712be26b2024c0151e8236bc5968b35082639dc0018b37001a3ad466086c31b2e12fc5958b23164a335c66d85a300863e5c61488d100121a145808afd15f2376c0778de7165201fc292823915c6012416282c3067e3bc400c88db1cc631cc0828127010635342a1804f129e28340378069029a0e941d08f311ea200aa027cb2311a22cd42d180090bee26e44138adb146615341278313081901265958003166e2c8c59285a3166a00544138adb082608a40188f310186304473b8cc10d86365c25f8cd719b6010c7cb800911a21a145808ddb1bce36bc614807f0a4a2b8c0068eb5047203bc57c8afd0bee3d0477880191cc631cc0828127010635342a1811d010e00ac7a883eb11560fa41ea4031966e002455e89f501461bbc3f9401581922ca2008ce7700a63ac404181050061000e59a800300da2ca2001c003166a0e14003848307be104c5958b23104e26ac5eb8b290d7a253c23185f3058a0b0c008827711aa17ec05786731e7a387a008cb350022002432380bc80072cd41c2800709060f7c1488413001a3ad466086c31b2e12fc5958b23165a36bc0f08ec9002a2c9c6a487bb09ea137c7cb8c2916521024413894f0d7a02444d589ad111a118c2f98ef11e8200fc6ed80ef1bce000c6af8b83020608e407c80491356209c4d68b3511a2013c16385fb077e2a6c52b8a3c80931db446a81ef13a2315c2fd8c3d0c02398c3d48f13026e336401282670106021c6a68eef0a86046a001ccc10d86365c25f8b2d002a352426f8f9716522cac59a8409000e00344d58413070a253c41386bd111a2c8c2f9803f1bb6379c0778f411de2118c4d681e101222c9c27a87bb1d9236bc24183df1d6a2c9429f8cdb047e040c6af8239013e03e402980831da235342a180031356209c4d68b2b166a234409d82c7017a30f454580fc80071db417488d51cc6315c01d87a91dde000a00ac007166a07841c2848307be0a442098b2b16462ca41c7840904be209c4a786bd002a2cd420983850812253c413838f09062c8c4dc888d076200fc64384630a660b14192806900f63a5200ac9ab135a223459280d50b123a5423c88d1009200fc00a40279356209c79e8e4f1359009673b80a518e6009a00ecb1d0ee6009400e83830131011e4d58827164626b402385571c51013e4138b2b001204cc027400d96562cd400684b50a8a2cdc55f805e801b001c5958b23130a22f404b808d166e003459380db1aee01dc42789ab0fe21fcc477865680ef025c595808d00ed003659b8abf117a2c8c4c28077109e26ac1d58ae9001a02b45964077966a058403b8092811b2cd4591808d109e0b1416184d915d2024459440a784961eb411a409796562c9404b8b23117a2614592833f011b0ab459a4031968a02ea003cb31000e2cdc4608b2b157e2b6c0838b230ac6017c018898501b636242c580dd011a2cb4325812d1cb6212c57485c7187e2ca2049cb37166a21446b280a680bf2cdc56d8b2300e635b409f8ba680632cd4593841d16622cdc4608abf15b62c8c1d58985135630c40068b2d018e00c45bc8182801b2b6c59a800d025e3e240688d64801b334c16282c3041a2e62003cb35096a2ca42048093165a041c5948265166a12d45918b2b1662158c413805f0f76104c1c2894f130a22f44d5800d0d7a225c2f2800703c6109c4ba405f81262cd459484b5020e2cc45918b2701aa261445e89ab00be031c231828717321364048405f966a107425a8b231c121014427805f0279024e0f08b35096a2c8c5988985117a024c4d58b9908c5041e5958b25020e2cc404bcb37164634ec004884b1b1a025a083cb23166222f459a8b25130a0cfc25a84628007058c001402b9c560574015407780ee0e2406940b999b2357c6608d4917062c9c59480b9165502ee5a480ba81bb2cc459b8abf021204842fb407780ee2cd204fccc119ae027c0ec40bb820e353405d8a0a81b72c8c4c280dc804f014c7568025003a009a015c115022e00aa046cb23130a2cac03180db16562afc59185630f7627642fb8d8d065a047a00acb3501aa1074097808d002a37e46a8412f87120e1c097401f99b2365c5958cc1003e2c8a0a7cdaf165a365c5958cc116462c9466b8cdb0081) (ReplayFast.packedGroup 6 0x444224859900f232da00fc01f04ba021c0b1810f0032016c08a8eef1e820e3c53d80790b31006e5918021166a12d459787ad0dba13042b380731356161c68f822b16a21fea00ac021166a12d45978b23164a019c0078021166a12d45978b250f9a2ca400d886b003a2c8c3d68073083a209c00a884f109621347148111020217a45f18e0b1e7200fc1828b5308e228ec7548ce7115e0a843814015801e39dc59189ab004201cc59a8d091cc612d46ec8cc11abe04ac00b8d971f2e379c7098b250eb600745948c6f00c2089c63980ef0b0e3ad466d8cd70196015408284b1095636bc03f814701063bc46a68543174a00b40158d331a96053c0438163021e006402d81151dde3d041c78a7b002a026a010c0250006007459a8b29083a003c0118020804b00940018b2e8047008c59740219356209c59a83850d7a02c200ec01d164616d40018b2e803b000c5978b23005201740148073164e2ca45978b230f76003c4d58827166a00bc75a802900e62c9c5948cc11a92357c5c18dd9165e1b0c26f8757026a2c8c3dd800f135639dc59a84f5005a02fc7788e630d5600ac427884b109a1e643548e0b0d3600844698bd70aa2300c5928cd90172183c5968daf015600740188b29166a10bc0b78493174a01cc5978b230f76213c425884d1c161aa45cd8557024a20e4327804b01422c9402b8f030582081c23080b711d500c60058c731bce3d0470980b308260a44415810502220bac0238f130f52133c0918ec9022500be59b836715b623440e586eb105e06e4163838b002628143078753012a155c2a8848d1572104c14882e50016100c45f83b705c6351406c8a71085e04a4071837512fe11c402382eb0c8a22cc458864904ea14a420b834e805701cc59789ab164612b424c802b119e2fcc00580f6805701cc59789ab164612b424c80e7019900a6597802516522cbc011800f166a0e144d586bd0826209c4a7888c804b2cd459b8b010dd6033a011cb230be600fa00dc24103ea08ec59185b50102002c5918b25135e1982007cb35165210cc007801b174a2bba010c69d1646382c41c8bf28037006c0078b350709006e5948b35057e1b12007c00f00062cba007cb370dd62b6c6ee8b2907162ee2006cb4501e62b2400740059cc60d940418ed11a9a150c5a4810f001a0062000c005165e000459440198a7a01cc02c401583ce1662008cb37070a0a4404d83c304fe2e4a002c0051651003602d81151dde33dc010803a800b00140068b31166a004425c800680230054596800d166200040028b6d003600440f1846700462c92003cb37119200640048006802b001459b800d16622afc0848505002700242fb400d802a004c0068b25166a00041488413153e006c25c8005166e234456d8827001208fc342401b966a2db45b481dd03be1bd200ac35d00260034592800500020a4400d8b35082612e45b681dd03be210c6a88599070e00545064023966e2b6c6f28c9d0bed006e59b88bb0b822cdc46888bb0b7a1a1200ac881006a00ba009c00d164a2cb42bf8005166e234456e81ee801b2cd4000800d002212e4209829106ba001459b88d115b60d9c1c589cb13b200246c686850e0e00645d480331b3e005407681ef05620b1c41580130ff1004659a8e9d018a099449081df00210036596801b000a2cd401189ab001a3a7459b8adf11a2099400084b91242039400488270a0a00942fb86bd021203a4506402588260a4459b85050bee042424680e9141a0efc4a780ae80372cb4002801a80472cd42198aef00ea0e2c01b401b966e234428280090d09006659b88c9178d004659a8a0d0021005659b88d1135600243598a1b05621a12008c01b1aa1003659b8adf11a2272c07040078de21a12001ccc10d862cd45918b2b1b2e12fc0328007001a3ad400184b509722cdc77888d106ce0e2c4e5806313b63cc416384130522100c5388b29086610bc73b8f41104e017c4e880df09ee12345ed85311cc62f5c2d185570aa220ac45f8d9f01c62cb46d78cd903a634d473a8ac3008630a422f80f11c26357c4df80d71e4608e46398029168a004459b836713b62c8c0318cc1035e011c75687bb0f5a020c5938d4b1bb635346378041003100463d4801500223b8c7118c5b1bb61eb43f34019810e0462001c0031652128200ac1050049000e0018b37001a3ad40038cc10d86365c25f8b2b166a2c8c73b8413052200544fe86e300322ca46af82650192005c7a08f9717ae2344004808f051e1a842fb8f311bb62bf457c81090c3e03bc6f3848d00620e1c1c480d3132e30fc01c82c50b323bc40a0807100d636b40a6833d18520cfc16782d71bfe33647458e6304722b8c63981051d5a2d140418d4d023a00ac0438cb31cfa0de4011403996462cac5eb80090bee26ac3718b350826209c56d82291822030c519867508aa38a43a682fb0e22225c1ee885b0a2210fc22e8811018215741b9863305c616a4283403196462cac5eb80090bee26ac46886e3104e2b6c59a83ff129e2aa4298824f0dfa22ac05a80e308ba04e43db82ee8047388c4df80d68033000c59b8015104e2c944dc88d11905005659a8413104e000c59b8adb16562c8c5968015009223444d58009074e00645948039109e0b141618ba718c22c0457e8af9187e029c0a080d3129e126c5e18d41049e)) (q (ReplayFast.packedGroup 5 0x4e00e8b3500422e94662400d800a007459a8b29004212d45978ba500e6003c4d58827164600fc00a87b5111a0d44705884f12b200342418291164601cc4d58b350b0e342425a8b2f174a10740eb846911a605143078323042500360758307060a00345728a32801b2c8c0108073001e26ac59a85871d6a34247318cc11abe04ac00b8ba5003a00146cb8f97096a37646d78c2900aa2ca4597803f1cee379c70980ef083a09bc0a88e1f1e6231bc77884b1095600b441387b50e9a11c41a88e0b0d5225646a58307060a2e0c04e8a3b044e0fc41f48a5718e6155467082c9020a051c7118e7d0019002e5968ae517ae16e449f800b002a1d344468675060e213c0808a3280132cdc003836715b6234400482c703e60e2c4ec89cb13b6004c53f8d8d0aa234345028291175200cc001803d01fe2ad46cf8b2f12b2068435d87ad138a2ca434f86fb12fe1e7c53886a5192e002c175843a802b2cd420e826f0296120c1488b231356161c6848a7102222714427859911aa08ac30a814d16a2022c63d8805068900165948021166a12d45978b2300e6001459685b90016003c5eb8ba5003a26ac4138015004201cc59a84b516462cbc0028b2d0b72007420e8a6d0222213c115801b131a25fc5764015911a0f244138b230f6a009c5f1826c800b007459a8b2916460084039800f1356161c68484b5165e1eb45d2841d104e00140eb88d302621ba440b860f138a1e7c4278a71001611c41c78a6706e2162408689d2800b007459a8b29004212d4039841d104e2c8c00285b90e36006c427811102021caa002c00f1cee2c8c4d5802100e62cd46848e63096a37646608d5f0256005c6cb8f971bce384c077886b003a2ca463785871d6a2cbc3d68ef1096212ac016841d104e36bc6148055000a213c425884d1c52044408086a917c6382c3318f391e8200fc6a5895908e22e0c04e8305044e28ec6e48ea918e62b844a98105028e020c6a685431692043c00c805b022a3bbc043804113e233647d28b5307a50016591802100e6003c4d58b350b0e3ad46848e631982357c09580171b2e3e5c25a8dd91b5e30a402a80151cee379c70980ef10d600745948c6f1de22e9425884ab005a00ac6a58b83013a089c6398105028e020c6a68543003e008459a84b51bb2003c59180731356161c75a8cc11abe005c00e8b2918de00ac6a58b83044e39dc6848e6318e63bc4115897f131a12b4467886b165e1eb4016841d104e1f34011801d166a2ca420e800f1356209c23380f514da044473782c31c4600147a08a6902160b02002cec90009008e07585e917c6382c24d83050f3e2d4c303888d0872) (q (ReplayFast.packedGroup 2 0x2c040018b2e801326ac0028b31117a2c8c4c284731732118a002cb23000a16d40018b2e800b2cd400e841d001e26ac4138b23004201cc0048b2300422cd425a8b2f0f5a2e94039801d083a003c4d58827165200140058b35003a10740108ba5000a387c594802d00e626ac006842f0026213c1628d1f0021) (ReplayFast.packedGroup 0 0x1656000459180050b6a000c5974005800a2cc40048b37000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x48008808000000040000000000000000020044020000010040000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x48008808000000040000000000000000020044020000010040000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x48008808000000040000000000000000020044020000010040000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [42, 52, 77, 86, 90, 101, 174, 207, 215, 219, 231, 234] 0x48008808000000040000000000000000020044020000010040000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
